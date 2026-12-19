module

public import HydraTransport.Grpc
public import HydraWorker.Control
public import HydraWorker.LaunchDescriptor.Core
public import HydraWorkerRpc.Grpc.Wire
public import HydraWorker.ReservationScope.Core
public import HydraWorkerApi.Protocol.WorkerControl

/-! The unary worker protocol checks scope and launch selection before
calling the configured command handler. Clients verify replies against
the original dispatch, command and scope. -/

public section

namespace Hydra.Agent.Grpc

open Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.WorkerExecution
open hydra_worker_v1 (HeldDispatch ControlRequest ControlReply)

/-- The exact held dispatch for the configured ledger, including the
immutable launch descriptor. -/
abbrev DispatchHandle := Control.DispatchHandle

abbrev Evidence := Control.Evidence
abbrev Command := Control.Command

structure Request where
  handle : DispatchHandle
  command : Command
  deriving DecidableEq

abbrev Snapshot := Control.Snapshot
abbrev CompletionReply := Control.CompletionReply
abbrev Reply := Control.Reply

/-- Failed observations, including ambiguous transport or server errors. -/
inductive Error where
  | invalidRequest (message : String)
  | transport (cause : IO.Error)
  | status (status : _root_.Grpc.Status)
  | invalidReply (message : String)

def serviceName := "hydra.worker.v1.RealizationWorker"
def methodName := "Control"
private def maxDescriptorBytes := 16384
private def maxMessageBytes := 32768

/-- Profile keys are opaque, bounded text selected by the grant. -/
def validProfile (value : String) : Bool :=
  LaunchDescriptor.validProfile value

private inductive FieldKind where
  | code
  | text
  | message

-- The generated decoder normalizes varints to UInt64, then narrows codes.
-- Check each key, code and length before either conversion can hide overflow.
-- At byte ten only zero padding is possible for a UInt32.
private def read32 (source : Bytes.Slice) (start : Nat) : Except String (Nat × Nat) := do
  let (value, next) ← Proto.Wire.decodeVarint source start
  unless value.toNat < UInt32.size && (next - start < 10 || source.get? (start + 9) == some 0) do
    throw "worker control field exceeds uint32"
  return (value.toNat, next)

private def checkShape (bytes : ByteArray) (required : Nat) (types : Array FieldKind)
    (limit := maxMessageBytes) : Except String Unit := do
  unless bytes.size ≤ limit do throw "worker control message exceeds its size limit"
  let source := Bytes.Slice.ofByteArray bytes
  let mut seen := Array.replicate types.size false
  let mut pos := 0
  for _ in [:types.size] do
    if pos == bytes.size then break
    let (key, start) ← read32 source pos
    if key / 8 == 0 then throw "invalid worker control field number"
    let index := key / 8 - 1
    let some expected := types[index]? | throw "unknown worker control field"
    let wire := match expected with
      | .code => Proto.Wire.WireType.varint
      | .text | .message => .lengthDelimited
    unless key % 8 == wire.toNat && !(seen.getD index false) do
      throw "wrong wire type or repeated worker control field"
    let (value, next) ← read32 source start
    pos := next
    if wire == .lengthDelimited then
      pos := next + value
      unless pos ≤ bytes.size do throw "truncated worker control field"
      match expected with
      | .text =>
        unless (String.fromUTF8? (bytes.extract next pos)).isSome do throw "invalid worker text"
      | .message =>
        -- Dispatch and evidence both have required fields. A present empty
        -- submessage would otherwise be indistinguishable from absence.
        if value == 0 then throw "empty worker control submessage"
      | .code => pure ()
    seen := seen.setIfInBounds index true
  unless pos == bytes.size do throw "extra worker control fields"
  for index in [:required] do
    unless seen.getD index false do throw "missing worker control field"

private def canonicalNat (text : String) : Except String Nat := do
  let some value := text.toNat? | throw "worker identifiers must be unsigned decimals"
  unless toString value == text do throw "worker identifiers must be canonical decimals"
  return value

private def uint64 (text : String) : Except String UInt64 := do
  let value ← canonicalNat text
  unless value < UInt64.size do throw "worker identifier exceeds uint64"
  return value.toUInt64

/-- Encode a dispatch shared by control and optional observations. -/
def encodeHandle (handle : DispatchHandle) : ByteArray :=
  HeldDispatch.encode ⟨toString handle.key.request, toString handle.key.generation,
    toString handle.dispatch.operation, toString handle.dispatch.claimant,
    toString handle.dispatch.assignment, handle.dispatch.descriptor⟩

/-- Check the exact typed dispatch fields and bounded descriptor. -/
def decodeHandle (bytes : ByteArray) : Except String DispatchHandle := do
  checkShape bytes 6 (Array.replicate 6 .text)
  let wire ← HeldDispatch.decode bytes
  unless !wire.profile.trimAscii.isEmpty && wire.profile.utf8ByteSize ≤ maxDescriptorBytes do
    throw "invalid worker dispatch descriptor size"
  return ⟨⟨← uint64 wire.request, ← uint64 wire.generation⟩,
    ⟨← uint64 wire.operation, ← uint64 wire.claimant, ← canonicalNat wire.assignment, wire.profile⟩⟩

/-- Encode the same named output in both worker observations. -/
def encodeEvidence (observed : Evidence) : ByteArray :=
  hydra_worker_v1.Evidence.encode ⟨observed.derivationPath, observed.outputName, observed.outputPath⟩

/-- Require all three fields of a worker output observation. -/
def decodeEvidence (bytes : ByteArray) : Except String Evidence := do
  checkShape bytes 3 (Array.replicate 3 .text)
  let wire ← hydra_worker_v1.Evidence.decode bytes
  unless !wire.derivation_path.isEmpty && !wire.output_name.isEmpty && !wire.output_path.isEmpty do
    throw "worker evidence requires the derivation, output name, and output path"
  return ⟨wire.derivation_path, wire.output_name, wire.output_path⟩

private def Command.code : Command → UInt32
  | .bind => 1
  | .start => 2
  | .observe => 3
  | .revoke => 4
  | .confirmQuiescence => 5
  | .complete _ => 6
  | .settle => 7

private def Command.data : Command → ByteArray
  | .complete observed => encodeEvidence observed
  | _ => ByteArray.empty

def encodeRequest (request : Request) (scope : String) : ByteArray :=
  ControlRequest.encode ⟨encodeHandle request.handle, request.command.code, request.command.data, scope⟩

def decodeRequest (bytes : ByteArray) : Except String (Request × String) := do
  checkShape bytes 2 #[.message, .code, .message, .text]
  let wire ← ControlRequest.decode bytes
  let handle ← decodeHandle wire.dispatch
  unless wire.reservation_scope.isEmpty || ReservationScope.valid wire.reservation_scope do
    throw "invalid worker reservation scope"
  unless wire.operation == 6 || wire.evidence.isEmpty do throw "evidence is only supplied to completion"
  let command ← match wire.operation with
    | 1 => pure .bind
    | 2 => pure .start
    | 3 => pure .observe
    | 4 => pure .revoke
    | 5 => pure .confirmQuiescence
    | 6 => Hydra.Protocol.WorkerControl.Command.complete <$> decodeEvidence wire.evidence
    | 7 => pure .settle
    | _ => throw "unknown worker command"
  let request : Request := ⟨handle, command⟩
  if let .complete _ := command then
    unless bytes == encodeRequest request wire.reservation_scope do
      throw "noncanonical worker completion request"
  return (request, wire.reservation_scope)

private def statusReplies : Command → Array (UInt32 × Reply)
  | .bind => #[(1, .binding .bound), (2, .binding .unavailable), (3, .binding .conflict)]
  | .start => #[(2, .start .unavailable), (4, .start .started), (5, .start .existing)]
  | .observe => #[(7, .observation none)]
  | .revoke | .confirmQuiescence => #[(7, .phase none)]
  | .complete _ =>
    #[(3, .completion (.decided .conflict)), (7, .completion .unknown),
      (8, .completion (.decided .committed)), (9, .completion (.decided .alreadyCommitted)),
      (10, .completion (.decided .stale)), (11, .completion .noReply), (12, .completion .abstained),
      (16, .completion (.decided .unknown))]
  | .settle =>
    #[(7, .settlement .unknown), (13, .settlement .busy),
      (14, .settlement (.settled true)), (15, .settlement (.settled false))]

private def phaseCode : Phase → UInt32
  | .held => 1
  | .pending => 2
  | .active => 3
  | .stopping => 4
  | .quiescent => 5
  | .settled => 6

private def readPhase : UInt32 → Except String Phase
  | 1 => pure .held
  | 2 => pure .pending
  | 3 => pure .active
  | 4 => pure .stopping
  | 5 => pure .quiescent
  | 6 => pure .settled
  | _ => throw "unknown worker phase"

def encodeReply (request : Request) (reply : Reply) (scope : String) : Except String ByteArray := do
  let wire : ControlReply := {
    dispatch := encodeHandle request.handle
    operation := request.command.code
    reservation_scope := scope }
  if let some (code, _) := (statusReplies request.command).find? (fun entry => decide (entry.2 = reply)) then
    return ControlReply.encode { wire with result := code, evidence := request.command.data }
  match request.command, reply with
  | .observe, .observation (some snapshot) =>
    let observed := { wire with result := 6, phase := phaseCode snapshot.phase }
    let result := match snapshot.localReply with
      | none => observed
      | some (.error ()) => { observed with local_result := 1 }
      | some (.ok evidence) => { observed with local_result := 2, evidence := encodeEvidence evidence }
    return ControlReply.encode result
  | .revoke, .phase (some phase) | .confirmQuiescence, .phase (some phase) =>
    return ControlReply.encode { wire with result := 6, phase := phaseCode phase }
  | _, _ => throw "worker response does not match the request"

private def decodeReply (request : Request) (bytes : ByteArray) (scope : String) : Except String Reply := do
  -- A completion echoes all request fields plus a one-byte result tag and
  -- one-byte code. A maximum-sized request must still have a readable reply.
  let limit := match request.command with
    | .complete _ => maxMessageBytes + 2
    | _ => maxMessageBytes
  checkShape bytes 3 #[.message, .code, .code, .code, .code, .message, .text] limit
  let wire ← ControlReply.decode bytes
  let handle ← decodeHandle wire.dispatch
  unless handle = request.handle ∧ wire.operation = request.command.code do
    throw "worker reply differs from the exact submitted command"
  unless wire.reservation_scope == scope do throw "worker reply differs from the submitted reservation scope"
  if wire.result == 6 then
    let phase ← readPhase wire.phase
    match request.command with
    | .observe =>
      unless wire.local_result == 2 || wire.evidence.isEmpty do throw "unexpected worker evidence"
      let localReply ← match wire.local_result with
        | 0 => pure none
        | 1 => pure (some (.error ()))
        | 2 => (some ∘ Except.ok) <$> decodeEvidence wire.evidence
        | _ => throw "unknown worker local result"
      let snapshot : Snapshot := ⟨phase, localReply⟩
      unless snapshot.replyFitsPhase do throw "worker result precedes launch"
      return .observation (some snapshot)
    | .revoke | .confirmQuiescence =>
      unless wire.local_result == 0 && wire.evidence.isEmpty do throw "unexpected worker local result"
      return .phase (some phase)
    | _ => throw "worker command does not return a phase"
  else
    let some (_, response) := (statusReplies request.command).find? (fun entry => entry.1 == wire.result)
      | throw "invalid worker response code for this command"
    if let .complete _ := request.command then
      -- Reconstruct the entire generated reply from the caller's command.
      -- An omitted echo or a wrapped result varint cannot confirm completion.
      unless bytes == (← encodeReply request response scope) do
        throw "worker completion does not match the submitted evidence and canonical reply"
    else
      unless wire.phase == 0 && wire.local_result == 0 && wire.evidence.isEmpty do
        throw "worker status carried an unexpected observation"
    return response

/-- Only acknowledge a handler result that the client can read back for
this request. A failed check after execution leaves the effect uncertain. -/
def checkedReply (request : Request) (reply : Reply) (scope : String) :
    Except String ByteArray := do
  let bytes ← encodeReply request reply scope
  let decoded ← decodeReply request bytes scope
  unless decoded = reply do throw "worker reply changed during encoding"
  return bytes

/-- Observe a scoped route from the worker's own reservation authority. -/
structure RouteAuthority where
  /-- Observe the reservation lineage and optional route activation together. -/
  read : IO (String × Option String)
  /-- The exact dispatch claimant allowed to use this scoped route. -/
  claimant : UInt64

/-- Register worker control with the ledger identity pinned by this worker.
Only a decoded, permitted request can reach the command handler. -/
def registerScopedControl (server : _root_.Grpc.Server) (pinned : Option String)
    (handle : String → Request → IO Reply)
    (launchAllowed : String → Bool) (authority : Option RouteAuthority) : _root_.Grpc.Server :=
  Hydra.Transport.Grpc.registerUnary server serviceName methodName fun bytes => do
    let .ok (request, scope) := decodeRequest bytes
      | return (ByteArray.empty, .invalidArgument "invalid worker control request")
    let (observed, retained) ← match authority with
      | none => pure (pinned, none)
      | some route => do
        let .ok (identity, activation) ← route.read.toBaseIO
          | return (ByteArray.empty, .unavailable "worker reservation scope could not be read")
        pure (some identity, activation)
    unless ReservationScope.permitsWorker pinned observed retained
        (authority.elim 0 (·.claimant)) request.handle.dispatch.claimant scope do
      return (ByteArray.empty,
        { code := .failedPrecondition, message := "worker reservation scope or claimant did not match" })
    unless launchAllowed request.handle.dispatch.descriptor do
      return (ByteArray.empty, { code := .notFound, message := "worker profile or expected selection did not match" })
    match ← (handle scope request).toBaseIO with
    | .error _ => return (ByteArray.empty, .unavailable "worker command could not be confirmed")
    | .ok reply =>
      match checkedReply request reply scope with
      | .ok bytes => return (bytes, .ok)
      | .error _ => return (ByteArray.empty, .unavailable "worker reply could not be encoded")

/-- Use the same route checks when the command handler needs no scope argument. -/
def registerControl (server : _root_.Grpc.Server) (pinned : Option String)
    (handle : Request → IO Reply)
    (launchAllowed : String → Bool) (authority : Option RouteAuthority) : _root_.Grpc.Server :=
  registerScopedControl server pinned (fun _ => handle) launchAllowed authority

private def hasSuccessfulTrailers (result : _root_.Grpc.CallResult) : Bool :=
  let name := _root_.Grpc.Metadata.ascii "grpc-status"
  let status := result.trailers.filterMap fun field => if field.name == name then some field.value else none
  status == #[_root_.Grpc.Metadata.ascii "0"]

/-- Encode and validate one worker exchange through the supplied unary
transport. In particular, a timeout is an unobserved outcome. -/
def callVia (call : String → String → ByteArray → IO _root_.Grpc.CallResult)
    (request : Request) (scope := "") : IO (Except Error Reply) := do
  let encoded := encodeRequest request scope
  match decodeRequest encoded with
  | .error reason => return .error (.invalidRequest reason)
  | .ok decoded =>
    unless decoded = (request, scope) do
      return .error (.invalidRequest "worker control request changed during encoding")
  match ← (call serviceName methodName encoded).toBaseIO with
  | .error cause => return .error (.transport cause)
  | .ok result =>
    unless result.status.code == .ok do return .error (.status result.status)
    unless hasSuccessfulTrailers result do
      return .error (.invalidReply "successful worker call requires grpc-status trailers")
    return (decodeReply request result.message scope).mapError .invalidReply

/-- Submit the exact worker command over a caller-owned h2c connection. Replies match
its dispatch and operation. Every completion status must also echo the
submitted output evidence in the generated encoding. -/
def callOn (channel : Hydra.Transport.Grpc.UnaryChannel) (request : Request) : IO (Except Error Reply) :=
  callVia channel.call request

end Hydra.Agent.Grpc
