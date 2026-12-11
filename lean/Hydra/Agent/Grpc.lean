import Hydra.Agent.ExecutionAuthority
import Hydra.Agent.Grpc.Wire
import Hydra.Protocol.WorkerControl

/-! The live worker control plane uses native unary gRPC. The worker resolves a
held profile to local configuration and returns observation evidence for the
named output. Transfer of store objects uses the configured Nix store client. -/

namespace Hydra.Agent.Grpc

open Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.WorkerExecution
open Proto.Wire (WireType)
open hydra_worker_v1 (HeldDispatch ControlRequest ControlReply)

/-- The exact held dispatch for the configured ledger, with the profile key
as its immutable descriptor. -/
abbrev DispatchHandle := Handle UInt64 UInt64 String

abbrev Evidence := Hydra.Protocol.WorkerControl.Evidence
abbrev Command := Hydra.Protocol.WorkerControl.Command

structure Request where
  handle : DispatchHandle
  command : Command

/-- The worker phase and its optional local action reply. A local failure
reports the observation without disclosing the Nix client's diagnostics. -/
structure Snapshot where
  phase : Phase
  localReply : Option (Except Unit Evidence)
  deriving DecidableEq, Repr

inductive CompletionReply where
  | unknown
  | noReply
  | abstained
  | decided (receipt : Authorized.ResolveResult)
  deriving DecidableEq, Repr

inductive Reply where
  | binding (result : BindResult)
  | start (result : StartResult)
  | observation (result : Option Snapshot)
  | phase (result : Option Phase)
  | completion (result : CompletionReply)
  | settlement (result : Settlement)
  deriving DecidableEq, Repr

/-- Failed observations, including ambiguous transport or server errors. -/
inductive Error where
  | invalidRequest (message : String)
  | transport (cause : IO.Error)
  | status (status : _root_.Grpc.Status)
  | invalidReply (message : String)

private def serviceName := "hydra.worker.v1.RealizationWorker"
private def methodName := "Control"
private def maxMessageBytes := 16384

/-- Profile keys are opaque, bounded text selected by the grant. -/
def validProfile (value : String) : Bool :=
  !value.trimAscii.isEmpty && value.utf8ByteSize ≤ 256

private def checkShape (bytes : ByteArray) (required : Nat) (types : Array WireType) :
    Except String Unit := do
  unless bytes.size ≤ maxMessageBytes do throw "worker control message exceeds its size limit"
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes)
  let mut seen := Array.replicate types.size false
  for field in fields do
    if field.number == 0 then throw "invalid worker control field number"
    let index := field.number - 1
    let some expected := types[index]? | throw "unknown worker control field"
    unless field.wireType == expected && !seen[index]! do
      throw "wrong wire type or repeated worker control field"
    if field.wireType == .varint then
      let (value, _) ← Proto.Wire.decodeVarint (Bytes.Slice.ofByteArray field.payload) 0
      unless value.toNat < UInt32.size do throw "worker control tag is out of range"
    seen := seen.set! index true
  for index in [:required] do
    unless seen[index]! do throw "missing worker control field"

private def canonicalNat (text : String) : Except String Nat := do
  let some value := text.toNat? | throw "worker identifiers must be unsigned decimals"
  unless toString value == text do throw "worker identifiers must be canonical decimals"
  return value

private def uint64 (text : String) : Except String UInt64 := do
  let value ← canonicalNat text
  unless value < UInt64.size do throw "worker identifier exceeds uint64"
  return value.toUInt64

private def encodeHandle (handle : DispatchHandle) : ByteArray :=
  HeldDispatch.encode ⟨toString handle.key.request, toString handle.key.generation,
    toString handle.dispatch.operation, toString handle.dispatch.claimant,
    toString handle.dispatch.assignment, handle.dispatch.descriptor⟩

private def decodeHandle (bytes : ByteArray) : Except String DispatchHandle := do
  checkShape bytes 6 (Array.replicate 6 .lengthDelimited)
  let wire ← HeldDispatch.decode bytes
  unless validProfile wire.profile do throw "invalid worker profile"
  return ⟨⟨← uint64 wire.request, ← uint64 wire.generation⟩,
    ⟨← uint64 wire.operation, ← uint64 wire.claimant, ← canonicalNat wire.assignment, wire.profile⟩⟩

private def encodeEvidence (observed : Evidence) : ByteArray :=
  hydra_worker_v1.Evidence.encode ⟨observed.derivationPath, observed.outputName, observed.outputPath⟩

private def decodeEvidence (bytes : ByteArray) : Except String Evidence := do
  checkShape bytes 3 (Array.replicate 3 .lengthDelimited)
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

private def encodeRequest (request : Request) : ByteArray :=
  ControlRequest.encode ⟨encodeHandle request.handle, request.command.code, request.command.data⟩

private def decodeRequest (bytes : ByteArray) : Except String Request := do
  checkShape bytes 2 #[.lengthDelimited, .varint, .lengthDelimited]
  let wire ← ControlRequest.decode bytes
  let handle ← decodeHandle wire.dispatch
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
  return ⟨handle, command⟩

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

private def encodeReply (request : Request) (reply : Reply) : Except String ByteArray := do
  let wire : ControlReply := { dispatch := encodeHandle request.handle, operation := request.command.code }
  if let some (code, _) := (statusReplies request.command).find? (fun entry => decide (entry.2 = reply)) then
    return ControlReply.encode { wire with result := code }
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

private def decodeReply (request : Request) (bytes : ByteArray) : Except String Reply := do
  checkShape bytes 3 #[.lengthDelimited, .varint, .varint, .varint, .varint, .lengthDelimited]
  let wire ← ControlReply.decode bytes
  let handle ← decodeHandle wire.dispatch
  unless handle = request.handle ∧ wire.operation = request.command.code do
    throw "worker reply differs from the exact submitted command"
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
      return .observation (some ⟨phase, localReply⟩)
    | .revoke | .confirmQuiescence =>
      unless wire.local_result == 0 && wire.evidence.isEmpty do throw "unexpected worker local result"
      return .phase (some phase)
    | _ => throw "worker command does not return a phase"
  else
    unless wire.phase == 0 && wire.local_result == 0 && wire.evidence.isEmpty do
      throw "worker status carried an unexpected observation"
    let some (_, response) := (statusReplies request.command).find? (fun entry => entry.1 == wire.result)
      | throw "invalid worker response code for this command"
    return response

private abbrev NixWorker :=
  Worker UInt64 UInt64 String Store.Realization.Bundle

private def evidenceOf (bundle : Store.Realization.Bundle) : Option Evidence := do
  let #[(name, path)] := bundle.outputs | none
  return ⟨bundle.derivationPath, name, path⟩

private def interpret (worker : NixWorker) (request : Request) : IO Reply := do
  let handle := request.handle
  match request.command with
  | .bind => .binding <$> worker.bind handle
  | .start => .start <$> worker.start handle
  | .observe =>
    let some observed ← worker.observe handle | return .observation none
    let localReply ← match observed.reply with
      | none => pure none
      | some (.error _) => pure (some (.error ()))
      | some (.ok bundle) =>
        let some evidence := evidenceOf bundle
          | throw (IO.userError "worker realization did not supply exactly one named output")
        pure (some (.ok evidence))
    return .observation (some ⟨observed.phase, localReply⟩)
  | .revoke => .phase <$> worker.revoke handle
  | .confirmQuiescence => .phase <$> worker.confirmQuiescence handle
  | .complete evidence =>
    match ← worker.complete handle (fun result => pure <|
        if result.toOption.bind evidenceOf = some evidence then some .succeeded else none) with
    | .unknown => return .completion .unknown
    | .noReply => return .completion .noReply
    | .abstained => return .completion .abstained
    | .proposed .succeeded receipt => return .completion (.decided (← IO.ofExcept receipt))
    | .proposed _ _ => throw (IO.userError "worker completion proposed an unexpected outcome")
  | .settle => .settlement <$> worker.settle handle

/-- Register the known-dispatch control service. A quiescence command calls
the worker's verifier and carries no attestation from the network caller. -/
def register (server : _root_.Grpc.Server) (worker : NixWorker)
    (profileAllowed : String → Bool) : _root_.Grpc.Server :=
  _root_.Grpc.Server.register server serviceName methodName fun bytes => do
    let .ok request := decodeRequest bytes
      | return (ByteArray.empty, .invalidArgument "invalid worker control request")
    unless profileAllowed request.handle.dispatch.descriptor do
      return (ByteArray.empty, { code := .notFound, message := "unknown worker profile" })
    match ← (interpret worker request).toBaseIO with
    | .error _ => return (ByteArray.empty, .unavailable "worker command could not be confirmed")
    | .ok reply =>
      match encodeReply request reply with
      | .ok bytes => return (bytes, .ok)
      | .error _ => return (ByteArray.empty, .unavailable "worker reply could not be encoded")

private def hasSuccessfulTrailers (result : _root_.Grpc.CallResult) : Bool :=
  let name := _root_.Grpc.Metadata.ascii "grpc-status"
  let status := result.trailers.filterMap fun field => if field.name == name then some field.value else none
  status == #[_root_.Grpc.Metadata.ascii "0"]

/-- Submit the exact worker command. Replies must match its dispatch and
operation. Successful transport reports the worker's observation only. -/
def callOn (channel : _root_.Grpc.Channel) (request : Request) : IO (Except Error Reply) := do
  let encoded := encodeRequest request
  if let .error reason := decodeRequest encoded then return .error (.invalidRequest reason)
  match ← (_root_.Grpc.Channel.unary channel serviceName methodName encoded).toBaseIO with
  | .error cause => return .error (.transport cause)
  | .ok result =>
    unless result.status.code == .ok do return .error (.status result.status)
    unless hasSuccessfulTrailers result do
      return .error (.invalidReply "successful worker call requires grpc-status trailers")
    return (decodeReply request result.message).mapError .invalidReply

end Hydra.Agent.Grpc
