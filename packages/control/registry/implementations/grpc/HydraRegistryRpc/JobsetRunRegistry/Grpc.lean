module

public import HydraRegistryApi.JobsetRunRegistry
public import HydraTransport.Grpc
public import HydraTransport.Proto.Canonical
public import HydraTransport.Proto.Schema
public import Proto
public import Std.Data.HashSet.Basic

/-! Native protobuf transport for an exact trigger registry. A listener serves
one configured logical authority. Recovery remains a property of the backend
history and its routing, including when listeners are replaced. -/

public section

namespace Hydra.Controller.JobsetRunRegistry.Grpc

open Hydra.Transport.Proto (CanonicalCodec fieldBytes)
open Proto.Wire (Field WireType)

abbrev ByteRegistry := Registry ByteArray ByteArray ByteArray ByteArray

abbrev Entry := ByteArray × Run ByteArray ByteArray

/-- A blocked operation returns before constructing the backend action. -/
def guardScope (allows : ByteArray → Bool) (scope : ByteArray) (act : Unit → IO α) : IO α :=
  if allows scope then act () else throw (IO.userError "jobset scope belongs to another trigger registry")

/-- Apply the same policy to every registration and observation. A foreign
scope is never an empty history, even for a previously unseen token. -/
def restrictScopes (allows : ByteArray → Bool) (registry : ByteRegistry) : ByteRegistry :=
  { registry with
    ensure := fun scope key submission candidate =>
      guardScope allows scope fun _ => registry.ensure scope key submission candidate
    lookup := fun scope key => guardScope allows scope fun _ => registry.lookup scope key
    latest := fun scope => guardScope allows scope fun _ => registry.latest scope
    inventory := fun scope => guardScope allows scope fun _ => registry.inventory scope
    page := fun scope after limit => guardScope allows scope fun _ => registry.page scope after limit }

/-- Row ceiling for Page in the v1 wire protocol. Oversized replies fail whole. -/
@[expose] def maxPageSize : Nat := 256

/-- gRPC service name for `JobsetRunRegistry`. -/
def service : String := "hydra.registry.v1.JobsetRunRegistry"

def maxRequestBytes := 64 * 1024

def maxReplyBytes := 17 * 1024 * 1024

def maxReceivedWireBytes := 20 * 1024 * 1024

/-- One physical listener for the configured registry authority. -/
abbrev Endpoint := Hydra.Transport.Grpc.Endpoint

/-- RPC method on `JobsetRunRegistry`. -/
inductive Method where
  /-- Idempotent trigger registration (`Register`). -/
  | register
  /-- Point lookup by trigger (`Lookup`). -/
  | lookup
  /-- Latest accepted registration (`Latest`). -/
  | latest
  /-- Keyset-paginated scan (`Page`). -/
  | page
  /-- Full-scope snapshot inventory (`Inventory`). -/
  | inventory

/-- Wire method name for a `Method`. -/
def Method.name : Method → String
  | .register => "Register"
  | .lookup => "Lookup"
  | .latest => "Latest"
  | .page => "Page"
  | .inventory => "Inventory"

/-- Decoded request payload for a `JobsetRunRegistry` call. -/
inductive Command where
  /-- Register `trigger` with `request` and `candidate`. -/
  | register (trigger request candidate : ByteArray)
  /-- Lookup a single `trigger`. -/
  | lookup (trigger : ByteArray)
  /-- Read the latest registration in the scope. -/
  | latest
  /-- Read at most `limit` registrations strictly after `after`. -/
  | page (after : UInt64) (limit : Nat)
  /-- Read all registrations in the scope. -/
  | inventory

def Command.method : Command → Method
  | .register .. => .register
  | .lookup _ => .lookup
  | .latest => .latest
  | .page .. => .page
  | .inventory => .inventory

/-- Wire result tag for a `JobsetRunRegistry` reply. -/
inductive Result where
  /-- Read-only observation reply. -/
  | observed
  /-- Fresh registration accepted. -/
  | accepted
  /-- Idempotent replay of an existing registration. -/
  | replayed
  /-- Conflicting submission for an existing trigger. -/
  | conflict
  /-- Allocation range exhausted. -/
  | exhausted

def Result.tag : Result → UInt64
  | .observed => 1
  | .accepted => 2
  | .replayed => 3
  | .conflict => 4
  | .exhausted => 5

def Result.read : UInt64 → Except String Result
  | 1 => pure .observed
  | 2 => pure .accepted
  | 3 => pure .replayed
  | 4 => pure .conflict
  | 5 => pure .exhausted
  | _ => throw "unknown trigger registry result"

private def putVarint (bytes : ByteArray) (number : Nat) (value : UInt64) : ByteArray :=
  Hydra.Transport.Proto.ProtoSchema.encodeUInt64 bytes number value

private def readUInt64Field (fields : Array Field) (number : Nat) : Except String UInt64 :=
  pure ((Hydra.Transport.Proto.ProtoSchema.fieldUInt64? fields number).getD 0)

/-- Wire representation of a single trigger-registry entry. Emits all 5 fields
explicitly (including `number = 0`), matching `TriggerRegistryGateway.py`. -/
structure WireEntry where
  trigger : ByteArray := ByteArray.empty
  request : ByteArray := ByteArray.empty
  binding : ByteArray := ByteArray.empty
  invocation : UInt64 := 0
  number : UInt64 := 0
  deriving Inhabited

@[expose] def WireEntry.schema : Hydra.Transport.Proto.ProtoSchema.ProtoSchema :=
  [⟨1, .bytes, true⟩, ⟨2, .bytes, true⟩, ⟨3, .bytes, true⟩, ⟨4, .uint64, true⟩, ⟨5, .uint64, true⟩]

@[expose] def WireEntry.iso :
    Hydra.Transport.Proto.ProtoSchema.MessageIso WireEntry.schema WireEntry where
  toValues m := (m.trigger, m.request, m.binding, m.invocation, m.number, ())
  ofValues v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1⟩

def WireEntry.encode (m : WireEntry) : ByteArray := WireEntry.iso.encode m
def WireEntry.decode (b : ByteArray) : Except String WireEntry := WireEntry.iso.decode b

private abbrev Shape := Array (Nat × WireType)

private def scopeShape : Shape := #[(1, .lengthDelimited), (2, .lengthDelimited)]

private def decodeShape (bytes : ByteArray) (shape : Shape) (repeated : Option Nat := none) :
    Except String (Array Field) := do
  let source := Bytes.Slice.ofByteArray bytes
  let mut seen : Array Nat := #[]
  let mut out : Array Field := #[]
  let mut pos := 0
  for _ in [:bytes.size] do
    if pos == bytes.size then break
    let (key, start) ← Hydra.Transport.Proto.Strict.readUInt32 source pos "trigger registry"
    let fieldNum := key / 8
    let wireNat := key % 8
    unless fieldNum > 0 &&
        shape.any (fun expected => expected.1 == fieldNum && expected.2.toNat == wireNat) do
      throw "unknown protobuf field or unexpected wire type in trigger registry message"
    if repeated != some fieldNum then
      if seen.contains fieldNum then throw "duplicate singular field in trigger registry message"
      seen := seen.push fieldNum
    match wireNat with
    | 0 =>
      let (v, next) ← Hydra.Transport.Proto.Strict.readUInt64 source start "trigger registry"
      out := out.push ⟨fieldNum, .varint, Proto.Wire.encodeVarint ByteArray.empty v⟩
      pos := next
    | 2 =>
      let (len, next) ← Hydra.Transport.Proto.Strict.readUInt64 source start "trigger registry"
      let finish := next + len.toNat
      unless finish ≤ bytes.size do throw "truncated trigger registry field"
      out := out.push ⟨fieldNum, .lengthDelimited, bytes.extract next finish⟩
      pos := finish
    | _ => throw "unsupported wire type in trigger registry message"
  unless pos == bytes.size do throw "extra trigger registry fields"
  return out

private def encodeScope (authority scope : ByteArray) : ByteArray :=
  fieldBytes 1 authority ++ fieldBytes 2 scope

def encodeCommand (authority scope : ByteArray) (command : Command) : ByteArray :=
  let bytes := encodeScope authority scope
  match command with
  | .register trigger request candidate =>
    bytes ++ fieldBytes 3 trigger ++ fieldBytes 4 request ++ fieldBytes 5 candidate
  | .lookup trigger => bytes ++ fieldBytes 3 trigger
  | .latest | .inventory => bytes
  | .page after limit => putVarint (putVarint bytes 6 after) 7 (min limit maxPageSize).toUInt64

def Method.decode (method : Method) (bytes : ByteArray) : Except String (ByteArray × ByteArray × Command) := do
  let shape := match method with
    | .register => scopeShape ++ #[(3, .lengthDelimited), (4, .lengthDelimited), (5, .lengthDelimited)]
    | .lookup => scopeShape.push (3, .lengthDelimited)
    | .latest | .inventory => scopeShape
    | .page => scopeShape ++ #[(6, .varint), (7, .varint)]
  let fields ← decodeShape bytes shape
  let fieldBytesOrEmpty n := (Proto.Wire.fieldBytes? fields n).getD ByteArray.empty
  let command ← match method with
    | .register => pure (.register (fieldBytesOrEmpty 3) (fieldBytesOrEmpty 4) (fieldBytesOrEmpty 5))
    | .lookup => pure (.lookup (fieldBytesOrEmpty 3))
    | .latest => pure .latest
    | .inventory => pure .inventory
    | .page => pure (.page (← readUInt64Field fields 6) (min (← readUInt64Field fields 7).toNat maxPageSize))
  return (fieldBytesOrEmpty 1, fieldBytesOrEmpty 2, command)

private def encodeEntry (entry : Entry) : ByteArray :=
  let (trigger, run) := entry
  WireEntry.encode ⟨trigger, run.request, run.binding, run.attempt.invocation, run.attempt.number⟩

private def decodeEntry (bytes : ByteArray) : Except String Entry := do
  discard <| Hydra.Transport.Proto.Strict.decodeStrict bytes
    #[.bytes, .bytes, .bytes, .uint64, .uint64] (fun _ => false) (label := "trigger receipt")
  let e ← WireEntry.decode bytes
  if e.invocation == 0 then throw "trigger receipt has no allocated invocation"
  return ⟨e.trigger, ⟨e.request, e.binding, ⟨e.invocation, e.number⟩⟩⟩

def encodeReply (authority scope : ByteArray) (result : Result) (entries : Array Entry) :
    Except String ByteArray := do
  let mut bytes := putVarint (encodeScope authority scope) 3 result.tag
  for entry in entries do
    let (trigger, run) := entry
    if bytes.size + trigger.size + run.request.size + run.binding.size > maxReplyBytes then
      throw "trigger registry reply exceeds its size limit"
    bytes := bytes ++ fieldBytes 4 (encodeEntry entry)
    if bytes.size > maxReplyBytes then throw "trigger registry reply exceeds its size limit"
  return bytes

def decodeReply (authority scope : ByteArray) (bytes : ByteArray) : Except String (Result × Array Entry) := do
  unless bytes.size ≤ maxReplyBytes do throw "trigger registry reply exceeds its size limit"
  let fields ← decodeShape bytes (scopeShape ++ #[(3, .varint), (4, .lengthDelimited)]) (some 4)
  let fieldBytesOrEmpty n := (Proto.Wire.fieldBytes? fields n).getD ByteArray.empty
  unless fieldBytesOrEmpty 1 == authority && fieldBytesOrEmpty 2 == scope do
    throw "trigger registry reply names a different authority or scope"
  let result ← Result.read (← readUInt64Field fields 3)
  let entries ← (fields.filter (·.number == 4)).mapM (decodeEntry ∘ Field.payload)
  return (result, entries)

def execute (registry : ByteRegistry) (scope : ByteArray) : Command → IO (Result × Array Entry)
  | .register trigger request candidate => do
    match ← registry.ensure scope trigger request candidate with
    | .accepted run => return (.accepted, #[(trigger, run)])
    | .replayed run => return (.replayed, #[(trigger, run)])
    | .conflict => return (.conflict, #[])
    | .exhausted => return (.exhausted, #[])
  | .lookup trigger => return (.observed, (← registry.lookup scope trigger).toArray.map (trigger, ·))
  | .latest => return (.observed, (← registry.latest scope).toArray)
  | .inventory => return (.observed, ← registry.inventory scope)
  | .page after limit => do
    if registry.pageCeiling.any (fun cap => cap.val < limit) then
      throw (IO.userError "trigger registry cannot serve the requested page width")
    return (.observed, ← registry.page scope after limit)

def handle (authority : ByteArray) (registry : ByteRegistry) (method : Method) :
    _root_.Grpc.UnaryHandler := fun bytes => do
  if bytes.size > maxRequestBytes then
    return (ByteArray.empty, .resourceExhausted "trigger registry request is too large")
  let .ok (requested, scope, command) := method.decode bytes
    | return (ByteArray.empty, .invalidArgument "invalid trigger registry request")
  unless !authority.isEmpty && requested == authority do
    return (ByteArray.empty, { code := .failedPrecondition, message := "different trigger registry authority" })
  match ← (execute registry scope command).toBaseIO with
  | .error _ => return (ByteArray.empty, .unavailable "trigger registry operation could not be confirmed")
  | .ok (result, entries) =>
    match encodeReply authority scope result entries with
    | .ok encoded => return (encoded, .ok)
    | .error message => return (ByteArray.empty, .resourceExhausted message)

/-- All five `JobsetRunRegistry` unary route entries in registration order. -/
def methodEntries (authority : ByteArray) (registry : ByteRegistry) :
    List (String × String × _root_.Grpc.UnaryHandler) :=
  [Method.register, .lookup, .latest, .page, .inventory].map fun method =>
    (service, method.name, handle authority registry method)

/-- Serve the supplied registry without adding storage policy. Failed
backend calls return an unavailable observation, including after an uncertain commit. -/
def register (server : _root_.Grpc.Server) (authority : ByteArray) (registry : ByteRegistry) : _root_.Grpc.Server :=
  (methodEntries authority registry).foldl
    (fun listener (svc, method, handler) => Hydra.Transport.Grpc.registerUnary listener svc method handler)
    server

/-- The Register entry installed on the native server. -/
def registerHandler (authority : ByteArray) (registry : ByteRegistry) : _root_.Grpc.UnaryHandler :=
  handle authority registry .register

/-- Encode one port observation with the scoped trigger that elicited it.
A size refusal can occur after a successful registration. -/
def encodeRegistration (authority scope trigger : ByteArray) :
    Registration ByteArray ByteArray → Except String ByteArray
  | .accepted run => encodeReply authority scope .accepted #[(trigger, run)]
  | .replayed run => encodeReply authority scope .replayed #[(trigger, run)]
  | .conflict => encodeReply authority scope .conflict #[]
  | .exhausted => encodeReply authority scope .exhausted #[]

/-- Failure to observe the port is distinct from each definitive receipt. -/
def registrationResponse (authority scope trigger : ByteArray)
    (answer : Except IO.Error (Registration ByteArray ByteArray)) : ByteArray × _root_.Grpc.Status :=
  match answer with
  | .error _ => (ByteArray.empty, .unavailable "trigger registry operation could not be confirmed")
  | .ok receipt =>
    match encodeRegistration authority scope trigger receipt with
    | .ok encoded => (encoded, .ok)
    | .error message => (ByteArray.empty, .resourceExhausted message)

/-- Apply the encoded receive budget before peer half-close and dispatch unary handlers. -/
def serveH2c (server : _root_.Grpc.Server) (config : H2.ServerConfig) : IO Unit :=
  Hydra.Transport.Grpc.serveUnaryH2c config.host config.port maxRequestBytes server

def receive (authority : ByteArray) (endpoint : IO Endpoint) (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope : ByteArray) (command : Command) :
    IO ByteArray := do
  let request := encodeCommand authority scope command
  unless !authority.isEmpty && request.size ≤ maxRequestBytes do
    throw (IO.userError "empty trigger registry authority or oversized request")
  let ep ← endpoint
  Hydra.Transport.Grpc.UnaryEndpoint.callBodyBefore
    ⟨service, command.method.name, "trigger registry", maxReplyBytes, maxReceivedWireBytes⟩
    ep (← ep.deadline) request resolve

def call (authority : ByteArray) (endpoint : IO Endpoint) (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope : ByteArray) (command : Command) :
    IO (Result × Array Entry) := do
  let response ← receive authority endpoint resolve scope command
  IO.ofExcept (decodeReply authority scope response)

def validRegistration (trigger submission : ByteArray) (entry : Entry) : IO Unit := do
  unless entry.1 == trigger && entry.2.request == submission do
    throw (IO.userError "trigger registry reply changed the exact submission")

def observed (call : IO (Result × Array Entry)) : IO (Array Entry) := do
  let (.observed, entries) ← call | throw (IO.userError "trigger registry read returned a write receipt")
  return entries

-- The same scope can have many rows. Avoid a quadratic comparison of
-- trigger bytes on an inventory larger than the normal recovery page.

def uniqueBy {α β : Type} [BEq β] [Hashable β] (key : α → β)
    (seen : Std.HashSet β) : List α → Bool
  | [] => true
  | row :: rows => !seen.contains (key row) && uniqueBy key (seen.insert (key row)) rows

/-- Check the two identities in one scope, allowing arbitrary inventory order. -/
def distinct (rows : Array (ByteArray × Run ByteArray ByteArray)) : Bool :=
  uniqueBy Prod.fst ∅ rows.toList && uniqueBy (fun r => r.2.attempt.invocation) ∅ rows.toList

def checkBatch (rows : Array Entry) : IO (Array Entry) := do
  unless distinct rows do throw (IO.userError "trigger registry repeated a trigger or invocation")
  return rows

def single (call : IO (Result × Array Entry)) : IO (Option Entry) := do
  match ← observed call with
  | #[] => return none
  | #[entry] => return some entry
  | _ => throw (IO.userError "trigger registry point read returned several receipts")

/-- Use the same backend-neutral registry interface over native gRPC. The
resolver chooses a physical listener of one trusted logical authority for
each call. Preserve that history across endpoint changes. An exception
supplies no registration result. Repeat the exact trigger to recover it. -/
def client (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : Hydra.Transport.Grpc.AddressResolver := Hydra.Transport.Grpc.systemResolve) : ByteRegistry :=
  let request := call authority endpoint resolve
  {
    ensure := fun scope trigger submission candidate => do
      match ← request scope (.register trigger submission candidate) with
      | (.accepted, #[entry]) =>
        validRegistration trigger submission entry
        unless entry.2.binding == candidate do
          throw (IO.userError "fresh trigger registry reply changed the candidate binding")
        return .accepted entry.2
      | (.replayed, #[entry]) =>
        validRegistration trigger submission entry
        return .replayed entry.2
      | (.conflict, #[]) => return .conflict
      | (.exhausted, #[]) => return .exhausted
      | _ => throw (IO.userError "invalid trigger registry registration reply")
    lookup := fun scope trigger => do
      let entry ← single (request scope (.lookup trigger))
      entry.mapM fun (received, run) => do
        unless received == trigger do throw (IO.userError "trigger registry reply changed the trigger")
        return run
    latest := fun scope => single (request scope .latest)
    inventory := fun scope => observed (request scope .inventory) >>= checkBatch
    pageCeiling := some ⟨maxPageSize, by decide⟩
    page := fun scope after limit => do
      let entries ← observed (request scope (.page after limit))
      unless entries.size ≤ min limit maxPageSize do
        throw (IO.userError "trigger registry returned more than the requested page")
      let mut cursor := after
      for (_, run) in entries do
        unless cursor < run.attempt.invocation do
          throw (IO.userError "trigger registry page is not ordered after the exclusive cursor")
        cursor := run.attempt.invocation
      checkBatch entries
  }

def entriesFor (trigger : ByteArray) :
    Registration ByteArray ByteArray → Result × Array Entry
  | .accepted run => (.accepted, #[(trigger, run)])
  | .replayed run => (.replayed, #[(trigger, run)])
  | .conflict => (.conflict, #[])
  | .exhausted => (.exhausted, #[])

/-- Codec agreement for this one receipt. Refusals carry no row. -/
def DecodesRegistration (authority scope trigger body : ByteArray)
    (answer : Registration ByteArray ByteArray) : Prop :=
  decodeReply authority scope body = .ok (entriesFor trigger answer)

end Hydra.Controller.JobsetRunRegistry.Grpc
