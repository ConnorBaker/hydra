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

open Hydra.Transport.Proto (fieldBytes)
open Proto.Wire (Field WireType)

abbrev ByteRegistry := Registry ByteArray ByteArray ByteArray ByteArray

abbrev Entry := ByteArray × Run ByteArray ByteArray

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

/-- A decoded command belongs to exactly one route. In particular, Latest
and Inventory have the same wire payload but different answers. -/
inductive Command : Method → Type where
  | register (trigger request candidate : ByteArray) : Command .register
  | lookup (trigger : ByteArray) : Command .lookup
  | latest : Command .latest
  | page (after : UInt64) (limit : Nat) : Command .page
  | inventory : Command .inventory

/-- The value at the registry port, before reply encoding or after validation. -/
abbrev Reply : Method → Type
  | .register => Registration ByteArray ByteArray
  | .lookup => Option (Run ByteArray ByteArray)
  | .latest => Option Entry
  | .page | .inventory => Array Entry

variable {m : Method}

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

/-- Wire representation of a single trigger-registry entry. Emits all 5 fields
explicitly (including `number = 0`), matching `TriggerRegistryGateway.py`. -/
@[proto_emit_defaults 1 2 3 4 5]
structure WireEntry where
  trigger : ByteArray := ByteArray.empty
  request : ByteArray := ByteArray.empty
  binding : ByteArray := ByteArray.empty
  invocation : UInt64 := 0
  number : UInt64 := 0
  deriving Inhabited, Hydra.Transport.Proto.ProtoSchema.ProtoMessage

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

def encodeCommand (authority scope : ByteArray) (command : Command m) : ByteArray :=
  let bytes := encodeScope authority scope
  match command with
  | .register trigger request candidate =>
    bytes ++ fieldBytes 3 trigger ++ fieldBytes 4 request ++ fieldBytes 5 candidate
  | .lookup trigger => bytes ++ fieldBytes 3 trigger
  | .latest | .inventory => bytes
  | .page after limit =>
    let bytes := Hydra.Transport.Proto.ProtoSchema.encodeUInt64 bytes 6 after
    Hydra.Transport.Proto.ProtoSchema.encodeUInt64 bytes 7 (min limit maxPageSize).toUInt64

def Method.decode (method : Method) (bytes : ByteArray) : Except String (ByteArray × ByteArray × Command method) := do
  let shape := match method with
    | .register => scopeShape ++ #[(3, .lengthDelimited), (4, .lengthDelimited), (5, .lengthDelimited)]
    | .lookup => scopeShape.push (3, .lengthDelimited)
    | .latest | .inventory => scopeShape
    | .page => scopeShape ++ #[(6, .varint), (7, .varint)]
  let fields ← decodeShape bytes shape
  let fieldBytesOrEmpty n := (Proto.Wire.fieldBytes? fields n).getD ByteArray.empty
  let command : Command method := match method with
    | .register => .register (fieldBytesOrEmpty 3) (fieldBytesOrEmpty 4) (fieldBytesOrEmpty 5)
    | .lookup => .lookup (fieldBytesOrEmpty 3)
    | .latest => .latest
    | .inventory => .inventory
    | .page => .page
        ((Hydra.Transport.Proto.ProtoSchema.fieldUInt64? fields 6).getD 0)
        (min ((Hydra.Transport.Proto.ProtoSchema.fieldUInt64? fields 7).getD 0).toNat maxPageSize)
  return (fieldBytesOrEmpty 1, fieldBytesOrEmpty 2, command)

private def encodeEntry (entry : Entry) : ByteArray :=
  let (trigger, run) := entry
  WireEntry.encode ⟨trigger, run.request, run.binding, run.attempt.invocation, run.attempt.number⟩

private def decodeEntry (bytes : ByteArray) : Except String Entry := do
  let e ← WireEntry.iso.decodeDense bytes "trigger receipt"
  if e.invocation == 0 then throw "trigger receipt has no allocated invocation"
  return ⟨e.trigger, ⟨e.request, e.binding, ⟨e.invocation, e.number⟩⟩⟩

def encodeReply (authority scope : ByteArray) (result : Result) (entries : Array Entry) :
    Except String ByteArray := do
  let mut bytes := Hydra.Transport.Proto.ProtoSchema.encodeUInt64 (encodeScope authority scope) 3 result.tag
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
  let result ← Result.read ((Hydra.Transport.Proto.ProtoSchema.fieldUInt64? fields 3).getD 0)
  let entries ← (fields.filter (·.number == 4)).mapM (decodeEntry ∘ Field.payload)
  return (result, entries)

/-- Invoke exactly the selected port. Do not cap or reinterpret its arguments. -/
@[inline, expose] def port (registry : ByteRegistry) (scope : ByteArray) : Command m → IO (Reply m)
  | .register trigger request candidate => registry.ensure scope trigger request candidate
  | .lookup trigger => registry.lookup scope trigger
  | .latest => registry.latest scope
  | .page after limit => registry.page scope after limit
  | .inventory => registry.inventory scope

/-- The five projections of a v1 client, including its advertised Page ceiling.
Inline before lifting closures so that forwarding through `port` does not
allocate another command or dispatch on it on each retry. -/
@[macro_inline, expose] def clientPorts
    (invoke : ∀ {method}, ByteArray → Command method → IO (Reply method)) : ByteRegistry where
  ensure scope trigger submission candidate := invoke scope (.register trigger submission candidate)
  lookup scope trigger := invoke scope (.lookup trigger)
  latest scope := invoke scope .latest
  inventory scope := invoke scope .inventory
  pageCeiling := some ⟨maxPageSize, by decide⟩
  page scope after limit := invoke scope (.page after limit)

/-- A blocked operation returns before constructing the backend action. -/
@[inline] def guardScope (allows : ByteArray → Bool) (scope : ByteArray) (act : Unit → IO α) : IO α :=
  if allows scope then act () else throw (IO.userError "jobset scope belongs to another trigger registry")

/-- Guard the five RPCs before invoking storage. Leave the provider's own
ceiling and optional (non-RPC) multi-scope operation untouched. -/
def restrictScopes (allows : ByteArray → Bool) (registry : ByteRegistry) : ByteRegistry :=
  { clientPorts (fun scope command =>
      guardScope allows scope fun _ => port registry scope command) with
    pageCeiling := registry.pageCeiling
    inventoryScopes? := registry.inventoryScopes? }

/-- A provider can refuse a decoded width before doing any IO. -/
def tooWide (registry : ByteRegistry) : Command m → Bool
  | .page _ limit => registry.pageCeiling.any (fun cap => cap.val < limit)
  | _ => false

def execute (registry : ByteRegistry) (scope : ByteArray) (command : Command m) : IO (Reply m) :=
  if tooWide registry command then throw (IO.userError "trigger registry cannot serve the requested page width")
  else port registry scope command

/-- Per-command reply shape. Only Register and Lookup need the caller's trigger. -/
def pack : Command m → Reply m → Result × Array Entry
  | .register trigger .., .accepted run => (.accepted, #[(trigger, run)])
  | .register trigger .., .replayed run => (.replayed, #[(trigger, run)])
  | .register .., .conflict => (.conflict, #[])
  | .register .., .exhausted => (.exhausted, #[])
  | .lookup trigger, answer => (.observed, (answer.map (trigger, ·)).toArray)
  | .latest, answer => (.observed, answer.toArray)
  | .inventory, rows | .page .., rows => (.observed, rows)

def encodeAnswer (authority scope : ByteArray) (command : Command m) (answer : Reply m) : Except String ByteArray :=
  let (result, entries) := pack command answer
  encodeReply authority scope result entries

/-- Typed `UnaryHandlerSpec` for a `JobsetRunRegistry` method. Incremental
`maxReplyBytes` checking runs in `encodeReply` inside `action`. -/
def handleSpec (authority : ByteArray) (registry : ByteRegistry) (method : Method) :
    Hydra.Transport.Grpc.UnaryHandlerSpec (ByteArray × ByteArray × Command method) ByteArray where
  decode := method.decode
  action := fun (requested, scope, command) => do
    unless !authority.isEmpty && requested == authority do
      return .error { code := .failedPrecondition, message := "different trigger registry authority" }
    Hydra.Transport.Grpc.checkedAction (execute registry scope command)
        "trigger registry operation could not be confirmed" fun answer =>
      (encodeAnswer authority scope command answer).mapError .resourceExhausted
  encode := id
  maxRequestBytes := some maxRequestBytes

def handle (authority : ByteArray) (registry : ByteRegistry) (method : Method) :
    _root_.Grpc.UnaryHandler :=
  (handleSpec authority registry method).handler

/-- All five `JobsetRunRegistry` unary route entries in registration order. -/
def methodEntries (authority : ByteArray) (registry : ByteRegistry) :
    List (String × String × _root_.Grpc.UnaryHandler) :=
  [Method.register, .lookup, .latest, .page, .inventory].map fun method =>
    (service, method.name, handle authority registry method)

/-- Serve the supplied registry without adding storage policy. Failed
backend calls return an unavailable observation, including after an uncertain commit. -/
def register (server : _root_.Grpc.Server) (authority : ByteArray) (registry : ByteRegistry) : _root_.Grpc.Server :=
  Hydra.Transport.Grpc.Routes.registerUnaryList server (methodEntries authority registry)

/-- The Register entry installed on the native server. -/
def registerHandler (authority : ByteArray) (registry : ByteRegistry) : _root_.Grpc.UnaryHandler :=
  handle authority registry .register

/-- Apply the encoded receive budget before peer half-close and dispatch unary handlers. -/
def serveH2c (server : _root_.Grpc.Server) (config : H2.ServerConfig) : IO Unit :=
  Hydra.Transport.Grpc.serveUnaryH2c config.host config.port maxRequestBytes server

def receive (authority : ByteArray) (endpoint : IO Endpoint) (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope : ByteArray) (command : Command m) :
    IO ByteArray := do
  let request := encodeCommand authority scope command
  unless !authority.isEmpty && request.size ≤ maxRequestBytes do
    throw (IO.userError "empty trigger registry authority or oversized request")
  let ep ← endpoint
  Hydra.Transport.Grpc.UnaryEndpoint.callBodyBefore
    ⟨service, m.name, "trigger registry", maxReplyBytes, maxReceivedWireBytes⟩
    ep (← ep.deadline) request resolve

-- Stop on the first duplicate without materializing an inventory as a list.
@[inline] private def remember (key : Entry → α) [BEq α] [Hashable α]
    (seen : Std.HashSet α) (row : Entry) : Option (Std.HashSet α) :=
  let (present, next) := seen.containsThenInsert (key row)
  if present then none else some next

@[inline] private def unique (key : Entry → α) [BEq α] [Hashable α] (rows : Array Entry) : Bool :=
  (rows.foldlM (remember key) ∅).isSome

/-- Both identities must be unique even in an unordered inventory. -/
def distinct (rows : Array Entry) : Bool :=
  unique Prod.fst rows && unique (·.2.attempt.invocation) rows

private def ordered (after : UInt64) (rows : Array Entry) : Bool :=
  (rows.foldlM (fun cursor row =>
    let next := row.2.attempt.invocation
    if cursor < next then some next else none) after).isSome

@[inline] private def observed : Result × Array Entry → Except String (Array Entry)
  | (.observed, rows) => .ok rows
  | _ => .error "trigger registry read returned a write receipt"

@[inline] private def point (rows : Array Entry) (invalid : String) : Except String (Option Entry) :=
  if rows.size ≤ 1 then .ok rows[0]? else .error invalid

@[inline] private def single (wire : Result × Array Entry) : Except String (Option Entry) := do
  point (← observed wire) "trigger registry point read returned several receipts"

/-- Interpret one decoded envelope. A replay need not bind the new candidate.
Page order already excludes duplicate invocations; inventory has no such order. -/
def accept : Command m → Result × Array Entry → Except String (Reply m)
  | .register trigger submission candidate, wire => do
    let exactRun := fun (entry : Entry) => entry.1 == trigger && entry.2.request == submission
    let invalid := "invalid trigger registry registration reply"
    match wire.1, ← point wire.2 invalid with
    | .accepted, some entry =>
      unless exactRun entry do throw "trigger registry reply changed the exact submission"
      unless entry.2.binding == candidate do throw "fresh trigger registry reply changed the candidate binding"
      return .accepted entry.2
    | .replayed, some entry =>
      unless exactRun entry do throw "trigger registry reply changed the exact submission"
      return .replayed entry.2
    | .conflict, none => return .conflict
    | .exhausted, none => return .exhausted
    | _, _ => throw invalid
  | .lookup trigger, wire => do
    let some (received, run) ← single wire | return none
    unless received == trigger do throw "trigger registry reply changed the trigger"
    return some run
  | .latest, wire => single wire
  | .inventory, wire => do
    let rows ← observed wire
    unless distinct rows do throw "trigger registry repeated a trigger or invocation"
    return rows
  | .page after limit, wire => do
    let rows ← observed wire
    unless rows.size ≤ min limit maxPageSize do throw "trigger registry returned more than the requested page"
    unless ordered after rows do throw "trigger registry page is not ordered after the exclusive cursor"
    unless unique Prod.fst rows do throw "trigger registry repeated a trigger or invocation"
    return rows

def call (authority : ByteArray) (endpoint : IO Endpoint) (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope : ByteArray) (command : Command m) : IO (Reply m) := do
  let body ← receive authority endpoint resolve scope command
  IO.ofExcept (decodeReply authority scope body >>= accept command)

/-- Resolve a listener of one trusted logical authority for each call.
Preserve that history across endpoint changes. An exception supplies no
registration result. Repeat the exact trigger to recover it. -/
def client (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : Hydra.Transport.Grpc.AddressResolver := Hydra.Transport.Grpc.systemResolve) : ByteRegistry :=
  clientPorts (call authority endpoint resolve)

end Hydra.Controller.JobsetRunRegistry.Grpc
