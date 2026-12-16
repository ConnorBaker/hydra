import HydraFoundation.EST
import HydraRegistryApi.JobsetRunRegistry
import HydraTransport.Grpc
import Proto
import Std.Data.HashSet.Lemmas

/-! Native protobuf transport for an exact trigger registry. A listener serves
one configured logical authority. Recovery remains a property of the backend
history and its routing, including when listeners are replaced. -/

namespace Hydra.Controller.JobsetRunRegistry.Grpc

open Proto.Wire (Field WireType)

abbrev ByteRegistry := Registry ByteArray ByteArray ByteArray ByteArray
private abbrev Entry := ByteArray × Run ByteArray ByteArray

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
def maxPageSize : Nat := 256

private def service := "hydra.registry.v1.JobsetRunRegistry"
private def maxRequestBytes := 64 * 1024
private def maxReplyBytes := 17 * 1024 * 1024
private def maxReceivedWireBytes := 20 * 1024 * 1024

/-- One physical listener for the configured registry authority. -/
abbrev Endpoint := Hydra.Transport.Grpc.Endpoint

private inductive Method
  | register | lookup | latest | page | inventory

private def Method.name : Method → String
  | .register => "Register"
  | .lookup => "Lookup"
  | .latest => "Latest"
  | .page => "Page"
  | .inventory => "Inventory"

private inductive Command
  | register (trigger request candidate : ByteArray)
  | lookup (trigger : ByteArray)
  | latest
  | page (after : UInt64) (limit : Nat)
  | inventory

private def Command.method : Command → Method
  | .register .. => .register
  | .lookup _ => .lookup
  | .latest => .latest
  | .page .. => .page
  | .inventory => .inventory

private inductive Result
  | observed | accepted | replayed | conflict | exhausted

private def Result.tag : Result → UInt64
  | .observed => 1
  | .accepted => 2
  | .replayed => 3
  | .conflict => 4
  | .exhausted => 5

private def Result.read : UInt64 → Except String Result
  | 1 => pure .observed
  | 2 => pure .accepted
  | 3 => pure .replayed
  | 4 => pure .conflict
  | 5 => pure .exhausted
  | _ => throw "unknown trigger registry result"

private def putNumber (bytes : ByteArray) (number : Nat) (value : UInt64) : ByteArray :=
  Proto.Wire.encodeVarint (Proto.Wire.encodeKey bytes number .varint) value

private def getNumber (fields : Array Field) (number : Nat) : Except String UInt64 := do
  let some field := fields.find? (·.number == number) | return 0
  let (value, _) ← Proto.Wire.decodeVarint (Bytes.Slice.ofByteArray field.payload) 0
  unless Proto.Wire.encodeVarint ByteArray.empty value == field.payload do
    throw "noncanonical numeric field in trigger registry message"
  return value

private def getBytes (fields : Array Field) (number : Nat) : ByteArray :=
  (Proto.Wire.fieldBytes? fields number).getD ByteArray.empty

private abbrev Shape := Array (Nat × WireType)
private def bytesField (number : Nat) : Nat × WireType := (number, .lengthDelimited)
private def numberField (number : Nat) : Nat × WireType := (number, .varint)
private def scopeShape : Shape := #[bytesField 1, bytesField 2]

private def fieldsOf (bytes : ByteArray) (shape : Shape) (repeated : Option Nat := none) :
    Except String (Array Field) := do
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes)
  let mut seen := #[]
  for field in fields do
    unless shape.any (fun expected => expected.1 == field.number && expected.2 == field.wireType) do
      throw "unknown protobuf field or unexpected wire type in trigger registry message"
    if repeated != some field.number then
      if seen.contains field.number then throw "duplicate singular field in trigger registry message"
      seen := seen.push field.number
  return fields

private def encodeScope (authority scope : ByteArray) : ByteArray :=
  Proto.Wire.encodeBytes (Proto.Wire.encodeBytes ByteArray.empty 1 authority) 2 scope

private def encodeCommand (authority scope : ByteArray) (command : Command) : ByteArray :=
  let bytes := encodeScope authority scope
  match command with
  | .register trigger request candidate =>
    Proto.Wire.encodeBytes (Proto.Wire.encodeBytes (Proto.Wire.encodeBytes bytes 3 trigger) 4 request) 5 candidate
  | .lookup trigger => Proto.Wire.encodeBytes bytes 3 trigger
  | .latest | .inventory => bytes
  | .page after limit => putNumber (putNumber bytes 6 after) 7 (min limit maxPageSize).toUInt64

private def Method.decode (method : Method) (bytes : ByteArray) : Except String (ByteArray × ByteArray × Command) := do
  let shape := match method with
    | .register => scopeShape ++ #[bytesField 3, bytesField 4, bytesField 5]
    | .lookup => scopeShape.push (bytesField 3)
    | .latest | .inventory => scopeShape
    | .page => scopeShape ++ #[numberField 6, numberField 7]
  let fields ← fieldsOf bytes shape
  let command ← match method with
    | .register => pure (.register (getBytes fields 3) (getBytes fields 4) (getBytes fields 5))
    | .lookup => pure (.lookup (getBytes fields 3))
    | .latest => pure .latest
    | .inventory => pure .inventory
    | .page => pure (.page (← getNumber fields 6) (min (← getNumber fields 7).toNat maxPageSize))
  return (getBytes fields 1, getBytes fields 2, command)

private def encodeEntry (entry : Entry) : ByteArray := Id.run do
  let (trigger, run) := entry
  let bytes := Proto.Wire.encodeBytes ByteArray.empty 1 trigger
  let bytes := Proto.Wire.encodeBytes bytes 2 run.request
  let bytes := Proto.Wire.encodeBytes bytes 3 run.binding
  return putNumber (putNumber bytes 4 run.attempt.invocation) 5 run.attempt.number

private def decodeEntry (bytes : ByteArray) : Except String Entry := do
  let fields ← fieldsOf bytes #[bytesField 1, bytesField 2, bytesField 3, numberField 4, numberField 5]
  let invocation ← getNumber fields 4
  if invocation == 0 then throw "trigger receipt has no allocated invocation"
  return ⟨getBytes fields 1, ⟨getBytes fields 2, getBytes fields 3, ⟨invocation, ← getNumber fields 5⟩⟩⟩

private def encodeReply (authority scope : ByteArray) (result : Result) (entries : Array Entry) :
    Except String ByteArray := do
  let mut bytes := putNumber (encodeScope authority scope) 3 result.tag
  for entry in entries do
    let (trigger, run) := entry
    if bytes.size + trigger.size + run.request.size + run.binding.size > maxReplyBytes then
      throw "trigger registry reply exceeds its size limit"
    bytes := Proto.Wire.encodeBytes bytes 4 (encodeEntry entry)
    if bytes.size > maxReplyBytes then throw "trigger registry reply exceeds its size limit"
  return bytes

private def decodeReply (authority scope : ByteArray) (bytes : ByteArray) : Except String (Result × Array Entry) := do
  unless bytes.size ≤ maxReplyBytes do throw "trigger registry reply exceeds its size limit"
  let fields ← fieldsOf bytes (scopeShape ++ #[numberField 3, bytesField 4]) (some 4)
  unless getBytes fields 1 == authority && getBytes fields 2 == scope do
    throw "trigger registry reply names a different authority or scope"
  let result ← Result.read (← getNumber fields 3)
  let entries ← (fields.filter (·.number == 4)).mapM (decodeEntry ∘ Field.payload)
  return (result, entries)

private def execute (registry : ByteRegistry) (scope : ByteArray) : Command → IO (Result × Array Entry)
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

private def handle (authority : ByteArray) (registry : ByteRegistry) (method : Method) :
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

/-- Serve the supplied registry without adding storage policy. Failed
backend calls return an unavailable observation, including after an uncertain commit. -/
def register (server : _root_.Grpc.Server) (authority : ByteArray) (registry : ByteRegistry) : _root_.Grpc.Server :=
  (#[Method.register, .lookup, .latest, .page, .inventory]).foldl (init := server) fun listener method =>
    Hydra.Transport.Grpc.registerUnary listener service method.name (handle authority registry method)

/-- The Register entry installed on the native server. -/
def registerHandler (authority : ByteArray) (registry : ByteRegistry) : _root_.Grpc.UnaryHandler :=
  handle authority registry .register

/-- The actual size, decoding and authority checks for a Register request.
Identities here are bytes at the port, after wire decoding. -/
def Admitted (authority bytes scope trigger submission candidate : ByteArray) : Prop :=
  bytes.size ≤ maxRequestBytes ∧ authority.isEmpty = false ∧
    Method.register.decode bytes = .ok (authority, scope, .register trigger submission candidate)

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

/-- The admitted native method performs exactly the requested port call.
Capture its result before the wire response is considered. -/
theorem registerHandler_eq (authority bytes scope trigger submission candidate : ByteArray)
    (registry : ByteRegistry) (h : Admitted authority bytes scope trigger submission candidate) :
    registerHandler authority registry bytes = (do
      let answer ← (registry.ensure scope trigger submission candidate).toBaseIO
      return registrationResponse authority scope trigger answer) := by
  obtain ⟨size, named, decoded⟩ := h
  simp only [registerHandler, handle, not_lt.mpr size, ite_false, decoded, named, beq_self_eq_true,
    Bool.not_false, Bool.and_self, ite_true]
  funext s
  unfold execute
  have runPure {α} (a : α) (t : ST.Internal.Void IO.RealWorld) : (pure a : IO α) t = .ok a t := rfl
  have liftBind {α β} (x : BaseIO α) (k : α → IO β) :
      (liftM x >>= k) s = k (x s).val (x s).state := rfl
  simp only [liftBind, EIO.toBaseIO]
  erw [EST.bind_apply]
  cases result : registry.ensure scope trigger submission candidate s with
  | error e t => rfl
  | ok answer t =>
    cases answer <;> simp only [registrationResponse, encodeRegistration, runPure]
    all_goals split <;> simp_all only

/-- One admitted body chooses just one operation. -/
theorem Admitted.unique {authority bytes scope trigger submission candidate s t r c : ByteArray}
    (h : Admitted authority bytes scope trigger submission candidate)
    (h' : Admitted authority bytes s t r c) :
    scope = s ∧ trigger = t ∧ submission = r ∧ candidate = c := by
  simpa using h.2.2.symm.trans h'.2.2

/-- Apply the encoded receive budget before peer half-close, and require one
complete gRPC frame before handing the request to a unary operation. -/
def serveH2c (server : _root_.Grpc.Server) (config : H2.ServerConfig) : IO Unit :=
  let handler : H2.StreamHandler := server.handlerFor
  Hydra.Transport.Grpc.listenH2c config <| Hydra.Transport.Grpc.limitUnaryRequest maxRequestBytes fun stream headers data ended sent => do
    if ended then
      let frame := Bytes.Slice.ofByteArray data
      unless (Bytes.BE.readU32 frame 1).any (fun size => size.toNat + 5 == data.size) && frame.get! 0 ≤ 1 do
        let status := _root_.Grpc.Status.invalidArgument "trigger registry requires one unary request"
        return { headers := _root_.Grpc.Metadata.trailersOnly status }
    handler stream headers data ended sent

private def receive (authority : ByteArray) (endpoint : IO Endpoint) (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope : ByteArray) (command : Command) :
    IO ByteArray := do
  let request := encodeCommand authority scope command
  unless !authority.isEmpty && request.size ≤ maxRequestBytes do
    throw (IO.userError "empty trigger registry authority or oversized request")
  let ep ← endpoint
  ep.withConnectionBefore (← ep.deadline)
    (maxReceivedWireBytes := some maxReceivedWireBytes) (resolve := resolve) fun connection => do
      let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection maxReceivedWireBytes
        service command.method.name ep.authority request
      Hydra.Transport.Grpc.unaryBody "trigger registry" maxReplyBytes response

private def call (authority : ByteArray) (endpoint : IO Endpoint) (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope : ByteArray) (command : Command) :
    IO (Result × Array Entry) := do
  let response ← receive authority endpoint resolve scope command
  IO.ofExcept (decodeReply authority scope response)

private def validRegistration (trigger submission : ByteArray) (entry : Entry) : IO Unit := do
  unless entry.1 == trigger && entry.2.request == submission do
    throw (IO.userError "trigger registry reply changed the exact submission")

private def observed (call : IO (Result × Array Entry)) : IO (Array Entry) := do
  let (.observed, entries) ← call | throw (IO.userError "trigger registry read returned a write receipt")
  return entries

-- The same scope can have many rows. Avoid a quadratic comparison of
-- trigger bytes on an inventory larger than the normal recovery page.
private def uniqueBy {α β : Type} [BEq β] [Hashable β] (key : α → β)
    (seen : Std.HashSet β) : List α → Bool
  | [] => true
  | row :: rows => !seen.contains (key row) && uniqueBy key (seen.insert (key row)) rows

private theorem uniqueBy_iff {α β : Type} [BEq β] [Hashable β] [LawfulBEq β] (key : α → β)
    (seen : Std.HashSet β) (rows : List α) :
    uniqueBy key seen rows = true ↔
      (rows.map key).Nodup ∧ ∀ x ∈ rows, key x ∉ seen := by
  induction rows generalizing seen with
  | nil => simp [uniqueBy]
  | cons x xs ih =>
    simp [uniqueBy, ih, List.nodup_cons, Std.HashSet.mem_insert]
    grind

/-- Check the two identities in one scope, allowing arbitrary inventory order. -/
def distinct (rows : Array (ByteArray × Run ByteArray ByteArray)) : Bool :=
  uniqueBy Prod.fst ∅ rows.toList && uniqueBy (fun r => r.2.attempt.invocation) ∅ rows.toList

theorem distinct_iff (rows : Array (ByteArray × Run ByteArray ByteArray)) :
    distinct rows = true ↔
      (rows.toList.map Prod.fst).Nodup ∧ (rows.toList.map (·.2.attempt.invocation)).Nodup := by
  simp [distinct, uniqueBy_iff]

private def checkBatch (rows : Array Entry) : IO (Array Entry) := do
  unless distinct rows do throw (IO.userError "trigger registry repeated a trigger or invocation")
  return rows

private theorem batch_ok {found rows : Array Entry}
    {s t : ST.Internal.Void IO.RealWorld} (ok : checkBatch found s = .ok rows t) :
    found = rows ∧ distinct rows = true := by
  unfold checkBatch at ok
  split at ok
  · cases ok
    exact ⟨rfl, by assumption⟩
  · cases ok

private def single (call : IO (Result × Array Entry)) : IO (Option Entry) := do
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

/-- The body read by this page call, before decoding the scoped reply. -/
def PageBody (authority : ByteArray) (endpoint : IO Endpoint) (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope : ByteArray) (after : UInt64) (limit : Nat) (start : ST.Internal.Void IO.RealWorld)
    (body : ByteArray) : Prop :=
  ∃ finish, receive authority endpoint resolve scope (.page after limit) start = .ok body finish

/-- The client sends the capped limit. Different requested limits can
therefore give exactly the same body at the same initial IO state. -/
theorem pageBody_cap (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : Hydra.Transport.Grpc.AddressResolver) (scope : ByteArray) (after : UInt64) (limit : Nat)
    (start : ST.Internal.Void IO.RealWorld) (body : ByteArray) :
    PageBody authority endpoint resolve scope after limit start body ↔
      PageBody authority endpoint resolve scope after (min limit maxPageSize) start body := by
  simp only [PageBody, receive, encodeCommand, Command.method, min_assoc, min_self]
  rfl

/-- A scoped read reply carries rows but no page cursor or requested limit. -/
def ObservedRows (authority scope body : ByteArray) (rows : Array (ByteArray × Run ByteArray ByteArray)) : Prop :=
  decodeReply authority scope body = .ok (.observed, rows)

/-- The returned page contains exactly the rows decoded from this call's
body. The admission checks can reject a page but cannot change its rows. -/
theorem client_page {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver} {scope : ByteArray}
    {after : UInt64} {limit : Nat} {rows : Array (ByteArray × Run ByteArray ByteArray)}
    {s t : ST.Internal.Void IO.RealWorld}
    (returned : (client authority endpoint resolve).page scope after limit s = .ok rows t) :
    distinct rows = true ∧ rows.size ≤ min limit maxPageSize ∧
    ∃ body, PageBody authority endpoint resolve scope after limit s body ∧
      ∀ found, ObservedRows authority scope body found ↔ rows = found := by
  unfold client at returned
  dsimp only at returned
  obtain ⟨entries, _, read, rest⟩ := EST.bind_ok.mp returned
  have checked : entries = rows ∧ distinct rows = true ∧ entries.size ≤ min limit maxPageSize := by
    split at rest
    · obtain ⟨_, _, _, checked⟩ := EST.bind_ok.mp rest
      exact ⟨(batch_ok checked).1, (batch_ok checked).2, by assumption⟩
    · obtain ⟨_, _, impossible, _⟩ := EST.bind_ok.mp rest
      cases impossible
  obtain ⟨rfl, unique, size⟩ := checked
  unfold observed at read
  obtain ⟨⟨result, found⟩, _, called, observed⟩ := EST.bind_ok.mp read
  cases result <;> cases observed
  unfold call at called
  obtain ⟨body, finish, received, decoded⟩ := EST.bind_ok.mp called
  refine ⟨unique, size, body, ⟨finish, received⟩, ?_⟩
  cases h : decodeReply authority scope body with
  | error => rw [h] at decoded; cases decoded
  | ok pair =>
    rw [h] at decoded
    cases decoded
    simp [ObservedRows, h]

/-- The two multi-row reads reject repetition before returning any rows.
The provider must still establish completeness for the requested snapshot. -/
theorem client_distinct {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver} {scope : ByteArray}
    {rows : Array (ByteArray × Run ByteArray ByteArray)}
    {s t : ST.Internal.Void IO.RealWorld}
    (returned : (client authority endpoint resolve).inventory scope s = .ok rows t ∨
      ∃ after limit, (client authority endpoint resolve).page scope after limit s = .ok rows t) :
    distinct rows = true := by
  rcases returned with inventory | ⟨after, limit, page⟩
  · unfold client at inventory
    obtain ⟨_, _, _, checked⟩ := EST.bind_ok.mp inventory
    exact (batch_ok checked).2
  · exact (client_page page).1

/-- The unary adapter decoded a replay for this invocation. Correlating
that reply with one server response needs separate transport evidence. -/
def DecodedReplay (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope trigger submission candidate : ByteArray) (run : Run ByteArray ByteArray)
    (s t : ST.Internal.Void IO.RealWorld) : Prop :=
  call authority endpoint resolve scope (.register trigger submission candidate) s =
    .ok (.replayed, #[(trigger, run)]) t

/-- The client returns the recovered run intact. Its candidate can differ
from the original binding. -/
theorem client_replay {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {scope trigger submission candidate : ByteArray} {run : Run ByteArray ByteArray}
    {s t : ST.Internal.Void IO.RealWorld}
    (received : DecodedReplay authority endpoint resolve scope trigger submission candidate run s t)
    (same : run.request = submission) :
    (client authority endpoint resolve).ensure scope trigger submission candidate s = .ok (.replayed run) t := by
  unfold DecodedReplay at received
  unfold client
  dsimp only
  erw [EST.bind_of_ok _ received]
  change (validRegistration trigger submission (trigger, run) >>= fun _ =>
    pure (Registration.replayed run)) t = _
  simp [validRegistration, same]
  rfl

/-- No definitive response was obtained from the native adapter. -/
def Unanswered (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope trigger submission candidate : ByteArray) (s : ST.Internal.Void IO.RealWorld)
    (e : IO.Error) (t : ST.Internal.Void IO.RealWorld) : Prop :=
  call authority endpoint resolve scope (.register trigger submission candidate) s = .error e t

/-- An interrupted call supplies no receipt. It need not have reached a listener. -/
theorem client_uncertain {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {scope trigger submission candidate : ByteArray} {e : IO.Error}
    {s t : ST.Internal.Void IO.RealWorld}
    (failed : Unanswered authority endpoint resolve scope trigger submission candidate s e t) :
    (client authority endpoint resolve).ensure scope trigger submission candidate s = .error e t := by
  unfold client
  dsimp only
  exact EST.bind_error.mpr (.inl failed)

/-- The successful body actually consumed by this Register call, before
reply decoding or the client's submission and binding checks. -/
def RegisterBody (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : Hydra.Transport.Grpc.AddressResolver) (scope trigger submission candidate body : ByteArray)
    (s t : ST.Internal.Void IO.RealWorld) : Prop :=
  receive authority endpoint resolve scope (.register trigger submission candidate) s = .ok body t

private def entriesFor (trigger : ByteArray) :
    Registration ByteArray ByteArray → Result × Array Entry
  | .accepted run => (.accepted, #[(trigger, run)])
  | .replayed run => (.replayed, #[(trigger, run)])
  | .conflict => (.conflict, #[])
  | .exhausted => (.exhausted, #[])

/-- Codec agreement for this one receipt. Refusals carry no row. -/
def DecodesRegistration (authority scope trigger body : ByteArray)
    (answer : Registration ByteArray ByteArray) : Prop :=
  decodeReply authority scope body = .ok (entriesFor trigger answer)

private theorem registration_call {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {scope trigger submission candidate body : ByteArray}
    {s t : ST.Internal.Void IO.RealWorld} {answer : Registration ByteArray ByteArray}
    (heard : RegisterBody authority endpoint resolve scope trigger submission candidate body s t)
    (decoded : DecodesRegistration authority scope trigger body answer) :
    call authority endpoint resolve scope (.register trigger submission candidate) s =
      .ok (entriesFor trigger answer) t := by
  unfold RegisterBody at heard
  unfold DecodesRegistration at decoded
  unfold call
  erw [EST.bind_of_ok _ heard]
  rw [decoded]
  rfl

/-- A successful client can reject malformed runs, but cannot substitute a
different registration for the one decoded from the body it consumed. -/
theorem registration_of_client {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {scope trigger submission candidate body : ByteArray}
    {s t : ST.Internal.Void IO.RealWorld} {answer : Registration ByteArray ByteArray}
    (heard : RegisterBody authority endpoint resolve scope trigger submission candidate body s t)
    (decoded : DecodesRegistration authority scope trigger body answer)
    {result : Registration ByteArray ByteArray}
    (got : (client authority endpoint resolve).ensure scope trigger submission candidate s =
      .ok result t) : result = answer := by
  unfold client at got
  dsimp only at got
  erw [EST.bind_of_ok _ (registration_call heard decoded)] at got
  cases answer with
  | accepted run =>
    change (do
      validRegistration trigger submission (trigger, run)
      unless run.binding == candidate do
        throw (IO.userError "fresh trigger registry reply changed the candidate binding")
      pure (Registration.accepted run)) t = _ at got
    obtain ⟨_, _, _, checked⟩ := EST.bind_ok.mp got
    split at checked
    · exact (EST.Out.ok.inj checked).1.symm
    · cases checked
  | replayed run =>
    change (validRegistration trigger submission (trigger, run) >>= fun _ =>
      pure (Registration.replayed run)) t = _ at got
    obtain ⟨_, _, _, returned⟩ := EST.bind_ok.mp got
    exact (EST.Out.ok.inj returned).1.symm
  | conflict | exhausted => exact (EST.Out.ok.inj got).1.symm

/-- A decoded result survives the remaining checks if successful runs
match the submission and fresh acceptances bind the offered candidate.
A replay is allowed to recover a different binding. -/
theorem client_registration {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {scope trigger submission candidate body : ByteArray}
    {s t : ST.Internal.Void IO.RealWorld} {answer : Registration ByteArray ByteArray}
    (heard : RegisterBody authority endpoint resolve scope trigger submission candidate body s t)
    (decoded : DecodesRegistration authority scope trigger body answer)
    (valid : match answer with
      | .accepted run => run.request = submission ∧ run.binding = candidate
      | .replayed run => run.request = submission
      | _ => True) :
    (client authority endpoint resolve).ensure scope trigger submission candidate s = .ok answer t := by
  have called := registration_call heard decoded
  unfold client
  dsimp only
  erw [EST.bind_of_ok _ called]
  cases answer with
  | accepted run =>
    obtain ⟨request, binding⟩ := valid
    change (do
      validRegistration trigger submission (trigger, run)
      unless run.binding == candidate do
        throw (IO.userError "fresh trigger registry reply changed the candidate binding")
      pure (Registration.accepted run)) t = _
    simp [validRegistration, request, binding]
    rfl
  | replayed run =>
    change run.request = submission at valid
    change (validRegistration trigger submission (trigger, run) >>= fun _ =>
      pure (Registration.replayed run)) t = _
    simp [validRegistration, valid]
    rfl
  | conflict | exhausted => rfl

/-- Correlating the authority, scope and decoded result cannot distinguish
two triggers whose requests were refused in the same way. -/
theorem refusal_omits_trigger (authority scope first second : ByteArray) :
    encodeRegistration authority scope first .conflict =
      encodeRegistration authority scope second .conflict ∧
    encodeRegistration authority scope first .exhausted =
      encodeRegistration authority scope second .exhausted := ⟨rfl, rfl⟩

end Hydra.Controller.JobsetRunRegistry.Grpc
