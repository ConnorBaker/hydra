import Grpc.Health
import Grpc.Server
import HydraFoundation.EST
import HydraPlacementRpc.Grpc.Generated
import HydraPlacement.Snapshot
import HydraPlacementRpcConfig.RemotePlanner
import HydraTransport.Grpc.Reply
import Std.Data.HashSet.Basic

/-! A standalone planning service over caller-supplied snapshots. Granting a
reservation against current authority is a subsequent operation. -/

namespace Hydra.Scheduler.Grpc

open hydra_scheduler_v1 (PlanReply PlanRequest PlanningRequest)
open Proto.Wire (WireType)
open Hydra.Scheduler.Envelope (Limits)
open Hydra.Transport.Grpc (AddressResolver Endpoint systemResolve)

private def service := "hydra.scheduler.v1.Scheduler"
private def method := "Plan"

/-- Maximum application request size in bytes. -/
def maxRequestBytes : Nat := Envelope.defaultBytes

/-- Maximum application reply size in bytes. -/
def maxReplyBytes : Nat := maxRequestBytes

private abbrev FieldSpec := WireType × Bool
private def textField : FieldSpec := (.lengthDelimited, true)
private def nestedField : FieldSpec := (.lengthDelimited, false)
private def enumField : FieldSpec := (.varint, false)

/-- Validate the singular fields used by the generated scalar codecs. -/
def checkFields (bytes : ByteArray) (expected : Array (WireType × Bool)) : Except String Unit := do
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes)
  let mut seen := Array.replicate expected.size false
  for field in fields do
    unless field.number > 0 && field.number < 2^29 do throw "invalid protobuf field number"
    let index := field.number - 1
    if let some (wireType, isText) := expected[index]? then
      unless field.wireType == wireType do throw s!"wrong wire type for field {field.number}"
      if seen[index]! then throw s!"duplicate singular field {field.number}"
      seen := seen.set! index true
      if isText && (String.fromUTF8? field.payload).isNone then
        throw s!"invalid UTF-8 for field {field.number}"
      if wireType == .varint then
        let (value, _) ← Proto.Wire.decodeVarint (Bytes.Slice.ofByteArray field.payload) 0
        unless value.toNat < UInt32.size do throw s!"field {field.number} exceeds uint32"

/- The generator uses byte fields for nested messages. Collections use the
   library's repeated length-delimited representation. -/
private def decodeEntries (bytes : ByteArray) : Except String (Array ByteArray) := do
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes)
  let mut entries := #[]
  for field in fields do
    unless field.number > 0 && field.number < 2^29 do throw "invalid protobuf field number"
    if field.number == 1 then
      unless field.wireType == .lengthDelimited do throw "invalid batch entry wire type"
      entries := entries.push field.payload
  return entries

private def encodeEntries (entries : Array α) (encode : α → ByteArray) : ByteArray :=
  entries.foldl (fun bytes entry => Proto.Wire.encodeBytes bytes 1 (encode entry)) ByteArray.empty

private def quantity (value : String) : Except String Nat := do
  if value != "0" && value.startsWith "0" then
    throw "resource quantity requires canonical decimal notation"
  let some units := value.toNat? | throw "resource quantity requires an unsigned decimal integer"
  return units

private def decodeVector (bytes : ByteArray) (label : String) : Except String (Array (String × Nat)) := do
  let rows ← decodeEntries bytes
  let mut seen : Std.HashSet String := {}
  let mut values := #[]
  for row in rows do
    checkFields row #[textField, textField]
    let wire ← hydra_scheduler_v1.Resource.decode row
    if seen.contains wire.name then throw s!"duplicate resource name in {label}"
    let units ← quantity wire.units
    values := values.push (wire.name, units)
    seen := seen.insert wire.name
  return values

private def normalizeVector (names : Array String) (declared : Std.HashSet String)
    (values : Array (String × Nat)) (missing : Option Nat) : Except String (Array Nat) := do
  let mut byName : Std.HashMap String Nat := {}
  for (name, units) in values do
    unless declared.contains name do throw s!"resource {repr name} has no capacity in this snapshot"
    byName := byName.insert name units
  names.mapM fun name =>
    ((byName[name]?).or missing).elim (throw s!"missing held load for resource {repr name}") pure

private def decodeAlternative (names : Array String) (declared : Std.HashSet String)
    (bytes : ByteArray) : Except String Snapshot.Alternative := do
  checkFields bytes #[textField, textField, nestedField]
  let offered ← hydra_scheduler_v1.Alternative.decode bytes
  let charges ← normalizeVector names declared (← decodeVector offered.demand "demand") (some 0)
  return ⟨offered.id, offered.machine, charges⟩

/-- Decode a complete request page against the upload's fixed resource vector. -/
def decodeRequestBatch (resources : Array Snapshot.Resource) (bytes : ByteArray) :
    Except String (Array Snapshot.Request) := do
  let names := resources.map (·.name)
  let declared := names.foldl (fun (set : Std.HashSet String) name => set.insert name) {}
  (← decodeEntries bytes).mapM fun row => do
    checkFields row #[textField, enumField, nestedField]
    let wire ← PlanningRequest.decode row
    let kind : Snapshot.Kind ← match wire.kind with
      | 1 => pure .evaluation
      | 2 => pure .realization
      | _ => throw "request kind must be EVALUATION or REALIZATION"
    let alternatives ← (← decodeEntries wire.alternatives).mapM (decodeAlternative names declared)
    return (⟨wire.id, kind, alternatives⟩ : Snapshot.Request)

/-- Decode a scheduler snapshot from its common protobuf schema. -/
def decodeRequest (bytes : ByteArray) : Except String Snapshot := do
  checkFields bytes #[textField, nestedField, nestedField, nestedField]
  let request ← PlanRequest.decode bytes
  let capacity ← decodeVector request.capacity "capacity"
  let names := capacity.map Prod.fst
  let declared := names.foldl (fun (set : Std.HashSet String) name => set.insert name) {}
  let held ← normalizeVector names declared (← decodeVector request.held "held") none
  let resources : Array Snapshot.Resource := capacity.zipWith (fun (name, limit) used => ⟨name, limit, used⟩) held
  let requests ← decodeRequestBatch resources request.requests
  return ⟨request.snapshot_id, resources, requests⟩

/-- Encode a selected reference in the common protobuf schema. -/
def encodeSelection (selection : Snapshot.Selection) : ByteArray :=
  hydra_scheduler_v1.Selection.encode ⟨selection.requestId, selection.alternative.id, selection.alternative.machine⟩

private def encodeReply (answer : Snapshot.Plan) : ByteArray :=
  PlanReply.encode ⟨answer.snapshotId, encodeEntries answer.selected encodeSelection⟩

/-- Process one decoded Plan request. An error carrying OK cannot
masquerade as a successful response with an empty message. -/
def handlePlan (planner : Snapshot → IO (Except _root_.Grpc.Status Snapshot.Plan))
    (limits : Limits) (bytes : ByteArray) : IO (ByteArray × _root_.Grpc.Status) := do
  if bytes.size > limits.requestBytes then
    return (ByteArray.empty, .resourceExhausted "scheduler request is too large")
  match decodeRequest bytes with
  | .error cause => return (ByteArray.empty, .invalidArgument cause)
  | .ok snapshot =>
    if let .error cause := Snapshot.validate snapshot ⟨snapshot.id, #[]⟩ then
      return (ByteArray.empty, .invalidArgument cause)
    match ← planner snapshot with
    | .error status =>
      if status.code == .ok then
        return (ByteArray.empty, .internal "planner returned OK as an error")
      return (ByteArray.empty, status)
    | .ok plan =>
      if let .error cause := Snapshot.validate snapshot plan then
        return (ByteArray.empty, .internal cause)
      let reply := encodeReply plan
      if reply.size > limits.replyBytes then
        return (ByteArray.empty, .resourceExhausted "scheduler reply is too large")
      return (reply, .ok)

/-- Register a planner behind the native unary endpoint. Validate its input
and check every successful result against the original snapshot. -/
def registerWithPlanner (base : _root_.Grpc.Server)
    (planner : Snapshot → IO (Except _root_.Grpc.Status Snapshot.Plan))
    (limits : Limits := .default) : _root_.Grpc.Server :=
  Hydra.Transport.Grpc.registerUnary base service method (handlePlan planner limits)

/-- The native scheduler listeners register Plan after the health service. -/
def nativeServer (planner : Snapshot → IO (Except _root_.Grpc.Status Snapshot.Plan))
    (limits : Limits) : _root_.Grpc.Server :=
  registerWithPlanner (_root_.Grpc.Health.register _root_.Grpc.Server.empty) planner limits

/-- The unary service's reference planner. -/
def firstFitPlanner (snapshot : Snapshot) : IO (Except _root_.Grpc.Status Snapshot.Plan) :=
  pure (snapshot.plan.mapError fun reason => .invalidArgument reason)

/-- Register the built-in first-fit planner. -/
def register (base : _root_.Grpc.Server) (limits : Limits := .default) : _root_.Grpc.Server :=
  registerWithPlanner base firstFitPlanner limits

/-- Share the transport's accepted-socket ownership and latency policy across
ordinary and upload planners. Keep the scheduler's IPv4 and localhost address
contract explicit instead of silently binding loopback for other names. -/
def listenH2c (config : H2.ServerConfig) (handler : H2.StreamHandler) : IO Unit := do
  let host := if config.host == "localhost" then "127.0.0.1" else config.host
  unless (Std.Net.IPv4Addr.ofString host).isSome do
    throw (IO.userError "planner listener requires a numeric IPv4 address or localhost")
  Hydra.Transport.Grpc.listenH2c { config with host } handler

/-- Serve the dedicated scheduler listener with an encoded request guard.
Register its planner with the same endpoint limits for decoded messages. -/
def serveH2c (server : _root_.Grpc.Server) (config : H2.ServerConfig)
    (limits : Limits := .default) : IO Unit :=
  listenH2c config (Hydra.Transport.Grpc.limitUnaryRequest limits.requestWireBytes server.handlerFor)

private def encodeVector (values : Array (String × Nat)) : ByteArray :=
  encodeEntries values fun (name, units) => hydra_scheduler_v1.Resource.encode ⟨name, toString units⟩

private def encodeAlternative (names : Array String) (offer : Snapshot.Alternative) : ByteArray :=
  let demanded := (names.zip offer.charges).filter fun (_, units) => units != 0
  hydra_scheduler_v1.Alternative.encode ⟨offer.id, offer.machine, encodeVector demanded⟩

private def encodePlanningRequest (names : Array String) (request : Snapshot.Request) : ByteArray :=
  let kind := match request.kind with | .evaluation => 1 | .realization => 2
  PlanningRequest.encode ⟨request.id, kind, encodeEntries request.alternatives (encodeAlternative names)⟩

/-- Encode a complete ordered request batch in the resource vector's order. -/
def encodeRequestBatch (resources : Array Snapshot.Resource) (requests : Array Snapshot.Request) :
    ByteArray :=
  encodeEntries requests (encodePlanningRequest (resources.map (·.name)))

/-- Encode one complete request entry, including its repeated-field wrapper. -/
def encodeRequestEntry (resources : Array Snapshot.Resource) (request : Snapshot.Request) :
    ByteArray :=
  encodeRequestBatch resources #[request]

/-- Encode a scheduler snapshot in the common protobuf schema. -/
def encodeRequest (snapshot : Snapshot) : ByteArray :=
  let capacity := snapshot.resources.map fun resource => (resource.name, resource.limit)
  let held := snapshot.resources.map fun resource => (resource.name, resource.held)
  PlanRequest.encode ⟨snapshot.id, encodeVector capacity, encodeVector held,
    encodeRequestBatch snapshot.resources snapshot.requests⟩

/-- Number of serialized bytes for a length-delimited protobuf field. -/
def fieldBytes (field length : Nat) : Nat :=
  let key := Proto.Wire.encodeKey ByteArray.empty field .lengthDelimited
  (Proto.Wire.encodeVarint key length.toUInt64).size + length

/-- A byte-bounded planning observation and the portion of the generation
order considered while forming it. -/
structure Window where
  snapshot : Snapshot
  lastConsidered : Option String
  oversized : Array String

/-- Visit stable generation identities in cyclic order after the cursor.
Take whole requests until the next fitting request would overflow the window.
Report requests that cannot fit individually and preserve the parent's order
among the requests sent in this window. The current resource vector is shared
with the parent snapshot. -/
def selectWindow (snapshot : Snapshot) (windowId : String) (after : Option String)
    (windowBytes : Nat := maxRequestBytes) (orderedPage : Bool := false) :
    Except String Window := do
  let empty := { snapshot with id := windowId, requests := #[] }
  let envelope := (encodeRequest empty).size
  if envelope > windowBytes then throw "scheduler snapshot metadata is too large"
  let fits (packed : Nat) := envelope + fieldBytes 4 packed ≤ windowBytes
  let ordered := if orderedPage then snapshot.requests else
    snapshot.requests.qsort fun left right => decide (left.id < right.id)
  let split := match if orderedPage then none else after with
    | none => 0
    | some cursor => (ordered.findIdx? fun request => decide (cursor < request.id)).getD ordered.size
  let names := snapshot.resources.map (·.name)
  let mut packed := 0
  let mut last := after
  let mut selected : Std.HashSet String := {}
  let mut oversized := #[]
  for request in ordered.extract split ++ ordered.extract 0 split do
    let size := fieldBytes 1 (encodePlanningRequest names request).size
    if !fits size then
      oversized := oversized.push request.id
    else
      if !fits (packed + size) then break
      packed := packed + size
      selected := selected.insert request.id
    last := some request.id
  return ⟨{ empty with requests := snapshot.requests.filter fun request => selected.contains request.id },
    last, oversized⟩

private def decodeSelection (snapshot : Snapshot) (bytes : ByteArray) : Except String Snapshot.Selection := do
  checkFields bytes #[textField, textField, textField]
  let wire ← hydra_scheduler_v1.Selection.decode bytes
  let some request := snapshot.requests.find? (·.id == wire.request_id)
    | throw "reply selected an unknown request"
  let some offered := request.alternatives.find? (fun alternative =>
      alternative.id == wire.alternative_id && alternative.machine == wire.machine)
    | throw "reply selected an alternative outside the request's offers"
  return ⟨request.id, request.kind, offered⟩

/-- Decode selections by recovering the exact offers supplied in the snapshot. -/
def decodeSelectionBatch (snapshot : Snapshot) (bytes : ByteArray) :
    Except String (Array Snapshot.Selection) := do
  (← decodeEntries bytes).mapM (decodeSelection snapshot)

private def decodeReply (snapshot : Snapshot) (bytes : ByteArray) : Except String Snapshot.Plan := do
  checkFields bytes #[textField, nestedField]
  let wire ← PlanReply.decode bytes
  unless wire.snapshot_id == snapshot.id do throw "reply snapshot differs from request"
  let selected ← decodeSelectionBatch snapshot wire.selected
  let result : Snapshot.Plan := ⟨wire.snapshot_id, selected⟩
  Snapshot.validate snapshot result
  return result

/-- Failures of the native scheduler client. -/
inductive PlanError where
  /-- The supplied snapshot or request envelope is invalid. -/
  | invalidRequest (message : String)
  /-- The channel call raised an I/O error. -/
  | transport (cause : IO.Error)
  /-- The peer returned an unsuccessful gRPC status. -/
  | status (status : _root_.Grpc.Status)
  /-- The response could not be accepted as a plan for the original snapshot. -/
  | invalidReply (message : String)

private def headerValues (headers : Array Hpack.HeaderField) (name : String) : Array ByteArray :=
  let encoded := _root_.Grpc.Metadata.ascii name
  headers.filterMap fun field => if field.name == encoded then some field.value else none

private def confirmedSuccess (trailers : Array Hpack.HeaderField) : Bool :=
  headerValues trailers "grpc-status" == #[_root_.Grpc.Metadata.ascii "0"]

private def receive (limits : Limits) (call : IO (Except String _root_.Grpc.CallResult)) :
    IO (Except PlanError ByteArray) := do
  match ← call.toBaseIO with
  | .error cause => return .error (.transport cause)
  | .ok (.error cause) => return .error (.invalidReply cause)
  | .ok (.ok response) =>
    unless response.status.code == .ok do return .error (.status response.status)
    unless confirmedSuccess response.trailers do
      return .error (.invalidReply "successful call requires grpc-status trailers")
    if response.message.size > limits.replyBytes then return .error (.invalidReply "scheduler reply is too large")
    return .ok response.message

/-- Validate one snapshot, invoke the supplied unary transport and check the response. -/
def planWith (limits : Limits) (call : ByteArray → IO (Except String _root_.Grpc.CallResult))
    (snapshot : Snapshot) : IO (Except PlanError Snapshot.Plan) := do
  match Snapshot.validate snapshot ⟨snapshot.id, #[]⟩ with
  | .error cause => return .error (.invalidRequest cause)
  | .ok () =>
    let bytes := encodeRequest snapshot
    if bytes.size > limits.requestBytes then return .error (.invalidRequest "scheduler request is too large")
    return (← receive limits (call bytes)) >>= fun payload => (decodeReply snapshot payload).mapError .invalidReply

/-- Request a plan over a caller-owned h2c connection, one call at a time.
Reconstruct exact offers and validate the whole plan against the original snapshot. -/
def planOn (channel : Hydra.Transport.Grpc.UnaryChannel) (snapshot : Snapshot) : IO (Except PlanError Snapshot.Plan) :=
  planWith .default (fun bytes => .ok <$> channel.call service method bytes) snapshot

/-- Evidence retained through the async deadline race. The response and
decoder worlds are erased. This concerns framing, independently of which
handler invocation supplied the bytes. -/
private def Framed (limit : Nat) (result : _root_.Grpc.CallResult) : Prop :=
  ∃ response before after,
    Hydra.Transport.Grpc.unaryResult limit response before = .ok result after

private def unaryResponse (limit : Nat) (response : H2.Response) :
    IO (Except String { result : _root_.Grpc.CallResult // Framed limit result }) := do
  match ← (MonadAttach.attach (Hydra.Transport.Grpc.unaryResult limit response)).toBaseIO with
  | .error cause => return .error cause.toString
  | .ok result => return .ok ⟨result.val, response, result.property⟩

private def checkedUnary (limits : Limits) (service method authority : String) (request : ByteArray)
    (connection : H2.ClientConn) : Std.Async.Async (Except String
      { result : _root_.Grpc.CallResult // Framed limits.replyBytes result }) := do
  let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection limits.receiveWireBytes
    service method authority request
  unaryResponse limits.replyBytes response

private def callNativeBefore (host : String) (address : Std.Net.SocketAddressV4)
    (deadline : Nat) (limits : Limits) (service method : String) (request : ByteArray) :
    IO (Except String _root_.Grpc.CallResult) := do
  let checked ← Hydra.Transport.Grpc.withConnectionBefore address deadline
    (checkedUnary limits service method host request)
    (some limits.receiveWireBytes)
  return checked.map Subtype.val

private def callEndpointBefore (endpoint : Endpoint) (deadline : Nat) (limits : Limits)
    (resolve : AddressResolver) (request : ByteArray) : IO (Except String _root_.Grpc.CallResult) := do
  -- Keep the established IPv4 meaning of `localhost` and the host-only HTTP authority.
  let resolvePlanner : AddressResolver := fun host port =>
    if host == "localhost" then pure #[.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, port⟩]
    else resolve host port
  let checked ← endpoint.withConnectionBefore deadline
    (checkedUnary limits service method endpoint.host request) (some limits.receiveWireBytes) resolvePlanner
  return checked.map Subtype.val

/-- Send a bounded unary protobuf payload across one owned native connection.
Only its complete checked success envelope supplies a received payload. -/
def unaryPayloadBefore (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat)
    (limits : Limits) (service method : String) (request : ByteArray) : IO (Except PlanError ByteArray) :=
  if request.size > limits.requestBytes then
    pure (.error (.invalidRequest "scheduler request is too large"))
  else
    receive limits (callNativeBefore host address deadline limits service method request)

/-- Request a validated plan on an owned connection before an absolute
deadline that covers the connection, HTTP/2 handshake, and unary exchange. -/
def planRemoteBefore (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat)
    (snapshot : Snapshot) (limits : Limits := .default) : IO (Except PlanError Snapshot.Plan) :=
  planWith limits (callNativeBefore host address deadline limits service method) snapshot

/-- Request a validated plan on an owned connection with a fresh time budget. -/
def planRemote (host : String) (address : Std.Net.SocketAddressV4) (timeoutMs : Nat)
    (snapshot : Snapshot) (limits : Limits := .default) : IO (Except PlanError Snapshot.Plan) := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  planRemoteBefore host address deadline snapshot limits

/-- Validate the snapshot before resolving a fresh Plan call. The same
deadline covers resolution, connection, handshake and the complete reply. -/
def planEndpointBefore (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot)
    (limits : Limits := .default) (resolve : AddressResolver := systemResolve) :
    IO (Except PlanError Snapshot.Plan) :=
  planWith limits (callEndpointBefore endpoint deadline limits resolve) snapshot

/-- Provide the diagnostic associated with unavailable or rejected advice. -/
def PlanError.message : PlanError → String
  | .transport cause => cause.toString
  | .status responseStatus => s!"gRPC status {responseStatus.code.toUInt32}: {responseStatus.message}"
  | .invalidRequest message | .invalidReply message => message

/-- Plan one queue window, restoring the parent's correlation identity.
An empty window needs no connection. -/
def planWindowWith (plan : Snapshot → IO (Except PlanError Snapshot.Plan))
    (parentId : String) (window : Snapshot) : IO (Except String Snapshot.Plan) := do
  if window.requests.isEmpty then return .ok ⟨parentId, #[]⟩
  let result ← plan window
  return (result.map fun advice => { advice with snapshotId := parentId }).mapError
    fun cause => s!"remote planner: {cause.message}"

/-- Plan one window with an already selected address. -/
def planWindowBefore (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat)
    (limits : Limits) (parentId : String) (window : Snapshot) : IO (Except String Snapshot.Plan) :=
  planWindowWith (fun snapshot => planRemoteBefore host address deadline snapshot limits) parentId window

/-- Validate the target without consulting the resolver. -/
def plannerEndpoint (remote : RemotePlanner) : Except String Endpoint := do
  return ⟨remote.host, ← remote.checkedPort, remote.timeoutMs⟩

/-- Configure a bounded native planner. Each invocation can observe new
addresses for the configured host. Retained grants require no fresh plan. -/
def configuredPlanner (remote : RemotePlanner) (resolve : AddressResolver := systemResolve) :
    IO (Snapshot → IO (Except String Snapshot.Plan)) := do
  let endpoint ← IO.ofExcept (plannerEndpoint remote)
  return fun observation => do
    let deadline ← endpoint.deadline
    let advice ← planEndpointBefore endpoint deadline observation remote.limits resolve
    return advice.mapError fun cause => s!"remote planner: {cause.message}"

end Hydra.Scheduler.Grpc

namespace Hydra.Scheduler.Grpc.Unary

open Hydra.Scheduler.Envelope (Limits)

local notation "World" => ST.Internal.Void IO.RealWorld
local notation "Result" => _root_.Grpc.CallResult

variable {limits : Limits} {before after : World} {s : Snapshot} {p : Snapshot.Plan}
  {call : ByteArray → IO (Except String Result)}

private theorem mappedFrame {action : IO (Except String {r : Result // Framed limits.replyBytes r})}
    {result : Result}
    (ok : (do
      let checked ← action
      return checked.map Subtype.val : IO (Except String Result)) before =
      .ok (.ok result) after) : Framed limits.replyBytes result := by
  obtain ⟨checked, _, _, returned⟩ := EST.bind_ok.mp ok
  cases checked with
  | error => cases returned
  | ok checked =>
    cases returned
    exact checked.property

private theorem framed {host serviceName methodName : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {bytes : ByteArray} {result : Result}
    (ok : callNativeBefore host address deadline limits serviceName methodName bytes before =
      .ok (.ok result) after) : Framed limits.replyBytes result :=
  mappedFrame ok

private theorem decode_valid {bytes : ByteArray} (ok : decodeReply s bytes = .ok p) :
    s.validate p = .ok () := by
  unfold decodeReply at ok
  simp only [bind, Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    assumption
  · cases ok

/-- A local request rejection precedes any connection attempt. The receive
path cannot report it, even on malformed replies or transport failure. -/
theorem unaryPayloadBefore_invalidRequest {host serviceName methodName cause : String}
    {address : Std.Net.SocketAddressV4} {deadline : Nat} {bytes : ByteArray}
    (failed : unaryPayloadBefore host address deadline limits serviceName methodName bytes before =
      .ok (.error (.invalidRequest cause)) after) :
    limits.requestBytes < bytes.size ∧
      cause = "scheduler request is too large" ∧ before = after := by
  unfold unaryPayloadBefore at failed
  split at failed
  · cases failed
    exact ⟨by assumption, rfl, rfl⟩
  unfold receive at failed
  obtain ⟨value, _, _, rest⟩ := EST.bind_ok.mp failed
  cases value with
  | error => cases rest
  | ok result =>
    cases result with
    | error => cases rest
    | ok reply =>
      simp only at rest
      split at rest <;> try cases rest
      split at rest <;> try cases rest
      split at rest <;> cases rest

private theorem received {action : IO (Except String Result)} {bytes : ByteArray}
    (ok : receive limits action before = .ok (.ok bytes) after) :
    ∃ reply, action before = .ok (.ok reply) after ∧
      (reply.status.code == .ok) = true ∧ confirmedSuccess reply.trailers = true ∧
      reply.message.size ≤ limits.replyBytes ∧ reply.message = bytes := by
  unfold receive at ok
  obtain ⟨value, middle, read, rest⟩ := EST.bind_ok.mp ok
  change EST.Out.ok (action.toBaseIO before).val (action.toBaseIO before).state = _ at read
  unfold EIO.toBaseIO at read
  cases h : action before with
  | error => rw [h] at read; cases read; cases rest
  | ok result =>
    rw [h] at read
    cases read
    cases result with
    | error => cases rest
    | ok reply =>
      simp only at rest
      split at rest <;> try cases rest
      split at rest <;> try cases rest
      split at rest <;> cases rest
      exact ⟨reply, rfl, by assumption, by assumption, by omega, rfl⟩

/-- The owned connection's attempt at the Plan method. An exception here
does not establish whether any bytes reached the planner. -/
def attempt (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat) (limits : Limits) :=
  callNativeBefore host address deadline limits service method

/-- A fresh Plan attempt with the original host and resolver. A transport
error alone does not establish whether the request reached a planner. -/
def endpointAttempt (endpoint : Hydra.Transport.Grpc.Endpoint) (deadline : Nat) (limits : Limits)
    (resolve : Hydra.Transport.Grpc.AddressResolver) :=
  callEndpointBefore endpoint deadline limits resolve

/-- A non-transport result includes the same checked response witness after
per-call resolution. This supplies no proof of the responding peer's identity. -/
theorem endpointAttempt_frame {endpoint : Hydra.Transport.Grpc.Endpoint} {deadline : Nat}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {bytes : ByteArray} {result : Result}
    (ok : endpointAttempt endpoint deadline limits resolve bytes before = .ok (.ok result) after) :
    ∃ response u v,
      Hydra.Transport.Grpc.unaryResult limits.replyBytes response u = .ok result v ∧
      ((result.status.code = .ok ∧ Hydra.Transport.Grpc.Decoded limits.replyBytes response result.message u v) ∨
        (result.status.code ≠ .ok ∧ response.data.isEmpty = true ∧ result.message = ByteArray.empty)) := by
  obtain ⟨response, u, v, checked⟩ := mappedFrame ok
  exact ⟨response, u, v, checked, Hydra.Transport.Grpc.unaryResult_session checked⟩

/-- A result of the owned Plan attempt has passed the shared unary decoder.
Only a success can contain a message. Decoder worlds belong to the callback
inside the deadline race. -/
theorem attempt_frame {host : String} {address : Std.Net.SocketAddressV4} {deadline : Nat}
    {bytes : ByteArray} {result : Result}
    (ok : attempt host address deadline limits bytes before = .ok (.ok result) after) :
    ∃ response u v,
      Hydra.Transport.Grpc.unaryResult limits.replyBytes response u = .ok result v ∧
      ((result.status.code = .ok ∧ Hydra.Transport.Grpc.Decoded limits.replyBytes response result.message u v) ∨
        (result.status.code ≠ .ok ∧ response.data.isEmpty = true ∧ result.message = ByteArray.empty)) := by
  obtain ⟨response, u, v, checked⟩ := framed ok
  exact ⟨response, u, v, checked, Hydra.Transport.Grpc.unaryResult_session checked⟩

/-- Every successful upload method receives one complete decoded message.
Matching the peer and the upload generation is a separate obligation. -/
theorem unaryPayloadBefore_frame {host serviceName methodName : String}
    {address : Std.Net.SocketAddressV4} {deadline : Nat} {request payload : ByteArray}
    (ok : unaryPayloadBefore host address deadline limits serviceName methodName request before =
      .ok (.ok payload) after) :
    request.size ≤ limits.requestBytes ∧ payload.size ≤ limits.replyBytes ∧
    ∃ response u v result,
      Hydra.Transport.Grpc.unaryResult limits.replyBytes response u = .ok result v ∧
      result.status.code = .ok ∧ result.message = payload ∧
      Hydra.Transport.Grpc.Decoded limits.replyBytes response payload u v := by
  unfold unaryPayloadBefore at ok
  split at ok
  · cases ok
  obtain ⟨result, ran, status, _, size, rfl⟩ := received ok
  obtain ⟨response, u, v, checked⟩ := framed ran
  have good := (Hydra.Transport.Grpc.status_ok_iff _).mp status
  have body := (Hydra.Transport.Grpc.unaryResult_session checked).resolve_right (fun bad => bad.1 good)
  exact ⟨Nat.le_of_not_gt (by assumption), size, response, u, v, result, checked, good, rfl, body.2⟩

/-- A status surfaced by any upload method has a checked, data-free
response witness. -/
theorem unaryPayloadBefore_refusal {host serviceName methodName : String}
    {address : Std.Net.SocketAddressV4} {deadline : Nat} {request : ByteArray} {status : _root_.Grpc.Status}
    (failed : unaryPayloadBefore host address deadline limits serviceName methodName request before =
      .ok (.error (.status status)) after) :
    ∃ response u v result,
      Hydra.Transport.Grpc.unaryResult limits.replyBytes response u = .ok result v ∧
      result.status = status ∧ status.code ≠ .ok ∧ response.data.isEmpty = true ∧
      result.message = ByteArray.empty := by
  unfold unaryPayloadBefore at failed
  split at failed
  · cases failed
  unfold receive at failed
  obtain ⟨_, _, read, rest⟩ := EST.bind_ok.mp failed
  let action := callNativeBefore host address deadline limits serviceName methodName request
  change EST.Out.ok (action.toBaseIO before).val (action.toBaseIO before).state = _ at read
  unfold EIO.toBaseIO at read
  cases run : action before with
  | error => rw [run] at read; cases read; cases rest
  | ok outcome =>
    rw [run] at read
    cases read
    cases outcome with
    | error => cases rest
    | ok result =>
      simp only at rest
      split at rest
      · split at rest <;> try cases rest
        split at rest <;> cases rest
      · rename_i bad
        cases rest
        obtain ⟨response, u, v, checked⟩ := framed run
        have empty := (Hydra.Transport.Grpc.unaryResult_session checked).resolve_left
          fun good => bad ((Hydra.Transport.Grpc.status_ok_iff _).mpr good.1)
        exact ⟨_, _, _, _, checked, rfl, empty⟩

/-- Observations from one successful unary client call. The peer can return
a reply unrelated to any solver run. -/
def Accepted (limits : Limits) (call : ByteArray → IO (Except String Result))
    (s : Snapshot) (p : Snapshot.Plan) (before after : World) : Prop :=
  s.validate ⟨s.id, #[]⟩ = .ok () ∧ (encodeRequest s).size ≤ limits.requestBytes ∧
    ∃ reply, call (encodeRequest s) before = .ok (.ok reply) after ∧
      (reply.status.code == .ok) = true ∧
      headerValues reply.trailers "grpc-status" == #[_root_.Grpc.Metadata.ascii "0"] ∧
      reply.message.size ≤ limits.replyBytes ∧ decodeReply s reply.message = .ok p

/-- The returned plan passes the original caller's validator. -/
theorem Accepted.valid (h : Accepted limits call s p before after) :
    s.validate p = .ok () := by
  obtain ⟨_, _, _, _, _, _, _, decoded⟩ := h
  exact decode_valid decoded

private theorem success (ok : planWith limits call s before = .ok (.ok p) after) :
    Accepted limits call s p before after := by
  unfold planWith at ok
  cases valid : s.validate ⟨s.id, #[]⟩ with
  | error => rw [valid] at ok; cases ok
  | ok value =>
    cases value
    simp only [valid] at ok
    split at ok
    · cases ok
    · rename_i bound
      obtain ⟨result, middle, got, done⟩ := EST.bind_ok.mp ok
      cases result with
      | error => cases done
      | ok bytes =>
        obtain ⟨reply, sent, status, trailers, size, rfl⟩ := received got
        change EST.Out.ok ((decodeReply s reply.message).mapError PlanError.invalidReply) middle =
          EST.Out.ok (.ok p) after at done
        cases decoded : decodeReply s reply.message with
        | error => rw [decoded] at done; cases done
        | ok =>
          rw [decoded] at done
          cases done
          exact ⟨valid, Nat.le_of_not_gt bound, reply, sent, status, trailers, size, decoded⟩

private theorem returned (h : Accepted limits call s p before after) :
    planWith limits call s before = .ok (.ok p) after := by
  obtain ⟨valid, fits, reply, sent, status, trailers, size, decoded⟩ := h
  unfold planWith
  simp only [valid, ite_eq_right (Nat.not_lt.mpr fits)]
  refine EST.bind_ok.mpr ⟨.ok reply.message, after, ?_, ?_⟩
  · unfold receive
    refine EST.bind_ok.mpr ⟨.ok (.ok reply), after, ?_, ?_⟩
    · let action := call (encodeRequest s)
      change EST.Out.ok (action.toBaseIO before).val (action.toBaseIO before).state = _
      unfold EIO.toBaseIO action
      rw [sent]
    · change confirmedSuccess reply.trailers = true at trailers
      simp only [status, trailers, ite_true, ite_eq_right (Nat.not_lt.mpr size)]
      rfl
  · change EST.Out.ok ((decodeReply s reply.message).mapError PlanError.invalidReply) after =
      EST.Out.ok (.ok p) after
    rw [decoded]
    rfl

/-- Exact success criterion for an arbitrary unary transport. -/
theorem success_iff :
    planWith limits call s before = .ok (.ok p) after ↔ Accepted limits call s p before after :=
  ⟨success, returned⟩

variable {host : String} {address : Std.Net.SocketAddressV4} {deadline : Nat}

/-- The owned connection must return the payload accepted by this invocation. -/
theorem remote_success_iff :
    planRemoteBefore host address deadline s limits before = .ok (.ok p) after ↔
      Accepted limits (attempt host address deadline limits) s p before after :=
  success_iff

/-- Endpoint resolution changes which connection supplies the advice. The
accepted reply still belongs to this attempt and passes the same checks. -/
theorem endpoint_success_iff {endpoint : Hydra.Transport.Grpc.Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver} :
    planEndpointBefore endpoint deadline s limits resolve before = .ok (.ok p) after ↔
      Accepted limits (endpointAttempt endpoint deadline limits resolve) s p before after :=
  success_iff

/-- The same checks apply after the supplied channel's unary operation. -/
theorem channel_success_iff {channel : Hydra.Transport.Grpc.UnaryChannel} :
    planOn channel s before = .ok (.ok p) after ↔
      Accepted .default (fun bytes => .ok <$> channel.call "hydra.scheduler.v1.Scheduler" "Plan" bytes)
        s p before after :=
  success_iff

/-- A failed transport action returns a cut even if the remote solver ran. -/
theorem remote_cut {cause : IO.Error} (valid : s.validate ⟨s.id, #[]⟩ = .ok ())
    (fits : (encodeRequest s).size ≤ limits.requestBytes)
    (failed : attempt host address deadline limits (encodeRequest s) before = .error cause after) :
    planRemoteBefore host address deadline s limits before = .ok (.error (.transport cause)) after := by
  change planWith limits (attempt host address deadline limits) s before = _
  unfold planWith
  simp only [valid, ite_eq_right (Nat.not_lt.mpr fits)]
  refine EST.bind_ok.mpr ⟨.error (.transport cause), after, ?_, rfl⟩
  unfold receive
  refine EST.bind_ok.mpr ⟨.error cause, after, ?_, rfl⟩
  let action := attempt host address deadline limits (encodeRequest s)
  change EST.Out.ok (action.toBaseIO before).val (action.toBaseIO before).state = _
  unfold EIO.toBaseIO action
  rw [failed]

/-- A constant transport can reuse the response from any successful
invocation at the same snapshot. It ignores its input and leaves state
unchanged, independent of any planner. -/
theorem replayable (ok : planWith limits call s before = .ok (.ok p) after) :
    ∃ reply : Result, ∀ world : World,
      planWith limits (fun _ => pure (.ok reply)) s world = .ok (.ok p) world := by
  obtain ⟨valid, fits, reply, _, status, trailers, size, decoded⟩ := success ok
  exact ⟨reply, fun _ => returned ⟨valid, fits, reply, rfl, status, trailers, size, decoded⟩⟩

/-- A returned error identifies how far the caller got. Rejection records
the status actually supplied by the transport, which can be local. -/
def Failed (limits : Limits) (call : ByteArray → IO (Except String Result))
    (s : Snapshot) (err : PlanError) (before after : World) : Prop :=
  let valid := s.validate ⟨s.id, #[]⟩ = .ok () ∧ (encodeRequest s).size ≤ limits.requestBytes
  let action := call (encodeRequest s) before
  match err with
  | .invalidRequest _ => before = after ∧ ¬ valid
  | .transport cause => valid ∧ action = .error cause after
  | .status status => valid ∧ ∃ response, action = .ok (.ok response) after ∧
      (response.status.code == .ok) = false ∧ response.status = status
  | .invalidReply _ => valid ∧ ∃ reply, action = .ok reply after ∧
      ∀ response, reply = .ok response → (response.status.code == .ok) = true ∧
        ¬ (confirmedSuccess response.trailers = true ∧ response.message.size ≤ limits.replyBytes ∧
          (decodeReply s response.message).isOk)

/-- Invert the running client's error at the transport boundary. -/
theorem failure {err : PlanError}
    (bad : planWith limits call s before = .ok (.error err) after) :
    Failed limits call s err before after := by
  unfold planWith at bad
  cases valid : s.validate ⟨s.id, #[]⟩ with
  | error =>
    rw [valid] at bad
    cases bad
    simp [Failed, valid]
  | ok value =>
    cases value
    simp only [valid] at bad
    split at bad
    · rename_i large
      cases bad
      simp [Failed, Nat.not_le.mpr large]
    rename_i fits
    have ready := And.intro valid (Nat.le_of_not_gt fits)
    obtain ⟨payload, mid, got, done⟩ := EST.bind_ok.mp bad
    unfold receive at got
    obtain ⟨value, state, read, rest⟩ := EST.bind_ok.mp got
    let action := call (encodeRequest s)
    change EST.Out.ok (action.toBaseIO before).val (action.toBaseIO before).state = _ at read
    unfold EIO.toBaseIO at read
    cases h : action before with
    | error =>
      rw [h] at read
      cases read; cases rest; cases done
      exact ⟨ready, h⟩
    | ok result =>
      rw [h] at read
      cases read
      cases result with
      | error =>
        cases rest; cases done
        exact ⟨ready, _, h, fun _ same => by cases same⟩
      | ok response =>
        simp only at rest
        split at rest
        · rename_i status
          split at rest
          · rename_i trailer
            split at rest
            · rename_i large
              cases rest; cases done
              refine ⟨ready, _, h, ?_⟩
              intro _ same
              cases same
              exact ⟨status, fun ok => Nat.not_le.mpr large ok.2.1⟩
            · cases rest
              change EST.Out.ok ((decodeReply s response.message).mapError PlanError.invalidReply) _ =
                EST.Out.ok (.error err) after at done
              cases decoded : decodeReply s response.message with
              | error =>
                rw [decoded] at done; cases done
                refine ⟨ready, _, h, ?_⟩
                intro _ same
                cases same
                exact ⟨status, by simp [decoded, Except.isOk, Except.toBool]⟩
              | ok => rw [decoded] at done; cases done
          · rename_i missing
            cases rest; cases done
            refine ⟨ready, _, h, ?_⟩
            intro _ same
            cases same
            exact ⟨status, fun ok => missing ok.1⟩
        · rename_i refused
          cases rest; cases done
          exact ⟨ready, response, h, Bool.eq_false_iff.mpr refused, rfl⟩

/-- Local rejection needs no property of the transport and leaves the
input world unchanged. -/
theorem preflight (bad : ¬ (s.validate ⟨s.id, #[]⟩ = .ok () ∧
    (encodeRequest s).size ≤ limits.requestBytes)) :
    ∃ message, planWith limits call s before = .ok (.error (.invalidRequest message)) before := by
  unfold planWith
  cases valid : s.validate ⟨s.id, #[]⟩ with
  | error cause => exact ⟨cause, rfl⟩
  | ok value =>
    cases value
    have large := Nat.lt_of_not_ge (fun fits => bad ⟨valid, fits⟩)
    simp only [ite_eq_left large]
    exact ⟨_, rfl⟩

end Hydra.Scheduler.Grpc.Unary
