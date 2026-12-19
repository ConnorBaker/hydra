module

public import Grpc.Health
public import Grpc.Server
public import HydraPlacementRpc.Grpc.Generated
public import HydraPlacement.Snapshot
public import HydraPlacementRpc.RemotePlanner
public import HydraTransport.Grpc
public import Std.Data.HashSet.Basic

/-! A standalone planning service over caller-supplied snapshots. Granting a
reservation against current authority is a subsequent operation. -/

public section

namespace Hydra.Scheduler.Grpc

open hydra_scheduler_v1 (PlanReply PlanRequest PlanningRequest)

open Proto.Wire (WireType)

open Hydra.Scheduler.Envelope (Limits)

open Hydra.Transport.Grpc (AddressResolver Endpoint systemResolve)

private def service := "hydra.scheduler.v1.Scheduler"

def method := "Plan"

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
      if seen.getD index false then throw s!"duplicate singular field {field.number}"
      seen := seen.setIfInBounds index true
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

def encodeReply (answer : Snapshot.Plan) : ByteArray :=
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

def decodeReply (snapshot : Snapshot) (bytes : ByteArray) : Except String Snapshot.Plan := do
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

def headerValues (headers : Array Hpack.HeaderField) (name : String) : Array ByteArray :=
  let encoded := _root_.Grpc.Metadata.ascii name
  headers.filterMap fun field => if field.name == encoded then some field.value else none

def confirmedSuccess (trailers : Array Hpack.HeaderField) : Bool :=
  headerValues trailers "grpc-status" == #[_root_.Grpc.Metadata.ascii "0"]

def receive (limits : Limits) (call : IO (Except String _root_.Grpc.CallResult)) :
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
def Framed (limit : Nat) (result : _root_.Grpc.CallResult) : Prop :=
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

def callNativeBefore (host : String) (address : Std.Net.SocketAddressV4)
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

local notation "Result" => _root_.Grpc.CallResult

/-- The owned connection's attempt at the Plan method. An exception here
does not establish whether any bytes reached the planner. -/
def attempt (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat) (limits : Limits) :=
  callNativeBefore host address deadline limits service method

/-- A fresh Plan attempt with the original host and resolver. A transport
error alone does not establish whether the request reached a planner. -/
def endpointAttempt (endpoint : Hydra.Transport.Grpc.Endpoint) (deadline : Nat) (limits : Limits)
    (resolve : Hydra.Transport.Grpc.AddressResolver) :=
  callEndpointBefore endpoint deadline limits resolve

end Hydra.Scheduler.Grpc.Unary
