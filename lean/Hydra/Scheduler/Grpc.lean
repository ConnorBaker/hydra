import Grpc.Channel
import Grpc.Server
import Hydra.Scheduler.Grpc.Generated
import Hydra.Scheduler.Snapshot

/-! A standalone planning service over caller-supplied snapshots. Granting a
reservation against current authority is a subsequent operation. -/

namespace Hydra.Scheduler.Grpc

open hydra_scheduler_v1 (PlanReply PlanRequest PlanningRequest)
open Proto.Wire (WireType)

private def service := "hydra.scheduler.v1.Scheduler"
private def method := "Plan"

/-- Maximum application request size in bytes. -/
def maxRequestBytes : Nat := 256 * 1024

/-- Maximum application reply size in bytes. -/
def maxReplyBytes : Nat := maxRequestBytes

private abbrev FieldSpec := WireType × Bool
private def textField : FieldSpec := (.lengthDelimited, true)
private def nestedField : FieldSpec := (.lengthDelimited, false)
private def enumField : FieldSpec := (.varint, false)

/-- Validate the singular fields used by the generated scalar codecs. -/
private def checkFields (bytes : ByteArray) (expected : Array FieldSpec) : Except String Unit := do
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

private def decodeRequest (bytes : ByteArray) : Except String Snapshot := do
  checkFields bytes #[textField, nestedField, nestedField, nestedField]
  let request ← PlanRequest.decode bytes
  let capacity ← decodeVector request.capacity "capacity"
  let names := capacity.map Prod.fst
  let declared := names.foldl (fun (set : Std.HashSet String) name => set.insert name) {}
  let held ← normalizeVector names declared (← decodeVector request.held "held") none
  let resources : Array Snapshot.Resource := capacity.zipWith (fun (name, limit) used => ⟨name, limit, used⟩) held
  let requests ← (← decodeEntries request.requests).mapM fun row => do
    checkFields row #[textField, enumField, nestedField]
    let wire ← PlanningRequest.decode row
    let kind : Snapshot.Kind ← match wire.kind with
      | 1 => pure .evaluation
      | 2 => pure .realization
      | _ => throw "request kind must be EVALUATION or REALIZATION"
    let alternatives ← (← decodeEntries wire.alternatives).mapM (decodeAlternative names declared)
    return (⟨wire.id, kind, alternatives⟩ : Snapshot.Request)
  return ⟨request.snapshot_id, resources, requests⟩

private def encodeSelection (selection : Snapshot.Selection) : ByteArray :=
  hydra_scheduler_v1.Selection.encode ⟨selection.requestId, selection.alternative.id, selection.alternative.machine⟩

private def encodeReply (answer : Snapshot.Plan) : ByteArray :=
  PlanReply.encode ⟨answer.snapshotId, encodeEntries answer.selected encodeSelection⟩

/-- Register the native unary planning endpoint and validate its full result. -/
def register (base : _root_.Grpc.Server) : _root_.Grpc.Server :=
  _root_.Grpc.Server.register base service method fun bytes => do
    if bytes.size > maxRequestBytes then
      return (ByteArray.empty, .resourceExhausted "scheduler request is too large")
    match decodeRequest bytes with
    | .error cause => return (ByteArray.empty, .invalidArgument cause)
    | .ok snapshot =>
      match Snapshot.plan snapshot with
      | .error cause => return (ByteArray.empty, .invalidArgument cause)
      | .ok plan =>
        if let .error cause := Snapshot.validate snapshot plan then
          return (ByteArray.empty, .internal cause)
        let reply := encodeReply plan
        if reply.size > maxReplyBytes then
          return (ByteArray.empty, .resourceExhausted "scheduler reply is too large")
        return (reply, .ok)

private def encodeVector (values : Array (String × Nat)) : ByteArray :=
  encodeEntries values fun (name, units) => hydra_scheduler_v1.Resource.encode ⟨name, toString units⟩

private def encodeAlternative (names : Array String) (offer : Snapshot.Alternative) : ByteArray :=
  let demanded := (names.zip offer.charges).filter fun (_, units) => units != 0
  hydra_scheduler_v1.Alternative.encode ⟨offer.id, offer.machine, encodeVector demanded⟩

private def encodePlanningRequest (names : Array String) (request : Snapshot.Request) : ByteArray :=
  let kind := match request.kind with | .evaluation => 1 | .realization => 2
  PlanningRequest.encode ⟨request.id, kind, encodeEntries request.alternatives (encodeAlternative names)⟩

private def encodeRequest (snapshot : Snapshot) : ByteArray :=
  let names := snapshot.resources.map (·.name)
  let capacity := snapshot.resources.map fun resource => (resource.name, resource.limit)
  let held := snapshot.resources.map fun resource => (resource.name, resource.held)
  PlanRequest.encode ⟨snapshot.id, encodeVector capacity, encodeVector held,
    encodeEntries snapshot.requests (encodePlanningRequest names)⟩

private def decodeSelection (snapshot : Snapshot) (bytes : ByteArray) : Except String Snapshot.Selection := do
  checkFields bytes #[textField, textField, textField]
  let wire ← hydra_scheduler_v1.Selection.decode bytes
  let some request := snapshot.requests.find? (·.id == wire.request_id)
    | throw "reply selected an unknown request"
  let some offered := request.alternatives.find? (fun alternative =>
      alternative.id == wire.alternative_id && alternative.machine == wire.machine)
    | throw "reply selected an alternative outside the request's offers"
  return ⟨request.id, request.kind, offered⟩

private def decodeReply (snapshot : Snapshot) (bytes : ByteArray) : Except String Snapshot.Plan := do
  checkFields bytes #[textField, nestedField]
  let wire ← PlanReply.decode bytes
  unless wire.snapshot_id == snapshot.id do throw "reply snapshot differs from request"
  let selected ← (← decodeEntries wire.selected).mapM (decodeSelection snapshot)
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

private def confirmedSuccess (response : _root_.Grpc.CallResult) : Bool :=
  let header := _root_.Grpc.Metadata.ascii "grpc-status"
  let status := response.trailers.filterMap fun field => if field.name == header then some field.value else none
  status == #[_root_.Grpc.Metadata.ascii "0"]

/-- Request a plan over a native Lean channel, with one in-flight call per
channel. Reconstruct exact offers and validate the whole plan against the
original snapshot. -/
def planOn (channel : _root_.Grpc.Channel) (snapshot : Snapshot) : IO (Except PlanError Snapshot.Plan) := do
  match Snapshot.validate snapshot ⟨snapshot.id, #[]⟩ with
  | .error cause => return .error (.invalidRequest cause)
  | .ok () =>
    let bytes := encodeRequest snapshot
    if bytes.size > maxRequestBytes then return .error (.invalidRequest "scheduler request is too large")
    match ← (_root_.Grpc.Channel.unary channel service method bytes).toBaseIO with
    | .error cause => return .error (.transport cause)
    | .ok response =>
      unless response.status.code == .ok do return .error (.status response.status)
      unless confirmedSuccess response do return .error (.invalidReply "successful call requires grpc-status trailers")
      if response.message.size > maxReplyBytes then return .error (.invalidReply "scheduler reply is too large")
      return (decodeReply snapshot response.message).mapError .invalidReply

end Hydra.Scheduler.Grpc
