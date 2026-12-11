import Hydra.Protocol.PlacementUpload
import Hydra.Scheduler.Grpc
import Hydra.Scheduler.Grpc.UploadGenerated
import Hydra.Completion.Sql
import Std.Sync.Mutex

/-! Positional placement upload over bounded native unary exchanges. The
planner sees one sealed snapshot. The caller accepts only a complete plan. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol.Placement.Upload (Header Page assemble)
open Hydra.Scheduler (Snapshot)
open Hydra.Scheduler.Envelope (Limits)
open hydra_scheduler_v1 (UploadHeader UploadInputPage UploadPosition UploadAck UploadOutputPage UploadId)
open Proto.Wire (WireType)

def service := "hydra.scheduler.v1.SnapshotUpload"

/-- An in-memory upload endpoint's retained-state policy. Byte accounting
charges serialized input messages and retained encoded selections. -/
structure Policy where
  /-- Maximum active uploads, including a solver still running after a cut. -/
  active : Nat := 8
  /-- Maximum charged byte total per upload. -/
  retainedBytes : Nat
  /-- Idle states can expire once this many monotonic milliseconds pass. -/
  idleMs : Nat := 60000

private abbrev Status := _root_.Grpc.Status
private abbrev Transfer := ExceptT Status IO

private inductive Phase where
  | receiving (bytes next : Nat) (pages : Array Page)
  | planning
  | finished (result : Except Status (Array ByteArray))

private structure Entry where
  header : Header
  touched : Nat
  phase : Phase

private abbrev Entries := Std.HashMap String Entry

private structure State where
  policy : Policy
  entries : Std.Mutex Entries
  planner : Snapshot → IO (Except Status Snapshot.Plan)

private def retain (now idle : Nat) (entry : Entry) : Bool :=
  match entry.phase with
  | .planning => true
  | _ => now - entry.touched < idle

private def edit (state : State) (operation : Nat → Entries → Except Status (α × Entries)) :
    Transfer α := ExceptT.mk do
  let now ← IO.monoMsNow
  state.entries.atomically do
    let entries := (← get).filter fun _ entry => retain now state.policy.idleMs entry
    set entries
    match operation now entries with
    | .error error => return .error error
    | .ok (result, next) =>
      set next
      return .ok result

private def entry (entries : Entries) (id : String) : Except Status Entry := do
  let some upload := entries[id]?
    | throw ⟨.notFound, "unknown or expired placement upload", none⟩
  return upload

private def failedPrecondition (message : String) : Status :=
  ⟨.failedPrecondition, message, none⟩

private def position (value : String) : Except Status Nat := do
  let some number := value.toNat? | throw (.invalidArgument "invalid upload position or extent")
  unless toString number == value do throw (.invalidArgument "upload positions require canonical decimal")
  return number

private def ack (id : String) (header : Header) (atPosition total : Nat) : UploadAck :=
  ⟨id, header.id, toString atPosition, toString total⟩

private def begin (state : State) (wire : UploadHeader) (bytes : Nat) : Transfer UploadAck := do
  let count ← ExceptT.mk (pure (position wire.request_count))
  let header ← ExceptT.mk (pure ((Grpc.decodeRequest wire.snapshot).mapError fun cause =>
    .invalidArgument cause))
  unless header.requests.isEmpty do throw (.invalidArgument "upload header cannot carry requests")
  if let .error cause := Snapshot.validate header ⟨header.id, #[]⟩ then
    throw (.invalidArgument cause)
  let header : Header := ⟨header.id, header.resources, count⟩
  let token := Hydra.Completion.Sql.encodeBlob (← IO.getRandomBytes 32)
  edit state fun now entries => do
    if entries.size ≥ state.policy.active || bytes > state.policy.retainedBytes then
      throw (.resourceExhausted "placement upload retention limit")
    if entries.contains token then throw (.internal "placement upload identity collision")
    return (ack token header 0 count, entries.insert token ⟨header, now, .receiving bytes 0 #[]⟩)

private def append (state : State) (wire : UploadInputPage) (bytes : Nat) : Transfer UploadAck :=
  edit state fun now entries => do
    let upload ← entry entries wire.upload_id
    let offset ← position wire.offset
    let .receiving charged next pages := upload.phase
      | throw (failedPrecondition "placement upload is sealed")
    let requests ← (Grpc.decodeRequestBatch upload.header.resources wire.requests).mapError fun cause =>
      .invalidArgument cause
    if requests.isEmpty then throw (.invalidArgument "placement upload page cannot be empty")
    let page : Page := ⟨offset, requests.toList⟩
    let endAt := offset + requests.size
    let response := ack wire.upload_id upload.header endAt upload.header.requestCount
    if offset < next then
      unless (pages.find? (·.offset == offset)).any (fun prior => decide (prior = page)) do
        throw (failedPrecondition "placement upload replay changed an accepted page")
      return (response, entries.insert wire.upload_id { upload with touched := now })
    unless offset == next && endAt ≤ upload.header.requestCount do
      throw (failedPrecondition "placement upload page is outside its contiguous extent")
    if charged + bytes > state.policy.retainedBytes then
      throw (.resourceExhausted "placement upload retention limit")
    let phase := .receiving (charged + bytes) endAt (pages.push page)
    return (response, entries.insert wire.upload_id { upload with phase, touched := now })

private inductive Close where
  | compute (pages : Array Page)
  | retained (result : Except Status (Array ByteArray))

private def close (state : State) (wire : UploadPosition) :
    Transfer (Header × Close) :=
  edit state fun now entries => do
    let upload ← entry entries wire.upload_id
    unless (← position wire.position) == upload.header.requestCount do
      throw (failedPrecondition "placement upload close changed its declared extent")
    match upload.phase with
    | .planning => throw (.unavailable "placement upload is still planning")
    | .finished result =>
      return ((upload.header, .retained result), entries.insert wire.upload_id { upload with touched := now })
    | .receiving _ next pages =>
      unless next == upload.header.requestCount do
        throw (failedPrecondition "placement upload closed before its exact extent")
      let started := { upload with phase := .planning, touched := now }
      return ((upload.header, .compute pages), entries.insert wire.upload_id started)

private def solve (state : State) (header : Header) (pages : Array Page) :
    IO (Except Status (Array ByteArray)) := do
  let some snapshot := assemble header pages.toList
    | return .error (failedPrecondition "placement upload closed before its exact extent")
  if let .error cause := Snapshot.validate snapshot ⟨snapshot.id, #[]⟩ then
    return .error (.invalidArgument cause)
  let result ← (state.planner snapshot).toBaseIO
  return do
    let status ← result.mapError fun cause => .internal cause.toString
    let plan ← status
    (Snapshot.validate snapshot plan).mapError fun cause => .internal cause
    let rows := plan.selected.map fun selection =>
      Proto.Wire.encodeBytes ByteArray.empty 1 (Grpc.encodeSelection selection)
    if rows.foldl (fun size row => size + row.size) 0 > state.policy.retainedBytes then
      throw (.resourceExhausted "placement upload result retention limit")
    return rows

private def finish (state : State) (wire : UploadPosition) : Transfer UploadAck := do
  let (header, action) ← close state wire
  let result : Except Status (Array ByteArray) ← match action with
    | .retained result => pure result
    | .compute pages => do
      let result ← liftM (m := IO) (solve state header pages)
      edit state fun now entries => do
        let upload ← entry entries wire.upload_id
        let finished := { upload with phase := .finished result, touched := now }
        return (result, entries.insert wire.upload_id finished)
  let rows ← ExceptT.mk (pure result)
  return ack wire.upload_id header 0 rows.size

private def read (state : State) (limits : Limits) (wire : UploadPosition) : Transfer UploadOutputPage := do
  let (header, rows, offset) ← edit state fun now entries => do
    let upload ← entry entries wire.upload_id
    let offset ← position wire.position
    let .finished result := upload.phase | throw (failedPrecondition "placement upload has no sealed plan")
    let rows ← result
    unless offset ≤ rows.size do throw (.outOfRange "placement selection offset is outside the plan")
    return ((upload.header, rows, offset), entries.insert wire.upload_id { upload with touched := now })
  let range := (ack wire.upload_id header offset rows.size).encode
  let overhead := (UploadOutputPage.encode ⟨range, ByteArray.empty⟩).size
  let mut selected := ByteArray.empty
  for index in [offset:rows.size] do
    let row := rows[index]!
    if overhead + Grpc.fieldBytes 2 (selected.size + row.size) > limits.replyBytes then break
    selected := selected ++ row
  if offset < rows.size && selected.isEmpty then
    throw (.resourceExhausted "one placement selection exceeds the reply envelope")
  return ⟨range, selected⟩

private def release (state : State) (wire : UploadId) : Transfer UploadAck :=
  edit state fun _ entries => do
    let upload ← entry entries wire.upload_id
    if let .planning := upload.phase then throw (failedPrecondition "placement upload is still planning")
    return (ack wire.upload_id upload.header 0 0, entries.erase wire.upload_id)

private def text : WireType × Bool := (.lengthDelimited, true)
private def nested : WireType × Bool := (.lengthDelimited, false)

private def registerMethod (server : _root_.Grpc.Server) (limits : Limits) (name : String)
    (fields : Array (WireType × Bool)) (decode : ByteArray → Except String Request)
    (handle : Request → Nat → Transfer Reply) (encode : Reply → ByteArray) : _root_.Grpc.Server :=
  _root_.Grpc.Server.register server service name fun payload => do
    if payload.size > limits.requestBytes then
      return (ByteArray.empty, .resourceExhausted "scheduler upload message is too large")
    match Grpc.checkFields payload fields *> decode payload with
    | .error cause => return (ByteArray.empty, .invalidArgument cause)
    | .ok request =>
      match ← (handle request payload.size).run with
      | .error cause => return (ByteArray.empty, cause)
      | .ok reply =>
        let response := encode reply
        if response.size > limits.replyBytes then
          return (ByteArray.empty, .resourceExhausted "scheduler upload reply is too large")
        return (response, .ok)

/-- Add an in-memory positional upload service to an existing native listener.
Use the scheduler listener's encoded request guard for every exchange. -/
def register (server : _root_.Grpc.Server) (policy : Policy) (limits : Limits)
    (planner : Snapshot → IO (Except Status Snapshot.Plan)) : IO _root_.Grpc.Server := do
  unless policy.active > 0 && policy.retainedBytes > 0 && policy.idleMs > 0 do
    throw (IO.userError "configure positive planner upload activity, retention, and idle limits")
  let state : State := ⟨policy, ← Std.Mutex.new {}, planner⟩
  let server := registerMethod server limits "Begin" #[nested, text] UploadHeader.decode
    (begin state) UploadAck.encode
  let server := registerMethod server limits "Append" #[text, text, nested] UploadInputPage.decode
    (append state) UploadAck.encode
  let server := registerMethod server limits "Finish" #[text, text] UploadPosition.decode
    (fun request _ => finish state request) UploadAck.encode
  let server := registerMethod server limits "Read" #[text, text] UploadPosition.decode
    (fun request _ => read state limits request) UploadOutputPage.encode
  return registerMethod server limits "Release" #[text] UploadId.decode
    (fun request _ => release state request) UploadAck.encode

/-- Keep upload exchanges within one complete gRPC request frame. The byte
guard runs before half-close so an oversized body is declined early. -/
def handler (server : _root_.Grpc.Server) (limits : Limits) : H2.StreamHandler :=
  let next : H2.StreamHandler := server.handlerFor
  Hydra.Transport.Grpc.limitUnaryRequest limits.requestWireBytes fun stream headers body ended sent => do
    let upload := headers.any fun header =>
      header.name == _root_.Grpc.Metadata.ascii ":path" &&
        (String.fromUTF8? header.value).any (·.startsWith s!"/{service}/")
    if ended && upload then
      let frame := Bytes.Slice.ofByteArray body
      unless (Bytes.BE.readU32 frame 1).any (fun count =>
        count.toNat + 5 == body.size && frame.get! 0 ≤ 1) do
        let status := _root_.Grpc.Status.invalidArgument "placement upload requires one complete unary message"
        return { headers := _root_.Grpc.Metadata.trailersOnly status }
    next stream headers body ended sent

private abbrev Client := ExceptT Grpc.PlanError IO
private abbrev Call := String → ByteArray → IO (Except Grpc.PlanError ByteArray)

private def reply (call : Call) (method : String) (bytes : ByteArray)
    (fields : Array (WireType × Bool)) (decode : ByteArray → Except String α) : Client α :=
  ExceptT.mk do
    return (← call method bytes) >>= fun payload =>
      (Grpc.checkFields payload fields *> decode payload).mapError .invalidReply

private def ackReply (call : Call) (method : String) (bytes : ByteArray) : Client UploadAck :=
  reply call method bytes #[text, text, text, text] UploadAck.decode

private def requireAck (wire : UploadAck) (token snapshot : String) (offset total : Nat) : Client Unit :=
  unless wire.upload_id == token && wire.snapshot_id == snapshot &&
      wire.position == toString offset && wire.total == toString total do
    throw (.invalidReply "placement upload acknowledgment changed its token, snapshot, or range")

private def tokenShape (id : String) : Bool :=
  id.utf8ByteSize == 64 && id.toList.all fun char =>
    ('0' ≤ char && char ≤ '9') || ('a' ≤ char && char ≤ 'f')

private def appendPage (call : Call) (token : String) (snapshot : Snapshot)
    (offset next : Nat) (requests : ByteArray) : Client Unit := do
  let slice : UploadInputPage := ⟨token, toString offset, requests⟩
  let accepted ← ackReply call "Append" slice.encode
  requireAck accepted token snapshot.id next snapshot.requests.size

private def sendPages (call : Call) (limits : Limits) (token : String) (snapshot : Snapshot) : Client Unit := do
  let envelope (offset : Nat) :=
    (UploadInputPage.encode ⟨token, toString offset, ByteArray.empty⟩).size
  let mut start := 0
  let mut next := 0
  let mut overhead := envelope 0
  let mut packed := ByteArray.empty
  for request in snapshot.requests do
    let encoded := Grpc.encodeRequestEntry snapshot.resources request
    if !packed.isEmpty && overhead + Grpc.fieldBytes 3 (packed.size + encoded.size) > limits.requestBytes then
      appendPage call token snapshot start next packed
      start := next
      overhead := envelope next
      packed := ByteArray.empty
    if overhead + Grpc.fieldBytes 3 (packed.size + encoded.size) > limits.requestBytes then
      throw (.invalidRequest "one complete placement request exceeds the upload page envelope")
    packed := packed ++ encoded
    next := next + 1
  if !packed.isEmpty then appendPage call token snapshot start next packed

private def readPlan (call : Call) (token : String) (snapshot : Snapshot) (extent : Nat) :
    Client Snapshot.Plan := do
  let mut selected := #[]
  for _ in [:extent] do
    let offset := selected.size
    if offset == extent then break
    let request : UploadPosition := ⟨token, toString offset⟩
    let page ← reply call "Read" request.encode #[nested, nested] UploadOutputPage.decode
    let range ← ExceptT.mk (pure ((Grpc.checkFields page.range #[text, text, text, text] *>
      UploadAck.decode page.range).mapError Grpc.PlanError.invalidReply))
    requireAck range token snapshot.id offset extent
    let rows ← ExceptT.mk (pure ((Grpc.decodeSelectionBatch snapshot page.selected).mapError
      Grpc.PlanError.invalidReply))
    unless !rows.isEmpty && offset + rows.size ≤ extent do
      throw (.invalidReply "placement result has an empty page or exceeds its declared range")
    selected := selected ++ rows
  unless selected.size == extent do throw (.invalidReply "placement result stopped before its exact extent")
  let plan : Snapshot.Plan := ⟨snapshot.id, selected⟩
  ExceptT.mk (pure ((Snapshot.validate snapshot plan).mapError Grpc.PlanError.invalidReply))
  return plan

private def exchange (call : Call) (limits : Limits) (token : String) (snapshot : Snapshot) :
    Client Snapshot.Plan := do
  sendPages call limits token snapshot
  let request : UploadPosition := ⟨token, toString snapshot.requests.size⟩
  let closed ← ackReply call "Finish" request.encode
  let some extent := closed.total.toNat? | throw (.invalidReply "invalid placement result extent")
  unless extent ≤ snapshot.requests.size do throw (.invalidReply "placement result exceeds the request count")
  requireAck closed token snapshot.id 0 extent
  readPlan call token snapshot extent

/-- Submit a logical snapshot in bounded contiguous request pages. Each call
owns a connection and uses the same deadline. Yield a plan only after
validating the complete returned placement against the retained snapshot. -/
def planBefore (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat)
    (snapshot : Snapshot) (limits : Limits := .default) : IO (Except Grpc.PlanError Snapshot.Plan) := do
  if let .error cause := Snapshot.validate snapshot ⟨snapshot.id, #[]⟩ then
    return .error (.invalidRequest cause)
  let call := Grpc.unaryPayloadBefore host address deadline limits service
  let openRequest : UploadHeader :=
    ⟨Grpc.encodeRequest { snapshot with requests := #[] }, toString snapshot.requests.size⟩
  let opened ← match ← (ackReply call "Begin" openRequest.encode).run with
    | .ok opened => pure opened
    | .error cause => return .error cause
  let token := opened.upload_id
  unless tokenShape token do return .error (.invalidReply "invalid placement upload token")
  let result ← (do
    requireAck opened token snapshot.id 0 snapshot.requests.size
    exchange call limits token snapshot : Client Snapshot.Plan).run
  let cleanupDeadline := min deadline ((← IO.monoMsNow) + 250)
  discard <| Grpc.unaryPayloadBefore host address cleanupDeadline limits service "Release"
    (UploadId.encode ⟨token⟩)
  return result

end Hydra.Scheduler.Grpc.Upload
