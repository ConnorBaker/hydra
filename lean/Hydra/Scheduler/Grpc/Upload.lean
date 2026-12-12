import Hydra.Scheduler.Grpc.Upload.Client
import Hydra.Protocol.PlacementUpload
import Hydra.Scheduler.Grpc
import Hydra.Scheduler.Grpc.UploadGenerated
import Hydra.Scheduler.Grpc.Upload.Server
import Hydra.Completion.Sql
import Std.Sync.Mutex

/-! Positional placement upload over bounded native unary exchanges. The
planner sees one sealed snapshot. The caller accepts only a complete plan. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol.Placement.Upload (Header Page)
open Hydra.Scheduler (Snapshot)
open Hydra.Scheduler.Envelope (Limits)
open hydra_scheduler_v1 (UploadHeader UploadInputPage UploadPosition UploadAck UploadOutputPage UploadId)
open Proto.Wire (WireType)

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

open Lifetime (Close Entries)
open Server (entry failedPrecondition position ack)

private structure State where
  policy : Policy
  entries : Std.Mutex Entries
  planner : Server.Planner

private def edit (state : State) (operation : Nat → Entries → Except Status (α × Entries)) :
    Transfer α := ExceptT.mk do
  state.entries.atomically do
    let now ← IO.monoMsNow
    let entries := Lifetime.sweep (← get) now state.policy.idleMs
    set entries
    match operation now entries with
    | .error error => return .error error
    | .ok (result, next) =>
      set next
      return .ok result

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

private def close (state : State) (wire : UploadPosition) :
    Transfer (Header × Close) :=
  edit state fun now entries => do
    let upload ← entry entries wire.upload_id
    let (action, updated) ← Lifetime.finish now (← position wire.position) upload
    return ((upload.header, action), entries.insert wire.upload_id updated)

private def finish (state : State) (wire : UploadPosition) : Transfer UploadAck := do
  let (header, action) ← close state wire
  let result : Except Status (Array ByteArray) ← match action with
    | .retained result => pure result
    | .compute pages => do
      let result ← liftM (m := IO)
        (Server.solve state.planner state.policy.retainedBytes header pages)
      edit state fun now entries => do
        let upload ← entry entries wire.upload_id
        let finished ← Lifetime.complete now upload result
        return (result, entries.insert wire.upload_id finished)
  let rows ← ExceptT.mk (pure result)
  return ack wire.upload_id header 0 rows.size

private def read (state : State) (limits : Limits) (wire : UploadPosition) : Transfer UploadOutputPage := do
  let view ← edit state (Server.lookup wire)
  let (_, reply) ← ExceptT.mk (pure (Server.render wire.upload_id limits.replyBytes view))
  return reply

private def release (state : State) (wire : UploadId) : Transfer UploadAck :=
  edit state fun _ entries => do
    let upload ← entry entries wire.upload_id
    Lifetime.release upload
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
Use `handler` for the parser and encoded request guard. -/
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

end Hydra.Scheduler.Grpc.Upload
