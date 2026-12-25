module

public import HydraPlacementRpc.Grpc.Upload.Client
public import HydraPlacement.Upload
public import HydraPlacementRpc.Grpc
public import HydraPlacementRpc.Grpc.UploadGenerated
public import HydraPlacementRpc.Grpc.Upload.Transaction
public import Std.Sync.Mutex

/-! Positional placement upload over bounded native unary exchanges. The
planner sees one sealed snapshot. The caller accepts only a complete plan. -/

public section

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol.Placement.Upload (Header)
open Hydra.Scheduler (Snapshot)
open Hydra.Scheduler.Envelope (Limits)
open hydra_scheduler_v1 (UploadHeader UploadInputPage UploadPosition UploadAck UploadOutputPage UploadId)
open Proto.Wire (WireType)

private abbrev Status := _root_.Grpc.Status
private abbrev Transfer := ExceptT Status IO

open Lifetime (Close Entries)
open Server (position)

private structure State where
  policy : Policy
  entries : Registration
  planner : Server.Planner

private def edit (state : State) (operation : Edit α) :
    Transfer α := ExceptT.mk do
  state.entries.toMutex.atomically do
    let now ← IO.monoMsNow
    let (response, next) := operation.commit state.policy now (← get)
    set next
    return response

/-- Decode and validate the resource header and exact request count before allocation. -/
def Server.openHeader (wire : UploadHeader) : Except _root_.Grpc.Status Header := do
  let count ← position wire.request_count
  let header ← (Grpc.decodeRequest wire.snapshot).mapError fun cause => .invalidArgument cause
  unless header.requests.isEmpty do throw (.invalidArgument "upload header cannot carry requests")
  if let .error cause := Snapshot.validate header ⟨header.id, #[]⟩ then
    throw (.invalidArgument cause)
  return ⟨header.id, header.resources, count⟩

private def begin (state : State) (limits : Limits) (wire : UploadHeader) (bytes : Nat) :
    Transfer UploadAck := do
  let header ← ExceptT.mk (pure (Server.openHeader wire))
  let token ← ExceptT.mk (Server.draw state.entries)
  -- Completing the input requires this final Append acknowledgment,
  -- or Begin at (0, 0) for empty input. Its two counts
  -- bound those in Begin, earlier Appends, Finish and Release.
  if (Server.ack token header header.requestCount header.requestCount).encode.size > limits.replyBytes then
    throw (.resourceExhausted "scheduler upload reply is too large")
  -- Finish must send the exact count. Release needs only its first field.
  else if (⟨token, toString header.requestCount⟩ : UploadPosition).encode.size > limits.requestBytes then
    throw (.resourceExhausted "scheduler upload Finish is too large")
  else
    edit state (.begin token header bytes)

private def append (state : State) (wire : UploadInputPage) (bytes : Nat) : Transfer UploadAck :=
  edit state (.append wire bytes)

private def close (state : State) (wire : UploadPosition) :
    Transfer (Header × Close) :=
  edit state (.close wire)

private def finish (state : State) (wire : UploadPosition) : Transfer UploadAck := do
  let (header, action) ← close state wire
  let result : Except Status (Array ByteArray) ← match action with
    | .retained result => pure result
    | .compute pages => do
      let result ← liftM (m := IO)
        (Server.solve state.planner state.policy.retainedBytes header pages)
      let _ ← edit state (.publish wire.upload_id result)
      pure result
  ExceptT.mk (pure (Server.finishReply wire header result))

/-- Decode the original position and distinguish an omitted Read hint from
a present empty string. The registered method checks singular fields first. -/
def Server.decodeRead (input : ByteArray) : Except String (UploadPosition × Option Nat) := do
  let wire ← UploadPosition.decode input
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray input)
  let some value := Proto.Wire.fieldString? fields 3 | return (wire, none)
  if value.utf8ByteSize > (toString Envelope.nativeMaxBytes).utf8ByteSize then
    throw "placement Read reply limit exceeds the native ceiling"
  let some hint := value.toNat? | throw "invalid placement Read reply limit"
  unless 0 < hint && hint ≤ Envelope.nativeMaxBytes && toString hint == value do
    throw "placement Read requires a positive canonical decimal reply limit"
  return (wire, some hint)

/-- Only a smaller hint can reduce the listener's reply budget. -/
def Server.readLimit (limit : Nat) (hint : Option Nat) : Nat :=
  min limit (hint.getD limit)

/-- Check the complete encoded page, including a range-only end reply. -/
def Server.renderRead (token : String) (limit : Nat) (view : View) :
    Except _root_.Grpc.Status (UploadAck × UploadOutputPage) := do
  let result ← render token limit view
  if result.2.encode.size > limit then
    throw (.resourceExhausted "scheduler upload reply is too large")
  return result

private def read (state : State) (limits : Limits) (request : UploadPosition × Option Nat) :
    Transfer UploadOutputPage := do
  let view ← edit state (.read request.1)
  let limit := Server.readLimit limits.replyBytes request.2
  let (_, reply) ← ExceptT.mk (pure (Server.renderRead request.1.upload_id limit view))
  return reply

private def release (state : State) (wire : UploadId) : Transfer UploadAck :=
  edit state (.release wire.upload_id)

def text : WireType × Bool := (.lengthDelimited, true)
def nested : WireType × Bool := (.lengthDelimited, false)

private def handleMethod (limits : Limits)
    (fields : Array (WireType × Bool)) (decode : ByteArray → Except String Request)
    (handle : Request → Nat → Transfer Reply) (encode : Reply → ByteArray) : _root_.Grpc.UnaryHandler :=
  fun payload => do
    if payload.size > limits.requestBytes then
      return (ByteArray.empty, .resourceExhausted "scheduler upload message is too large")
    match Grpc.checkFields payload fields *> decode payload with
    | .error cause => return (ByteArray.empty, .invalidArgument cause)
    | .ok request =>
      match ← (handle request payload.size).run with
      | .error cause =>
        if cause.code == .ok then
          return (ByteArray.empty, .internal "upload returned OK as an error")
        return (ByteArray.empty, cause)
      | .ok reply =>
        let response := encode reply
        if response.size > limits.replyBytes then
          return (ByteArray.empty, .resourceExhausted "scheduler upload reply is too large")
        return (response, .ok)

private def registerMethod (server : _root_.Grpc.Server) (limits : Limits) (name : String)
    (fields : Array (WireType × Bool)) (decode : ByteArray → Except String Request)
    (handle : Request → Nat → Transfer Reply) (encode : Reply → ByteArray) : _root_.Grpc.Server :=
  Hydra.Transport.Grpc.registerUnary server service name (handleMethod limits fields decode handle encode)

/-- Add an in-memory positional upload service to an existing native listener.
Use `handler` for the parser and encoded request guard. -/
def register (server : _root_.Grpc.Server) (policy : Policy) (limits : Limits)
    (planner : Snapshot → IO (Except _root_.Grpc.Status Snapshot.Plan)) : IO _root_.Grpc.Server := do
  unless policy.active > 0 && policy.retainedBytes > 0 && policy.idleMs > 0 do
    throw (IO.userError "configure positive planner upload activity, retention, and idle limits")
  let state : State := ⟨policy, ← Registration.new, planner⟩
  let server := registerMethod server limits "Begin" #[nested, text] UploadHeader.decode
    (begin state limits) UploadAck.encode
  let server := registerMethod server limits "Append" #[text, text, nested] UploadInputPage.decode
    (append state) UploadAck.encode
  let server := registerMethod server limits "Finish" #[text, text] UploadPosition.decode
    (fun request _ => finish state request) UploadAck.encode
  let server := registerMethod server limits "Read" #[text, text, text] Server.decodeRead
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

/-- Serve a scheduler planner over H2C, optionally enabling the positional
upload service when `uploadBytes?` is `some retainedBytes`. -/
def serveCommand (host : String) (port : UInt16) (limits : Limits)
    (uploadBytes? : Option Nat) (planner : Server.Planner) : IO Unit := do
  let server := Grpc.nativeServer planner limits
  let config : H2.ServerConfig := { host, port }
  match uploadBytes? with
  | none => Grpc.serveH2c server config limits
  | some retainedBytes =>
    let server ← register server { retainedBytes } limits planner
    Grpc.listenH2c config (handler server limits)

end Hydra.Scheduler.Grpc.Upload
