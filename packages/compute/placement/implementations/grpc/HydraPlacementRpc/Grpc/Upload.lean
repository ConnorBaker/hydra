module

public import HydraPlacementRpc.Grpc.Upload.Client
public import HydraPlacement.Upload
public import HydraPlacementRpc.Grpc
public import HydraPlacementRpc.Grpc.UploadGenerated
public import HydraFoundation.Hex
public import HydraFoundation.PureStep
public import Std.Sync.Mutex

/-! Positional placement upload over bounded native unary exchanges:
pure server table operations (`Server`, `Policy`, `Edit`), generation
registration (`Registration`), and the native gRPC handler/server entry points.
The planner sees one sealed snapshot. The caller accepts only a complete plan. -/

section
@[expose] public section

namespace Hydra.Scheduler.Grpc.Upload.Server

open Hydra.Protocol.Placement.Upload (Header Page assemble)
open hydra_scheduler_v1 (UploadPosition UploadAck UploadOutputPage)
open Lifetime (Entry Entries)
open _root_.Grpc (Status)

/-- Planner invoked by this listener. -/
abbrev Planner := Snapshot → IO (Except Status Snapshot.Plan)

def entry (entries : Entries) (id : String) : Except Status Entry := do
  let some upload := entries[id]?
    | throw ⟨.notFound, "unknown or expired placement upload", none⟩
  return upload

abbrev failedPrecondition := Lifetime.failedPrecondition

def position (value : String) : Except Status Nat := do
  let some number := value.toNat? | throw (.invalidArgument "invalid upload position or extent")
  unless toString number == value do throw (.invalidArgument "upload positions require canonical decimal")
  return number

def ack (id : String) (header : Header) (atPosition total : Nat) : UploadAck :=
  ⟨id, header.id, toString atPosition, toString total⟩

/-- Assemble and validate the complete input before invoking the planner.
Retain only a validated result within the encoded selection budget. -/
def solve (planner : Planner) (budget : Nat) (header : Header) (pages : Array Page) :
    IO (Except Status (Array ByteArray)) := do
  let some snapshot := assemble header pages.toList
    | return .error (failedPrecondition "placement upload closed before its exact extent")
  if let .error cause := Snapshot.validate snapshot ⟨snapshot.id, #[]⟩ then
    return .error (.invalidArgument cause)
  let result ← (planner snapshot).toBaseIO
  return do
    let status ← result.mapError fun cause => .internal cause.toString
    let plan ← status
    (Snapshot.validate snapshot plan).mapError fun cause => .internal cause
    let rows := Delivery.encodeRows plan
    if rows.foldl (fun size row => size + row.size) 0 > budget then
      throw (.resourceExhausted "placement upload result retention limit")
    return rows

/-- One Read observation copied while holding the table lock. -/
abbrev View := Header × Array ByteArray × Nat

/-- The linearization point of a Read after the common idle sweep. -/
def lookup (wire : UploadPosition) (now : Nat) (entries : Entries) :
    Except Status (View × Entries) := do
  let upload ← entry entries wire.upload_id
  let offset ← position wire.position
  let .finished result := upload.phase | throw (failedPrecondition "placement upload has no sealed plan")
  let rows ← result
  unless offset ≤ rows.size do throw (.outOfRange "placement selection offset is outside the plan")
  return ((upload.header, rows, offset), entries.insert wire.upload_id { upload with touched := now })

/-- After lookup the response no longer depends on the live table. -/
def render (token : String) (limit : Nat) (view : View) :
    Except Status (UploadAck × UploadOutputPage) := do
  let (header, rows, offset) := view
  let range := ack token header offset rows.size
  let encoded := range.encode
  let overhead := (UploadOutputPage.encode ⟨encoded, ByteArray.empty⟩).size
  let selected := Delivery.pack rows offset overhead limit
  if offset < rows.size && selected.isEmpty then
    throw (.resourceExhausted "one placement selection exceeds the reply envelope")
  return (range, ⟨encoded, selected⟩)

end Hydra.Scheduler.Grpc.Upload.Server

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol.Placement.Upload (Header Page)
open hydra_scheduler_v1 (UploadInputPage UploadPosition UploadAck)
open Lifetime (Close Entries Outcome)
open Server (entry failedPrecondition position ack)
open _root_.Grpc (Status)

/-- An in-memory upload endpoint's retained-state policy. Byte accounting
charges serialized input messages and retained encoded selections. -/
structure Policy where
  /-- Maximum active uploads, including a solver still running after a cut. -/
  active : Nat := 8
  /-- Maximum charged byte total per upload. -/
  retainedBytes : Nat
  /-- Idle states can expire once this many monotonic milliseconds pass. -/
  idleMs : Nat := 60000

/-- Operations serialized by the upload mutex. A planner runs between
the close and publish operations, without holding the mutex. -/
inductive Edit : Type → Type where
  /-- Allocate a receiving entry after the header and token are prepared. -/
  | begin (token : String) (header : Header) (bytes : Nat) : Edit UploadAck
  /-- Check and append a request page or refresh an exact replay. -/
  | append (wire : UploadInputPage) (bytes : Nat) : Edit UploadAck
  /-- Take a computation permit or return the stored outcome. -/
  | close (wire : UploadPosition) : Edit (Header × Close)
  /-- Commit a solver outcome after the computation outside the mutex. -/
  | publish (token : String) (result : Outcome) : Edit Outcome
  /-- Copy a retained result and refresh its idle time. -/
  | read (wire : UploadPosition) : Edit Server.View
  /-- Erase an entry unless its computation is still in progress. -/
  | release (token : String) : Edit UploadAck

/-- Execute one operation on the table remaining after expiry. -/
def Edit.run (policy : Policy) (op : Edit α) (now : Nat) (entries : Entries) :
    Except Status (α × Entries) :=
  match op with
  | .begin token header bytes => do
    if entries.size ≥ policy.active || bytes > policy.retainedBytes then
      throw (.resourceExhausted "placement upload retention limit")
    if entries.contains token then throw (.internal "placement upload identity collision")
    return (ack token header 0 header.requestCount, entries.insert token ⟨header, now, .receiving bytes 0 #[]⟩)
  | .append wire bytes => do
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
    if charged + bytes > policy.retainedBytes then
      throw (.resourceExhausted "placement upload retention limit")
    let phase := .receiving (charged + bytes) endAt (pages.push page)
    return (response, entries.insert wire.upload_id { upload with phase, touched := now })
  | .close wire => do
    let upload ← entry entries wire.upload_id
    let (action, updated) ← Lifetime.finish now (← position wire.position) upload
    return ((upload.header, action), entries.insert wire.upload_id updated)
  | .publish token result => do
    let upload ← entry entries token
    let finished ← Lifetime.complete now upload result
    return (result, entries.insert token finished)
  | .read wire => Server.lookup wire now entries
  | .release token => do
    let upload ← entry entries token
    Lifetime.release upload
    return (ack token upload.header 0 0, entries.erase token)

/-- Both success and failure retain the idle sweep. -/
def Edit.commit (op : Edit α) (policy : Policy) (now : Nat) (table : Entries) :
    Except Status α × Entries :=
  let swept := Lifetime.sweep table now policy.idleMs
  match op.run policy now swept with
  | .error cause => (.error cause, swept)
  | .ok (value, next) => (.ok value, next)

/-- Finish returns a count only for a successful outcome. Both the
newly published outcome and a replay go through this same function. -/
def Server.finishReply (wire : UploadPosition) (header : Header) (outcome : Outcome) :
    Except Status UploadAck := do
  let rows ← outcome
  return ack wire.upload_id header 0 rows.size

/-- State private to a registration. Reservation order is independent
of acquisition of the table lock. Nothing is held during entropy IO. -/
structure Registration extends Std.Mutex Entries where
  /-- The next generation, or permanent exhaustion. -/
  generations : Std.Mutex (Option UInt64)

/-- A new registration starts a new history, even at the same address. -/
def Registration.new : BaseIO Registration := do
  return ⟨← Std.Mutex.new {}, ← Std.Mutex.new (some 0)⟩

/-- Advance once without wrapping the last generation back to zero. -/
def successor (n : UInt64) : Option UInt64 :=
  if n.toNat + 1 < UInt64.size then some (n + 1) else none

/-- Pure step reserving the next generation counter without wraparound. -/
def reserveStep (cursor : Option UInt64) (_ : Unit) :
    Except Empty (Option UInt64 × Option UInt64) :=
  .ok (cursor, cursor.bind successor)

/-- Take a generation once. Refusals and abandoned calls can leave gaps. -/
def Registration.reserve (table : Registration) : BaseIO (Option UInt64) :=
  (Hydra.mutexRunPureStepEIO (ε := Empty) id reserveStep table.generations ()).toBaseIO.map
    fun
    | .ok value => value
    | .error impossible => impossible.elim

namespace Server

/-- Fixed-width little-endian prefix. -/
def prefixBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => n.toUInt8 :: prefixBytes k (n / 256)

/-- Eight generation bytes followed by the independent random suffix. -/
def handleBytes (generation : UInt64) (suffix : ByteArray) : ByteArray :=
  ⟨(prefixBytes 8 generation.toNat ++ suffix.data.toList).toArray⟩

/-- Reserve before issuing bytes. Never reuse a generation after release,
expiry, a refused allocation or loss of a reply. -/
def issue (table : Registration) : IO (Except Status ByteArray) := ExceptT.run do
  let some generation ← table.reserve
    | throw (.resourceExhausted "placement upload generations exhausted")
  let suffix ← IO.getRandomBytes 24
  unless suffix.size == 24 do throw (.internal "short placement upload identity")
  return handleBytes generation suffix

/-- The client continues to see an opaque lowercase hexadecimal handle. -/
def draw (table : Registration) : IO (Except Status String) := do
  return (← issue table).map Hydra.Hex.encode

end Server

end Hydra.Scheduler.Grpc.Upload

end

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

private def edit (state : State) (operation : Edit α) : Transfer α := ExceptT.mk do
  state.entries.toMutex.atomically do
    let now ← IO.monoMsNow
    let entries ← get
    let (reply, entries') := operation.commit state.policy now entries
    set entries'
    return reply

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
  Hydra.Transport.Grpc.serveSingleFrame
    limits.requestWireBytes
    "placement upload requires one complete unary message"
    server.handlerFor
    (allowCompressed := true)
    (whenPath := some (·.startsWith s!"/{service}/"))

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
