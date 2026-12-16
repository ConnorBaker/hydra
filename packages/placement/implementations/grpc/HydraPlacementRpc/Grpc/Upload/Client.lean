import HydraPlacementRpc.Grpc.Upload.Read

/-! SnapshotUpload caller. Each append packs complete requests up to the
message bound. Only the current page is buffered. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Scheduler.Envelope (Limits)
open hydra_scheduler_v1 (UploadHeader UploadInputPage UploadPosition UploadAck UploadId)

def service := "hydra.scheduler.v1.SnapshotUpload"

namespace Client

def decodeAck (payload : ByteArray) : Except PlanError UploadAck :=
  let text := (Proto.Wire.WireType.lengthDelimited, true)
  (Grpc.checkFields payload #[text, text, text, text] *> UploadAck.decode payload).mapError
    .invalidReply

def ack (call : Read.Call) (method : String) (bytes : ByteArray) : IO (Except PlanError UploadAck) := do
  return (← call method bytes) >>= decodeAck

def check (wire : UploadAck) (token : String) (snapshot : Snapshot) (offset total : Nat) :
    Except PlanError Unit :=
  (Response.checkAck wire token snapshot.id offset total).mapError .invalidReply

/-- A 32-byte handle represented as lowercase hexadecimal. -/
def tokenBytes : Nat := 64

def tokenShape (id : String) : Bool :=
  id.utf8ByteSize == tokenBytes && id.toList.all fun char =>
    ('0' ≤ char && char ≤ '9') || ('a' ≤ char && char ≤ 'f')

def appendPage (call : Read.Call) (token : String) (snapshot : Snapshot)
    (offset next : Nat) (requests : ByteArray) : IO (Except PlanError Unit) := do
  let slice : UploadInputPage := ⟨token, toString offset, requests⟩
  return (← ack call "Append" slice.encode) >>= fun accepted =>
    check accepted token snapshot next snapshot.requests.size

def overhead (token : String) (offset : Nat) :=
  (UploadInputPage.encode ⟨token, toString offset, ByteArray.empty⟩).size

def tooLarge : IO (Except PlanError Unit) :=
  pure (.error (.invalidRequest "one complete placement request exceeds the upload page envelope"))

/-- Advance the request index once per iteration. On overflow flush the
previous page before testing the same encoded request at its new offset. -/
def send (call : Read.Call) (limits : Limits) (token : String) (snapshot : Snapshot)
    (start next envelope : Nat) (packed : ByteArray) : Nat → IO (Except PlanError Unit)
  | 0 =>
    if start < next then appendPage call token snapshot start next packed
    else pure (.ok ())
  | fuel + 1 =>
    if h : next < snapshot.requests.size then
      let encoded := Grpc.encodeRequestEntry snapshot.resources snapshot.requests[next]
      if envelope + Grpc.fieldBytes 3 (packed.size + encoded.size) ≤ limits.requestBytes then
        send call limits token snapshot start (next + 1) envelope (packed ++ encoded) fuel
      else if start < next then do
        match ← appendPage call token snapshot start next packed with
        | .error e => return .error e
        | .ok () =>
          let fresh := overhead token next
          if fresh + Grpc.fieldBytes 3 encoded.size ≤ limits.requestBytes then
            send call limits token snapshot next (next + 1) fresh encoded fuel
          else tooLarge
      else tooLarge
    else tooLarge

def sendPages (call : Read.Call) (limits : Limits) (token : String) (snapshot : Snapshot) :=
  send call limits token snapshot 0 0 (overhead token 0) ByteArray.empty snapshot.requests.size

def finishExtent (closed : UploadAck) (token : String) (snapshot : Snapshot) :
    Except PlanError Nat := do
  let some extent := closed.total.toNat? | throw (.invalidReply "invalid placement result extent")
  unless extent ≤ snapshot.requests.size do throw (.invalidReply "placement result exceeds the request count")
  check closed token snapshot 0 extent
  return extent

/-- A decoded Begin acknowledgment matching this snapshot's identifier,
zero starting position and request count. The reply cannot establish
routing or distinguish reuse of the same identifier and count. -/
structure Opened (snapshot : Snapshot) where
  private mk ::
  /-- Decoded response to Begin. -/
  wire : UploadAck
  /-- The upload identifier has the required representation. -/
  shape : tokenShape wire.upload_id = true
  /-- The acknowledgment names this snapshot at offset zero with its full request count. -/
  matched : check wire wire.upload_id snapshot 0 snapshot.requests.size = .ok ()

def acceptBegin (snapshot : Snapshot) (wire : UploadAck) : Except PlanError (Opened snapshot) :=
  if good : tokenShape wire.upload_id then
    match confirmed : check wire wire.upload_id snapshot 0 snapshot.requests.size with
    | .error cause => .error cause
    | .ok () => .ok ⟨wire, good, confirmed⟩
  else .error (.invalidReply "invalid placement upload token")

def exchange (call : Read.Call) (limits : Limits) {snapshot : Snapshot} (opened : Opened snapshot) :
    IO (Except PlanError Snapshot.Plan) := do
  let token := opened.wire.upload_id
  match ← sendPages call limits token snapshot with
  | .error e => return .error e
  | .ok () =>
    let request : UploadPosition := ⟨token, toString snapshot.requests.size⟩
    match ← ack call "Finish" request.encode with
    | .error e => return .error e
    | .ok closed =>
      match finishExtent closed token snapshot with
      | .error e => return .error e
      | .ok extent => Read.readPlan call token snapshot extent

def header (snapshot : Snapshot) : UploadHeader :=
  ⟨Grpc.encodeRequest { snapshot with requests := #[] }, toString snapshot.requests.size⟩

abbrev Endpoint := Nat → Read.Call

private def release (call : Read.Call) {snapshot : Snapshot} (opened : Opened snapshot) :=
  call "Release" (UploadId.encode ⟨opened.wire.upload_id⟩)

/-- Ordinary Release errors are discarded. A thrown IO exception still
propagates as in the underlying unary adapter. -/
def run (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot) (limits : Limits) :
    IO (Except PlanError Snapshot.Plan) := do
  match Snapshot.validate snapshot ⟨snapshot.id, #[]⟩ with
  | .error cause => return .error (.invalidRequest cause)
  | .ok () =>
    match ← ack (endpoint deadline) "Begin" (header snapshot).encode with
    | .error e => return .error e
    | .ok wire =>
      match acceptBegin snapshot wire with
      | .error e => return .error e
      | .ok opened =>
        let result ← exchange (endpoint deadline) limits opened
        let now ← IO.monoMsNow
        let _ ← release (endpoint (min deadline (now + 250))) opened
        return result

/-- Exact payload size of the mandatory Finish for any accepted handle.
Its first field alone is the Release request. -/
def finishBytes (count : Nat) : Nat :=
  Grpc.fieldBytes 1 tokenBytes + Grpc.fieldBytes 2 (toString count).utf8ByteSize

/-- Retry only a transport failure at Finish. A cut may precede delivery
or follow publication. Both attempts use the same serialized request and
absolute deadline. No other call gains a retry. -/
def retryFinish (peer : Endpoint) : Endpoint := fun deadline method bytes =>
  if method = "Finish" then do
    match ← peer deadline method bytes with
    | .error (.transport _) => peer deadline method bytes
    | result => return result
  else peer deadline method bytes

/-- Preserve validation error precedence before opening an oversized upload. -/
def finishRefusal (snapshot : Snapshot) : String :=
  match snapshot.validate ⟨snapshot.id, #[]⟩ with
  | .error message => message
  | .ok () => "placement upload Finish exceeds the request limit"

/-- Extend just the Read request. The underlying unary call still enforces
both message bounds even when the peer ignores the hint. -/
def withReadBudget (limits : Limits) (call : Read.Call) : Read.Call := fun method bytes =>
  if method = "Read" then call method (Proto.Wire.encodeString bytes 3 (toString limits.replyBytes))
  else call method bytes

end Client

/-- Submit a logical snapshot in bounded contiguous request pages. Reject a
Finish that cannot fit before opening an upload. Each call owns a
connection. Release can shorten the common deadline to 250 ms from
cleanup start. Yield a plan only after
validating the complete returned placement against the retained snapshot. -/
def planBefore (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat)
    (snapshot : Snapshot) (limits : Limits := .default) : IO (Except PlanError Snapshot.Plan) :=
  if Client.finishBytes snapshot.requests.size > limits.requestBytes then
    pure (.error (.invalidRequest (Client.finishRefusal snapshot)))
  else
    Client.run (fun untilMs => Grpc.unaryPayloadBefore host address untilMs limits service)
      deadline snapshot limits

/-- Ask the server to pack Read pages within the local response ceiling.
The hint itself counts against the request ceiling. No call is retried. -/
def planWithReadBudgetBefore (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat)
    (snapshot : Snapshot) (limits : Limits := .default) : IO (Except PlanError Snapshot.Plan) :=
  if Client.finishBytes snapshot.requests.size > limits.requestBytes then
    pure (.error (.invalidRequest (Client.finishRefusal snapshot)))
  else
    Client.run (fun untilMs => Client.withReadBudget limits
      (Grpc.unaryPayloadBefore host address untilMs limits service)) deadline snapshot limits

/-- Opt in to a single Finish retry on transport failure. The caller must
route all connections to one registration with the original upload still
live. Reusing the configured address alone cannot establish that premise.
A refusal, malformed reply or failed Read still ends the exchange. -/
def planWithFinishRetryBefore (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat)
    (snapshot : Snapshot) (limits : Limits := .default) : IO (Except PlanError Snapshot.Plan) :=
  if Client.finishBytes snapshot.requests.size > limits.requestBytes then
    pure (.error (.invalidRequest (Client.finishRefusal snapshot)))
  else
    let peer := fun untilMs => Grpc.unaryPayloadBefore host address untilMs limits service
    Client.run (Client.retryFinish peer) deadline snapshot limits

end Hydra.Scheduler.Grpc.Upload
