import Hydra.Scheduler.Grpc.Upload.Read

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

def tokenShape (id : String) : Bool :=
  id.utf8ByteSize == 64 && id.toList.all fun char =>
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

def exchange (call : Read.Call) (limits : Limits) (opened : UploadAck) (snapshot : Snapshot) :
    IO (Except PlanError Snapshot.Plan) := do
  let token := opened.upload_id
  match check opened token snapshot 0 snapshot.requests.size with
  | .error e => return .error e
  | .ok () =>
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

/-- Ordinary Release errors are discarded. A thrown IO exception still
propagates as in the underlying unary adapter. -/
def run (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot) (limits : Limits) :
    IO (Except PlanError Snapshot.Plan) := do
  match Snapshot.validate snapshot ⟨snapshot.id, #[]⟩ with
  | .error cause => return .error (.invalidRequest cause)
  | .ok () =>
    match ← ack (endpoint deadline) "Begin" (header snapshot).encode with
    | .error e => return .error e
    | .ok opened =>
      if tokenShape opened.upload_id then
        let result ← exchange (endpoint deadline) limits opened snapshot
        let now ← IO.monoMsNow
        let _ ← endpoint (min deadline (now + 250)) "Release" (UploadId.encode ⟨opened.upload_id⟩)
        return result
      else return .error (.invalidReply "invalid placement upload token")

end Client

/-- Submit a logical snapshot in bounded contiguous request pages. Each call
owns a connection. Release can shorten the common deadline to 250 ms
from cleanup start. Yield a plan only after
validating the complete returned placement against the retained snapshot. -/
def planBefore (host : String) (address : Std.Net.SocketAddressV4) (deadline : Nat)
    (snapshot : Snapshot) (limits : Limits := .default) : IO (Except PlanError Snapshot.Plan) :=
  Client.run (fun untilMs => Grpc.unaryPayloadBefore host address untilMs limits service)
    deadline snapshot limits

end Hydra.Scheduler.Grpc.Upload
