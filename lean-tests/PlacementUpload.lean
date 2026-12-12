import Hydra.Scheduler.Grpc.Upload

open Hydra.Scheduler (Snapshot)
open Hydra.Scheduler.Grpc (PlanError)
open hydra_scheduler_v1 (UploadHeader UploadInputPage UploadPosition UploadAck UploadOutputPage UploadId)
open Std.Async Std.Net

private def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def fixtureSnapshot : Snapshot :=
  let machine := String.ofList (List.replicate (48 * 1024) 'w')
  ⟨"complete-placement", #[⟨"shared slots", 8, 0⟩],
    (Array.range 8).map fun index => ⟨toString index, .evaluation, #[⟨"offer", machine, #[1]⟩]⟩⟩

private abbrev Rpc := String → ByteArray → IO (Except PlanError ByteArray)

private def call (rpc : Rpc) (method : String) (data : ByteArray)
    (decode : ByteArray → Except String α) : IO α := do
  match ← rpc method data with
  | .ok bytes => IO.ofExcept (decode bytes)
  | .error cause => throw (IO.userError cause.message)

private def refused (rpc : Rpc) (method : String) (data : ByteArray)
    (expected : Grpc.StatusCode) : IO Unit := do
  match ← rpc method data with
  | .error (.status status) => expect (status.code == expected) s!"{method}: {status.message}"
  | .error cause => throw (IO.userError s!"{method}: {cause.message}")
  | .ok _ => throw (IO.userError s!"{method} unexpectedly exposed a response")

private def serve (listener : TCP.Socket.Server) (handler : H2.StreamHandler) : IO Unit := do
  repeat
    if ← IO.checkCanceled then return
    let socket ← listener.accept.block
    try
      (H2.serveTransportAsync (H2.tcpTransportAsync socket) handler).block
    finally
      socket.close

private def checkSingleRequest (address : SocketAddressV4) (deadline : Nat) (begin : UploadHeader) :
    IO Unit := do
  let data ← Grpc.Message.encodeIO begin.encode
  let headers := #[Grpc.Metadata.methodPost, Grpc.Metadata.schemeHttp,
    ⟨Grpc.Metadata.ascii ":authority", Grpc.Metadata.ascii "127.0.0.1"⟩,
    Grpc.Metadata.path Hydra.Scheduler.Grpc.Upload.service "Begin", Grpc.Metadata.contentTypeGrpc,
    Grpc.Metadata.teTrailers]
  let response ← Hydra.Transport.Grpc.withConnectionBefore address deadline fun connection => do
    let stream ← H2.Client.startRequestAsync connection headers (data ++ data)
    H2.Client.awaitUnaryAsync connection stream
  let status := Grpc.Client.statusFromHeaders response.headers response.trailers
  expect (status.code == .invalidArgument && status.message.contains "one complete unary message")
    "a two-message upload request reached the unary handler"

private def check (address : SocketAddressV4) (calls : IO.Ref Nat) : IO Unit := do
  let snapshot := fixtureSnapshot
  expect ((Hydra.Scheduler.Grpc.encodeRequest snapshot).size > Hydra.Scheduler.Grpc.maxRequestBytes)
    "the logical upload did not exceed the unary envelope"
  let deadline := (← IO.monoMsNow) + 20000
  let rpc := Hydra.Scheduler.Grpc.unaryPayloadBefore "127.0.0.1" address deadline .default
    Hydra.Scheduler.Grpc.Upload.service
  let begin : UploadHeader := ⟨Hydra.Scheduler.Grpc.encodeRequest { snapshot with requests := #[] }, "8"⟩
  checkSingleRequest address deadline begin
  let established ← call rpc "Begin" begin.encode UploadAck.decode
  let token := established.upload_id
  expect (established.snapshot_id == snapshot.id && established.total == "8" && established.position == "0")
    "begin changed the header or extent"
  refused rpc "Begin" begin.encode .resourceExhausted
  let chunk (start stop : Nat) : UploadInputPage :=
    ⟨token, toString start, Hydra.Scheduler.Grpc.encodeRequestBatch snapshot.resources
      (snapshot.requests.extract start stop)⟩
  let close (extent : String) : UploadPosition := ⟨token, extent⟩
  refused rpc "Append" (chunk 1 2).encode .failedPrecondition
  let first ← call rpc "Append" (chunk 0 1).encode UploadAck.decode
  let replay ← call rpc "Append" (chunk 0 1).encode UploadAck.decode
  expect (first.position == "1" && replay.position == first.position) "lost append reply did not replay"
  refused rpc "Append" (chunk 0 2).encode .failedPrecondition
  refused rpc "Finish" (close "8").encode .failedPrecondition
  refused rpc "Read" (close "0").encode .failedPrecondition
  expect ((← calls.get) == 0) "incomplete upload invoked the planner"
  let second ← call rpc "Append" (chunk 1 6).encode UploadAck.decode
  let final ← call rpc "Append" (chunk 6 8).encode UploadAck.decode
  expect (second.position == "6" && final.position == "8") "remaining appends changed the extent"
  refused rpc "Finish" (close "7").encode .failedPrecondition
  let done ← call rpc "Finish" (close "8").encode UploadAck.decode
  let recovered ← call rpc "Finish" (close "8").encode UploadAck.decode
  expect (done.total == "8" && recovered.total == done.total && (← calls.get) == 1)
    "the exact close did not retain one result"
  let page ← call rpc "Read" (close "0").encode UploadOutputPage.decode
  let head ← IO.ofExcept (Hydra.Scheduler.Grpc.decodeSelectionBatch snapshot page.selected)
  expect (head.size == 5) "first result page did not use its independent reply bound"
  let page ← call rpc "Read" (close (toString head.size)).encode UploadOutputPage.decode
  let tail ← IO.ofExcept (Hydra.Scheduler.Grpc.decodeSelectionBatch snapshot page.selected)
  let reference ← IO.ofExcept (snapshot.plan)
  expect (decide (head ++ tail = reference.selected)) "positional response changed the full plan"
  discard <| call rpc "Release" (UploadId.encode ⟨token⟩) UploadAck.decode
  refused rpc "Read" (close "0").encode .notFound

  let deadline := (← IO.monoMsNow) + 20000
  let plan ← match ← Hydra.Scheduler.Grpc.Upload.planBefore "127.0.0.1" address deadline snapshot with
    | .ok plan => pure plan
    | .error cause => throw (IO.userError s!"owned placement upload: {cause.message}")
  expect (decide (plan = reference) && (← calls.get) == 2)
    "the native client did not validate a single exact logical result"

def main : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let server ← Hydra.Scheduler.Grpc.Upload.register Grpc.Server.empty
    { active := 1, retainedBytes := 1024 * 1024 } .default fun snapshot => do
      expect (decide (snapshot = fixtureSnapshot)) "the planner received a different logical snapshot"
      calls.modify (· + 1)
      return snapshot.plan.mapError fun cause => .invalidArgument cause
  let handler := Hydra.Scheduler.Grpc.Upload.handler server .default
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 8
    let .v4 address ← listener.getSockName | throw (IO.userError "expected IPv4")
    let peer ← IO.asTask (prio := .dedicated) (serve listener handler)
    try
      check address calls
    finally
      IO.cancel peer
  finally
    listener.close
  IO.println "positional native placement upload passed"
