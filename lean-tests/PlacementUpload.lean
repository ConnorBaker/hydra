import Hydra.Scheduler.Grpc.Upload
import Hydra.Scheduler.Grpc.Upload.Response
import Hydra.Scheduler.Grpc.Upload.Lifetime

open Hydra.Scheduler (Snapshot)
open Hydra.Scheduler.Grpc (PlanError)
open hydra_scheduler_v1 (UploadHeader UploadInputPage UploadPosition UploadAck UploadOutputPage UploadId)
open Std.Async Std.Net

private def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

open Hydra.Scheduler.Grpc.Upload.Response in
private def checkResults : IO Unit := do
  let snapshot : Snapshot := ⟨"jobs", #[⟨"cpu", 2, 0⟩],
    #[⟨"eval", .evaluation, #[⟨"first", "A", #[1]⟩]⟩,
      ⟨"build", .realization, #[⟨"second", "B", #[1]⟩]⟩]⟩
  let plan ← IO.ofExcept snapshot.plan
  let #[a, b] := plan.selected | throw (IO.userError "expected two solver choices")
  let first : Page := ⟨⟨"handle", snapshot.id, "0", "2"⟩, #[b]⟩
  let last : Page := ⟨⟨"handle", snapshot.id, "1", "2"⟩, #[a]⟩
  let read := reconstruct "handle" snapshot
  let reversed ← IO.ofExcept (read 2 [first, last])
  expect (decide (reversed.selected = #[b, a])) "result pages lost the returned order"
  -- A peer claiming an empty result can hide work even with the correct
  -- snapshot ID. Valid placement alone cannot identify what was solved.
  let empty ← IO.ofExcept (read 0 [])
  expect (empty.snapshotId == snapshot.id && empty.selected.isEmpty &&
    (snapshot.validate empty).isOk && decide (empty ≠ plan)) "expected a valid empty plan despite hidden work"
  let tight := { snapshot with resources := #[⟨"cpu", 2, 1⟩] }
  for row in [a, b] do
    IO.ofExcept (tight.validate ⟨tight.id, #[row]⟩)
    let single ← IO.ofExcept (reconstruct "handle" tight 1 [⟨{ first.range with total := "1" }, #[row]⟩])
    expect (decide (single.selected = #[row])) "one feasible selection failed to round-trip"
  expect (!(reconstruct "handle" tight 2 [first, last]).isOk)
    "individually feasible pages jointly exceeded capacity"
  expect (!(read 2 [first, { last with rows := #[b] }]).isOk)
    "the same request was selected across pages"
  expect (!(read 2 [first]).isOk) "accepted a proper prefix of the declared plan"
  for ack in [{ last.range with upload_id := "other" }, { last.range with snapshot_id := "other" },
      { last.range with position := "0" }, { last.range with position := "01" },
      { last.range with total := "1" }, { last.range with total := "02" }] do
    expect (!(read 2 [first, { last with range := ack }]).isOk) "accepted a changed result range"
  for rows in [#[], #[a, b]] do
    expect (!(push "handle" snapshot 2 first.rows last.range (fun _ => .ok rows)).isOk)
      "accepted a nonadvancing or overflowing result page"

private def largeRequests (n : Nat) (offer other : Snapshot.Alternative) : Array Snapshot.Request :=
  (Array.range n).map fun i =>
    ⟨toString i, if i % 2 == 0 then .evaluation else .realization, #[offer, other]⟩

-- Build an external reply directly so the test exercises the validator
-- independently of the reference planner's construction cost.
private def checkLargePlan : IO Unit := do
  let n := 2048
  let offer : Snapshot.Alternative := ⟨"slot", "A", #[1]⟩
  let other : Snapshot.Alternative := ⟨"other", "B", #[1]⟩
  let requests := largeRequests n offer other
  let snapshot : Snapshot := ⟨"large", #[⟨"cpu", n + 1, 1⟩], requests⟩
  let rows := requests.reverse.map fun r => (⟨r.id, r.kind, offer⟩ : Snapshot.Selection)
  let plan : Snapshot.Plan := ⟨snapshot.id, rows⟩
  IO.ofExcept (snapshot.validate plan)
  let tight := { snapshot with resources := #[⟨"cpu", n + 1, 2⟩] }
  expect (!(tight.validate plan).isOk) "ignored the extra held unit"
  let some last := rows.back? | throw (IO.userError "missing last selection")
  let some first := rows[0]? | throw (IO.userError "missing first selection")
  -- A different offer for an already selected request is still a duplicate.
  -- The remaining edits preserve both identifiers and fit the budget.
  for bad in [{ first with alternative := other }, { last with kind := .realization },
      { last with alternative.machine := "B" }, { last with alternative.charges := #[0] }] do
    expect (!(snapshot.validate ⟨snapshot.id, rows.pop.push bad⟩).isOk)
      "accepted a duplicate request or a changed offer"

-- Model a lost Finish reply using the handler's own transitions and idle
-- filter. All times are explicit, including the exact eviction boundary.
open Hydra.Scheduler.Grpc.Upload.Lifetime in
private def checkLifetime : IO Unit := do
  let receiving : Entry := ⟨⟨"empty", #[], 0⟩, 0, .receiving 10 0 #[]⟩
  let idle := 10
  expect (retain 9 idle receiving && !retain 10 idle receiving)
    "receiving upload expired at the wrong edit"
  let .ok (.compute #[], planning) := finish 1 0 receiving
    | throw (IO.userError "complete input failed to authorize solving")
  expect (retain 50 idle planning) "planning handle expired during a lost Finish"
  let .error retry := finish 50 0 planning | throw (IO.userError "retry started another solve")
  let .error cleanup := release planning | throw (IO.userError "released a running solver")
  expect (retry.code == .unavailable && cleanup.code == .failedPrecondition)
    "unexpected response to retry or cleanup while solving"
  let .ok done := complete 51 planning (.error (.internal "solver failed"))
    | throw (IO.userError "lost completion after a long solve")
  expect (retain 60 idle done && !retain 61 idle done && (release done).isOk)
    "completion did not start a fresh retention interval"
  let .ok (.retained (.error failure), refreshed) := finish 60 0 done
    | throw (IO.userError "retried Finish did not replay the retained failure")
  expect (failure.code == .internal && failure.message == "solver failed" &&
    retain 69 idle refreshed && !retain 70 idle refreshed && !(complete 61 refreshed (.ok #[])).isOk)
    "replay changed the outcome or failed to refresh retention"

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

-- The first offer wins ties despite its lexically later ID. Held load
-- leaves one fallback, then one omission before a zero-charge request.
private def largePlacement : Snapshot × Snapshot.Plan :=
  let n := 2048
  let first : Snapshot.Alternative := ⟨"slot", "A", #[1, 0]⟩
  let fallback : Snapshot.Alternative := ⟨"other", "B", #[0, 1]⟩
  let free : Snapshot.Alternative := ⟨"free", "A", #[0, 0]⟩
  let work := largeRequests n first fallback
  let snapshot : Snapshot := ⟨"ordered", #[⟨"cpu", n, 2⟩, ⟨"io", 3, 2⟩],
    work.push ⟨"last", .evaluation, #[free]⟩⟩
  let rows := (work.extract 0 (n - 2)).map fun r => (⟨r.id, r.kind, first⟩ : Snapshot.Selection)
  let expected := (rows.push ⟨"2046", .evaluation, fallback⟩).push ⟨"last", .evaluation, free⟩
  (snapshot, ⟨snapshot.id, expected⟩)

private def checkLargeUpload (address : SocketAddressV4) (calls : IO.Ref Nat) : IO Unit := do
  let (snapshot, expected) := largePlacement
  let submit := fun input => do
    Hydra.Scheduler.Grpc.Upload.planBefore "127.0.0.1" address ((← IO.monoMsNow) + 20000) input
  let answer ← match ← submit snapshot with
    | .ok plan => pure plan
    | .error cause => throw (IO.userError cause.message)
  expect (decide (answer = expected) && (← calls.get) == 1)
    "large upload changed request order, first fit, held charges or zero-cost work"
  let duplicate := { snapshot with requests := snapshot.requests.push ⟨"0", .realization, #[]⟩ }
  let .error localError := duplicate.plan | throw (IO.userError "planner accepted duplicate work")
  let .error (.invalidRequest remoteError) ← submit duplicate
    | throw (IO.userError "upload accepted duplicate work or failed after submission")
  expect (localError == "duplicate request identifier \"0\"" && remoteError == localError &&
    (← calls.get) == 1) "schema rejection changed or invoked the planner"

-- A previous client's best-effort Release need not free this fixture's slot.
private def withServer (expected : Snapshot)
    (exercise : SocketAddressV4 → IO.Ref Nat → IO Unit) : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let server ← Hydra.Scheduler.Grpc.Upload.register Grpc.Server.empty
    { active := 1, retainedBytes := 1024 * 1024 } .default fun snapshot => do
      expect (decide (snapshot = expected)) "the planner received a different logical snapshot"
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
      exercise address calls
    finally
      IO.cancel peer
  finally
    listener.close

def main : IO Unit := do
  checkResults
  checkLifetime
  checkLargePlan
  withServer fixtureSnapshot check
  withServer largePlacement.1 checkLargeUpload
  IO.println "positional native placement upload passed"
