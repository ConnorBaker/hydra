import HydraPlacementSession.Protocol.Placement.Service
import HydraPlanning.PhaseAdvice
import HydraPlacementRpc.Grpc.Upload
import HydraPlacementRpc.Grpc.Upload.Response
import HydraPlacementRpc.Grpc.Upload.Lifetime
import HydraTestSupport.Assertions

open Hydra.Scheduler (Snapshot)
open Hydra.Transport.Grpc (CallError)
open hydra_scheduler_v1 (UploadHeader UploadInputPage UploadPosition UploadAck UploadOutputPage UploadId)
open Std.Async Std.Net
open Hydra.TestSupport (expect)

-- Reusing the snapshot ID can make a stale unary answer admissible after
-- the planner's preferred placement changes. The reply carries references
-- to local offers, including when the work changes kind.
open Hydra.Scheduler.Grpc in
private def checkUnaryReply : IO Unit := do
  let a : Snapshot.Alternative := ⟨"a", "A", #[1, 0]⟩
  let b : Snapshot.Alternative := ⟨"b", "B", #[0, 1]⟩
  let prior : Snapshot := ⟨"same", #[⟨"A slots", 1, 1⟩, ⟨"B slots", 1, 0⟩],
    #[⟨"job", .realization, #[a, b]⟩]⟩
  let old ← IO.ofExcept prior.plan
  let #[choice] := old.selected | throw (IO.userError "expected one placement")
  let servePlan := fun planner messages => do
    let #[method] := (registerWithPlanner _root_.Grpc.Server.empty planner).methods
      | throw (IO.userError "expected one Plan endpoint")
    let .clientStream handler := method.handler | throw (IO.userError "expected a whole request check")
    handler messages
  let input := encodeRequest prior
  let solve := fun s => do
    expect (s == prior) "planner received a different snapshot"
    firstFitPlanner s
  let (payload, status) ← servePlan solve #[input]
  expect (status.code == .ok) "valid plan rejected"
  -- Preflight can use just the schema. An actual empty reply still names an input.
  let (_, empty) ← servePlan (fun s => pure (.ok ⟨s.id, #[]⟩)) #[input]
  let (_, foreign) ← servePlan (fun _ => pure (.ok ⟨"other", #[]⟩)) #[input]
  expect (empty.code == .ok && foreign.code == .internal) "empty plan bypassed snapshot identity"
  let (_, failure) ← servePlan (fun _ => pure (.error .ok)) #[input]
  expect (failure.code == .internal) "planner error surfaced as an OK response"
  let (_, multiple) ← servePlan (fun _ => throw (IO.userError "unexpected planner call")) #[input, input]
  expect (multiple.code == .invalidArgument) "multiple requests reached the planner"
  let ok : Hpack.HeaderField := ⟨"grpc-status".toUTF8, "0".toUTF8⟩
  let replay := planWith .default fun _ => pure (.ok ⟨.ok, payload, #[], #[ok]⟩)
  let current := { prior with resources := #[⟨"A slots", 1, 0⟩, ⟨"B slots", 1, 0⟩] }
  let fresh ← IO.ofExcept current.plan
  expect (choice.alternative == b && fresh.selected == #[⟨"job", .realization, a⟩] &&
      (← replay current).toOption == some old)
    "a feasible earlier plan should pass even when first fit changes"
  let switched := { current with requests := #[⟨"job", .evaluation, #[a, b]⟩] }
  let expected : Snapshot.Plan := ⟨current.id, #[⟨"job", .evaluation, b⟩]⟩
  expect (!(switched.validate old).isOk && (← replay switched).toOption == some expected)
    "the reply must resolve against the caller's work kind"
  let (_, stale) ← servePlan (fun _ => pure (.ok old)) #[encodeRequest switched]
  expect (stale.code == .internal) "planner returned an offer for a different work kind"
  let busy := { current with resources := #[⟨"A slots", 1, 0⟩, ⟨"B slots", 1, 1⟩] }
  for invalid in [busy, { current with id := "other" }] do
    let .error (.invalidReply _) ← replay invalid
      | throw (IO.userError "stale reply bypassed current capacity or snapshot identity")
  let cut := fun _ => throw (IO.userError "connection lost")
  let .error (.transport _) ← planWith .default cut current
    | throw (IO.userError "the unary caller did not report the transport cut")
  let sent ← IO.mkRef false
  let reject := fun _ => do
    sent.set true
    return .ok (⟨.invalidArgument "declined", ByteArray.empty, #[], #[]⟩ : _root_.Grpc.CallResult)
  let tiny ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked 1 1)
  let .error (.invalidRequest _) ← planWith .default reject { current with id := "" }
    | throw (IO.userError "expected invalid snapshot rejection")
  let .error (.invalidRequest _) ← planWith tiny reject current
    | throw (IO.userError "expected request limit rejection")
  expect (!(← sent.get)) "a local rejection reached the unary transport"
  let .error (.status status) ← planWith .default reject current
    | throw (IO.userError "lost the planner's rejection")
  expect ((← sent.get) && status.code == .invalidArgument) "incorrect peer status"
  let .error (.invalidReply _) ← planWith .default (fun _ => pure (.error "bad frame")) current
    | throw (IO.userError "expected a rejected reply for a bad frame")
  let .error (.invalidReply _) ← planWith .default (fun _ => pure (.ok ⟨.ok, payload, #[], #[]⟩)) current
    | throw (IO.userError "accepted a reply without a success trailer")
  let small ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked (encodeRequest current).size 1)
  let .error (.invalidReply _) ← planWith small (fun _ => pure (.ok ⟨.ok, payload, #[], #[ok]⟩)) current
    | throw (IO.userError "accepted an oversized reply")

open Hydra.Scheduler.Grpc in
private def invokeUpload (server : _root_.Grpc.Server) (name : String) (input : ByteArray) :
    IO (ByteArray × _root_.Grpc.Status) := do
  let some method := server.methods.find? (fun m => m.service == Upload.service && m.method == name)
    | throw (IO.userError s!"missing {name}")
  let .clientStream handler := method.handler | throw (IO.userError "expected a whole request check")
  handler #[input]

-- Enter the registered handlers during the planner callback, before Finish
-- can publish a result. A failed cleanup attempt must leave the upload live.
open Hydra.Scheduler.Grpc in
private def checkBusyRelease : IO Unit := do
  let input : Snapshot := ⟨"busy", #[], #[]⟩
  let live ← IO.mkRef (none : Option (_root_.Grpc.Server × String))
  let calls ← IO.mkRef 0
  let planner : Upload.Server.Planner := fun s => do
    calls.modify (· + 1)
    let some (server, token) ← live.get | throw (IO.userError "missing active upload")
    let (_, released) ← invokeUpload server "Release" (UploadId.encode ⟨token⟩)
    let (_, retried) ← invokeUpload server "Finish" (UploadPosition.encode ⟨token, "0"⟩)
    expect (released.code == .failedPrecondition && retried.code == .unavailable)
      "busy upload allowed deletion or a second solve"
    firstFitPlanner s
  let server ← Upload.register (nativeServer planner .default)
    { active := 1, retainedBytes := 65536 } .default planner
  let (body, opened) ← invokeUpload server "Begin" (Upload.Client.header input).encode
  expect (opened.code == .ok) "could not open an empty upload"
  let token := (← IO.ofExcept (UploadAck.decode body)).upload_id
  live.set (some (server, token))
  let finish := UploadPosition.encode ⟨token, "0"⟩
  let (answer, closed) ← invokeUpload server "Finish" finish
  live.set none
  let (again, replayed) ← invokeUpload server "Finish" finish
  expect (closed.code == .ok && replayed.code == .ok && answer == again && (← calls.get) == 1)
    "failed cleanup lost or recomputed the result"
  let (_, released) ← invokeUpload server "Release" (UploadId.encode ⟨token⟩)
  let (_, missing) ← invokeUpload server "Finish" finish
  expect (released.code == .ok && missing.code == .notFound)
    "successful cleanup kept the result available"

-- Decide the two session observations on the actual returned plan.
open Hydra.Protocol.Placement in
private def acceptedOutsideFirstFit (s : Snapshot) (p : Snapshot.Plan) :
    Decidable ((caller s).MTr .ready [.request s, .response p] (.accepted p) ∧
      ¬ Service.Delivered Service.firstFit s p) :=
  decidable_of_iff (s.validate p = .ok () ∧ s.plan ≠ .ok p) (by
    rw [Service.firstFit_iff]
    exact and_congr ⟨response_trace, fun trace => (accepted_trace trace).2⟩ Iff.rfl)

-- Two genuine Begin replies agree on the snapshot id and count. The
-- resources of the allocation that issued the token decide the solve.
open Hydra.Scheduler.Grpc in
private def checkCrossedBegin : IO Unit := do
  let a : Snapshot.Alternative := ⟨"a", "A", #[1, 0]⟩
  let b : Snapshot.Alternative := ⟨"b", "B", #[0, 1]⟩
  let current : Snapshot := ⟨"same", #[⟨"A slots", 1, 0⟩, ⟨"B slots", 1, 0⟩],
    #[⟨"work", .realization, #[a, b]⟩]⟩
  let occupied := { current with resources := #[⟨"A slots", 1, 1⟩, ⟨"B slots", 1, 0⟩] }
  let solved ← IO.mkRef (#[] : Array Snapshot)
  let planner : Upload.Server.Planner := fun s => do
    solved.modify (·.push s)
    firstFitPlanner s
  let server ← Upload.register (nativeServer planner .default)
    { active := 2, retainedBytes := 65536 } .default planner
  let invoke := invokeUpload server
  let (other, status) ← invoke "Begin" (Upload.Client.header occupied).encode
  let foreign ← IO.ofExcept (UploadAck.decode other)
  expect (status.code == .ok) "foreign Begin failed"
  let saved ← IO.mkRef (none : Option UploadAck)
  let crossed : Upload.Read.Call := fun method bytes => do
    let (payload, result) ← invoke method bytes
    expect (result.code == .ok) s!"unexpected crossed {method} failure"
    if method == "Begin" then
      let own ← IO.ofExcept (UploadAck.decode payload)
      expect (own.upload_id != foreign.upload_id && bytes == (Upload.Client.header current).encode &&
        bytes != (Upload.Client.header occupied).encode) "expected different live allocations"
      saved.set (some own)
      return .ok other
    return .ok payload
  let .ok plan ← Upload.Client.run (fun _ => crossed) 1000 current .default
    | throw (IO.userError "crossed Begin unexpectedly rejected")
  let (_, gone) ← invoke "Finish" (UploadPosition.encode ⟨foreign.upload_id, "1"⟩)
  expect (gone.code == .notFound && (← solved.get) == #[occupied] &&
    plan.selected == #[⟨"work", .realization, b⟩] &&
    @decide _ (acceptedOutsideFirstFit current plan)) "crossed token did not select and retire foreign input"
  let some own ← saved.get | throw (IO.userError "missing original response")
  let .ok opened := Upload.Client.acceptBegin current own | throw (IO.userError "original response rejected")
  let exact : Upload.Read.Call := fun method bytes => do
    let (payload, ok) ← invoke method bytes
    expect (ok.code == .ok) s!"original {method} failed"
    if method == "Append" then
      let page ← IO.ofExcept (UploadInputPage.decode bytes)
      let changed := { page with requests := (encodeRequestBatch current.resources
        #[⟨"warp", .realization, #[a, b]⟩]) }
      let (_, conflict) ← invoke method changed.encode
      expect (changed.encode.size == bytes.size && conflict.code == .failedPrecondition)
        "accepted a changed fragment at the same offset"
      let (again, replay) ← invoke method bytes
      expect (replay.code == .ok && again == payload) "identical Append did not replay"
    return .ok payload
  let .ok fresh ← Upload.Client.exchange exact .default opened
    | throw (IO.userError "original handle did not survive foreign cleanup")
  let (_, released) ← invoke "Release" (UploadId.encode ⟨own.upload_id⟩)
  expect (released.code == .ok && (← solved.get) == #[occupied, current] &&
    fresh.selected == #[⟨"work", .realization, a⟩]) "wrong input after replay"

-- Two forecasts for the same hard batch have identical Begin bytes.
-- Only their Append pages distinguish the predicted demands.
private inductive Replay where | current | conflict | substitute | blocked deriving BEq

open Hydra.Scheduler Hydra.Scheduler.Grpc in
private def checkForecastReplay : IO Unit := do
  let a : Snapshot.Alternative := ⟨"a", "A", #[1]⟩
  let b : Snapshot.Alternative := ⟨"b", "B", #[1]⟩
  let hard : Snapshot := ⟨"job", #[⟨"slots", 1, 0⟩], #[⟨"work", .evaluation, #[a, b]⟩]⟩
  let incumbent ← IO.ofExcept hard.plan
  let prepare := fun (x y : Nat) => do
    let comparison ← IO.ofExcept (PhaseAdvice.prepare hard incumbent
      ⟨hard.id, #[⟨"cpu", 1, 0⟩], fun _ offer => some #[if offer == a then x else y]⟩)
    let some projected := comparison.projection | throw (IO.userError "missing comparison")
    return (comparison, projected)
  let (_, prior) ← prepare 2 1
  let old ← IO.ofExcept prior.plan
  for mode in [Replay.current, .conflict, .substitute, .blocked] do
    let (comparison, current) ← prepare 1 (if mode == .blocked then 2 else 0)
    let fresh ← IO.ofExcept current.plan
    expect ((Upload.Client.header prior).encode == (Upload.Client.header current).encode &&
      old.selected.map (·.alternative.machine) == #["B"] &&
      fresh.selected.map (·.alternative.machine) == #["A"]) "missing competing forecasts"
    let submitted := if mode == .current then current else prior
    let solved ← IO.mkRef (#[] : Array Snapshot)
    let planner : Upload.Server.Planner := fun s => do
      solved.modify (·.push s)
      firstFitPlanner s
    let server ← Upload.register _root_.Grpc.Server.empty { active := 1, retainedBytes := 65536 }
      .default planner
    let invoke := invokeUpload server
    let calls ← IO.mkRef (#[] : Array String)
    let peer : Upload.Read.Call := fun method bytes => do
      calls.modify (·.push method)
      if method == "Append" && mode != .current then
        let page ← IO.ofExcept (UploadInputPage.decode bytes)
        let earlier := { page with requests := encodeRequestBatch prior.resources prior.requests }
        let (accepted, ok) ← invoke method earlier.encode
        let (_, refused) ← invoke method bytes
        let (again, replayed) ← invoke method earlier.encode
        expect (ok.code == .ok && refused.code == .failedPrecondition &&
          replayed.code == .ok && again == accepted) "conflict changed the earlier input"
        if mode == .conflict then return .error (.status refused)
        -- Inject a stale acknowledgement. All subsequent replies are genuine.
        return .ok accepted
      let (payload, status) ← invoke method bytes
      expect (status.code == .ok) s!"unexpected {method} failure"
      if method == "Finish" then
        let (again, replayed) ← invoke method bytes
        expect (replayed.code == .ok && again == payload) "Finish replay changed the count"
      if method == "Read" then
        let (range, batch) ← IO.ofExcept (Upload.Read.decode payload)
        let request ← IO.ofExcept (UploadPosition.decode bytes)
        IO.ofExcept (Upload.Response.checkAck range request.upload_id submitted.id 0 1)
        let rows ← IO.ofExcept (decodeSelectionBatch submitted batch)
        expect (rows == (if mode == .current then fresh else old).selected)
          "retained reply differs from first fit on the accepted input"
      if method == "Release" then
        let token := (← IO.ofExcept (UploadId.decode bytes)).upload_id
        let (_, absent) ← invoke "Read" (UploadPosition.encode ⟨token, "0"⟩)
        expect (absent.code == .notFound) "released answer remained readable"
      return .ok payload
    let answer ← Upload.Client.run (fun _ => peer) 1000 current .default
    if mode == .conflict then
      let .error (.status rejected) := answer | throw (IO.userError "conflict was hidden")
      expect (rejected.code == .failedPrecondition && (← solved.get).isEmpty &&
        (← calls.get) == #["Begin", "Append", "Release"]) "rejected replay reached the planner"
      continue
    expect ((← solved.get) == #[submitted] &&
      (← calls.get) == #["Begin", "Append", "Finish", "Read", "Release"])
      "wrong solver input, solve count or caller trace"
    if mode == .blocked then
      let .error (.invalidReply _) := answer | throw (IO.userError "accepted an infeasible B")
    else
      let .ok plan := answer | throw (IO.userError "expected feasible advice")
      let result := PhaseAdvice.finishObserved comparison (some plan)
      if mode == .current then
        expect (plan == fresh && result == (incumbent, .preserved)) "changed matching input"
      else
        let changed : Snapshot.Plan := ⟨hard.id, #[⟨"work", .evaluation, b⟩]⟩
        expect (PhaseAdvice.finishObserved comparison (some old) == (incumbent, .declined) &&
          @decide _ (acceptedOutsideFirstFit current plan) &&
          plan.selected == #[⟨"work", .evaluation, { b with charges := #[1, 0] }⟩] &&
          result == (changed, .changed)) "local validity incorrectly identified the solved input"

-- Keep one real Read reply in flight while another call releases the handle.
-- A read at the exact end succeeds but cannot extend the client's selection prefix.
open Hydra.Scheduler.Grpc in
private def checkDelayedRead : IO Unit := do
  let input : Snapshot := ⟨"single", #[⟨"cpu", 1, 0⟩],
    #[⟨"build", .realization, #[⟨"slot", "A", #[1]⟩]⟩]⟩
  let expected ← IO.ofExcept input.plan
  let server ← Upload.register (nativeServer firstFitPlanner .default)
    { active := 1, retainedBytes := 65536 } .default firstFitPlanner
  let invoke := invokeUpload server
  let calls ← IO.mkRef (#[] : Array String)
  let delayed : Upload.Read.Call := fun name request => do
    calls.modify (·.push name)
    let (payload, status) ← invoke name request
    if name == "Release" then
      expect (status.code == .notFound) "cleanup still found the released upload"
    if status.code != .ok then return .error (.status status)
    if name == "Read" then
      let wire ← IO.ofExcept (UploadPosition.decode request)
      let (last, endStatus) ← invoke "Read" (UploadPosition.encode ⟨wire.upload_id, "1"⟩)
      let (range, bytes) ← IO.ofExcept (Upload.Read.decode last)
      IO.ofExcept (Upload.Response.checkAck range wire.upload_id input.id 1 1)
      let rows ← IO.ofExcept (decodeSelectionBatch input bytes)
      expect (endStatus.code == .ok && rows.isEmpty &&
        !(Upload.Response.push wire.upload_id input 1 expected.selected range (fun _ => .ok rows)).isOk)
        "the exact-end reply was missing or passed as a selection page"
      let (_, released) ← invoke "Release" (UploadId.encode ⟨wire.upload_id⟩)
      let (_, missing) ← invoke "Read" request
      expect (released.code == .ok && missing.code == .notFound)
        "release did not remove the upload before delivery"
    return .ok payload
  let .ok answer ← Upload.Client.run (fun _ => delayed) 1000 input .default
    | throw (IO.userError "a delayed Read reply failed after release")
  expect (answer == expected && (← calls.get) == #["Begin", "Append", "Finish", "Read", "Release"])
    "the client changed the retained proposal or repeated a call"

  -- Misattribute an actual Release acknowledgment to Finish. Both Finish
  -- calls reported one row. Only the substituted reply says zero.
  calls.set #[]
  let substituted : Upload.Read.Call := fun name request => do
    calls.modify (·.push name)
    let (payload, status) ← invoke name request
    if name == "Release" then
      expect (status.code == .notFound) "cleanup found an already released result"
    if status.code != .ok then return .error (.status status)
    if name != "Finish" then return .ok payload
    let wire ← IO.ofExcept (UploadPosition.decode request)
    let (again, retried) ← invoke "Finish" request
    let count ← IO.ofExcept (UploadAck.decode payload)
    IO.ofExcept (Upload.Response.checkAck count wire.upload_id input.id 0 1)
    expect (retried.code == .ok && again == payload) "Finish replay changed the nonempty count"
    let (other, released) ← invoke "Release" (UploadId.encode ⟨wire.upload_id⟩)
    expect (released.code == .ok) "missing Release acknowledgment"
    return .ok other
  let .ok empty ← Upload.Client.run (fun _ => substituted) 1000 input .default
    | throw (IO.userError "expected a well-formed but misattributed zero")
  expect (empty == ⟨input.id, #[]⟩ && expected.selected.size == 1 &&
    (← calls.get) == #["Begin", "Append", "Finish", "Release"])
    "substituted zero did not suppress the selection read"

open Hydra.Scheduler.Grpc in
private def checkBeginBudget : IO Unit := do
  let size := (UploadAck.encode ⟨String.ofList (List.replicate 64 'a'), "s", "0", "0"⟩).size
  let limits ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked 2048 size)
  let server ← Upload.register (nativeServer firstFitPlanner limits)
    { active := 1, retainedBytes := 65536 } limits firstFitPlanner
  let snapshot : Snapshot := ⟨"s", #[⟨"cpu", 1, 0⟩], #[]⟩
  let submit := fun id => invokeUpload server "Begin" (Upload.Client.header { snapshot with id }).encode
  let (body, refused) ← submit "é"
  expect (body.isEmpty && refused.code == .resourceExhausted) "oversized Begin receipt accepted"
  -- Drop the successful acknowledgment between the handler and the caller.
  let cut : Upload.Read.Call := fun method request => do
    expect (method == "Begin") "the caller used a handle it never received"
    let (payload, status) ← invokeUpload server method request
    let opened ← IO.ofExcept (UploadAck.decode payload)
    expect (status.code == .ok && payload.size == size && opened.snapshot_id == "s" &&
      Upload.Client.tokenShape opened.upload_id) "refused Begin consumed the only upload slot"
    return .error (.transport (IO.userError "lost Begin reply"))
  let .error (.transport _) ← Upload.Client.run (fun _ => cut) 1000 snapshot limits
    | throw (IO.userError "lost Begin reply was confirmed")
  let (_, full) ← submit "s"
  expect (full.code == .resourceExhausted) "lost Begin reply unexpectedly freed the slot"

open Hydra.Scheduler.Grpc in
private def checkCursorBudget (n : Nat) : IO Unit := do
  let token := String.ofList (List.replicate 64 'a')
  let total := toString n
  let size := (UploadAck.encode ⟨token, "s", total, total⟩).size
  let requests := (Array.range n).map fun i =>
    (⟨toString i, .realization, #[⟨"x", "worker", #[1]⟩]⟩ : Snapshot.Request)
  let input : Snapshot := ⟨"s", #[⟨"cpu", n, 0⟩], requests⟩
  let calls ← IO.mkRef 0
  let planner : Upload.Server.Planner := fun s => do
    calls.modify (· + 1)
    firstFitPlanner s
  for budget in [size - 1, size] do
    let limits ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked 32768 budget)
    let server ← Upload.register (nativeServer planner limits) { active := 1, retainedBytes := 65536 }
      limits planner
    let invoke := invokeUpload server
    let (body, status) ← invoke "Begin" (Upload.Client.header input).encode
    if budget < size then
      expect (body.isEmpty && status.code == .resourceExhausted)
        "Begin admitted an upload whose final acknowledgment cannot fit"
      let short := { input with requests := input.requests.pop }
      let (_, accepted) ← invoke "Begin" (Upload.Client.header short).encode
      expect (accepted.code == .ok && (← calls.get) == 0) "shorter upload lost its slot"
    else
      let opened ← IO.ofExcept (UploadAck.decode body)
      let id := opened.upload_id
      let page := fun (start stop : Nat) => UploadInputPage.encode
        ⟨id, toString start, encodeRequestBatch input.resources (requests.extract start stop)⟩
      let firstPage := page 0 (n - 1)
      let (first, accepted) ← invoke "Append" firstPage
      expect (accepted.code == .ok && (← IO.ofExcept (UploadAck.decode first)).position == toString (n - 1))
        "missing firstPage receipt"
      let (empty, early) ← invoke "Finish" (UploadPosition.encode ⟨id, total⟩)
      expect (empty.isEmpty && early.code == .failedPrecondition && (← calls.get) == 0)
        "declared extent substituted for the final request"
      let (ack, appended) ← invoke "Append" (page (n - 1) n)
      expect (appended.code == .ok && ack.size == budget) "final cursor did not use its exact budget"
      let (unsealed, denied) ← invoke "Read" (UploadPosition.encode ⟨id, "0"⟩)
      expect (unsealed.isEmpty && denied.code == .failedPrecondition && (← calls.get) == 0)
        "complete input exposed an unsealed plan"
      -- The same firstPage receipt is possible on both sides of the last Append.
      let (again, replayed) ← invoke "Append" firstPage
      expect (replayed.code == .ok && again == first) "replay changed the prefix receipt"
      for _ in [:2] do
        let (receipt, closed) ← invoke "Finish" (UploadPosition.encode ⟨id, total⟩)
        expect (closed.code == .ok && (← IO.ofExcept (UploadAck.decode receipt)).total == total &&
          (← calls.get) == 1) "Finish lost or recomputed the plan"

open Hydra.Scheduler.Grpc in
private def checkUploadError : IO Unit := do
  let calls ← IO.mkRef 0
  let planner : Upload.Server.Planner := fun _ => do
    calls.modify (· + 1)
    return .error .ok
  let server ← Upload.register (nativeServer planner .default) { retainedBytes := 65536 }
    .default planner
  let invoke := invokeUpload server
  let snapshot : Snapshot := ⟨"failure", #[⟨"cpu", 1, 0⟩], #[]⟩
  let (payload, status) ← invoke "Begin" (Upload.Client.header snapshot).encode
  expect (status.code == .ok) "opening an empty upload failed"
  let opened ← IO.ofExcept (UploadAck.decode payload)
  let request := UploadPosition.encode ⟨opened.upload_id, "0"⟩
  for name in ["Finish", "Finish", "Read"] do
    let (body, result) ← invoke name request
    expect (result.code == .internal && body.isEmpty && (← calls.get) == 1)
      s!"{name} lost or recomputed a retained planner error"

open Hydra.Scheduler.Grpc.Upload.Response in
private def checkResults : IO Unit := do
  let snapshot : Snapshot := ⟨"jobs", #[⟨"cpu", 2, 0⟩],
    #[⟨"eval", .evaluation, #[⟨"first", "A", #[1]⟩]⟩,
      ⟨"build", .realization, #[⟨"second", "B", #[1]⟩]⟩]⟩
  let plan ← IO.ofExcept snapshot.plan
  let #[a, b] := plan.selected | throw (IO.userError "expected two solver choices")
  -- Decode is also used before validation. A later duplicate request must not
  -- supply an alternative missing from the first, even on an indexed page.
  let later : Snapshot.Request := ⟨a.requestId, b.kind, #[b.alternative]⟩
  let crossed := { snapshot with requests := snapshot.requests ++ Array.replicate 20 later }
  let entry := Hydra.Scheduler.Grpc.encodeSelection { b with requestId := a.requestId }
  let body := (Array.range 20).foldl (fun bs _ => Proto.Wire.encodeBytes bs 1 entry) ByteArray.empty
  let .error "reply selected an alternative outside the request's offers" :=
      Hydra.Scheduler.Grpc.decodeSelectionBatch crossed body
    | throw (IO.userError "a later duplicate supplied an unoffered alternative")
  -- A page claiming one row may carry many. Decode its final row before
  -- diagnosing the extent; never let the hint affect error precedence.
  let one := Hydra.Scheduler.Grpc.encodeSelection b
  let repeated := (Array.range 20).foldl (fun bs _ => Proto.Wire.encodeBytes bs 1 one) ByteArray.empty
  let accept := fun bytes => push "handle" crossed 1 #[] ⟨"handle", crossed.id, "0", "1"⟩
    (fun _ => Hydra.Scheduler.Grpc.decodePage crossed 1 (crossed.requestLookup 1) bytes)
  let .error "placement result has an empty page or exceeds its declared range" := accept repeated
    | throw (IO.userError "accepted more selections than declared")
  let .error "reply selected an alternative outside the request's offers" :=
      accept (Proto.Wire.encodeBytes repeated 1 entry)
    | throw (IO.userError "extent error hid the last malformed selection")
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

-- A crossed Begin reply can carry a real handle for someone else's upload.
-- Use the table edits to distinguish a refusal from destructive cleanup.
open Hydra.Scheduler.Grpc.Upload in
private def checkBegin : IO Unit := do
  let snapshot : Snapshot := ⟨"jobs", #[⟨"cpu", 2, 0⟩], #[]⟩
  let token := String.ofList (List.replicate 64 'a')
  let policy : Policy := { retainedBytes := 1000 }
  let matched : UploadAck := ⟨token, snapshot.id, "0", "0"⟩
  for reply in [{ matched with snapshot_id := "other" }, { matched with total := "1" },
      { matched with position := "1" }, { matched with position := "00" },
      { matched with upload_id := "short" }, matched] do
    let .ok (_, table) := (Edit.begin token ⟨reply.snapshot_id, snapshot.resources, 0⟩ 10).run policy 1 {}
      | throw (IO.userError "fixture allocation failed")
    let live ← IO.mkRef table
    let calls ← IO.mkRef (#[] : Array String)
    let peer : Client.Endpoint := fun _ method bytes => do
      calls.modify (·.push method)
      match method with
      | "Begin" => return .ok reply.encode
      | "Finish" => return .error (.transport (IO.userError "lost Finish"))
      | "Release" =>
        let wire ← IO.ofExcept (UploadId.decode bytes)
        let .ok (ack, next) := (Edit.release wire.upload_id).run policy 2 (← live.get)
          | throw (IO.userError "invalid cleanup token")
        live.set next
        return .ok ack.encode
      | _ => throw (IO.userError s!"unexpected upload method {method}")
    let correct := reply.upload_id == token && reply.snapshot_id == snapshot.id &&
      reply.total == "0" && reply.position == "0"
    match ← Client.run peer ((← IO.monoMsNow) + 5000) snapshot .default with
    | .error (.invalidReply _) =>
      expect ((← calls.get) == #["Begin"] && (← live.get).contains token &&
        !correct)
        "a rejected Begin handle was used or a valid one rejected"
    | .error (.transport _) =>
      expect ((← calls.get) == #["Begin", "Finish", "Release"] && (← live.get).isEmpty &&
        correct)
        "cleanup requires a matching Begin, even on failure"
    | _ => throw (IO.userError "unexpected upload outcome")

-- Exercise the last two reservations with no intervening table edits.
-- Repeated entropy must not conceal a changed generation.
private def checkGeneration : IO Unit := do
  let suffix := ByteArray.mk (Array.replicate 24 0xab)
  let previous := UInt64.ofNat (UInt64.size - 2)
  let last := UInt64.ofNat (UInt64.size - 1)
  let left := Hydra.Hex.encode (Hydra.Scheduler.Grpc.Upload.Server.handleBytes previous suffix)
  let right := Hydra.Hex.encode (Hydra.Scheduler.Grpc.Upload.Server.handleBytes last suffix)
  expect (left != right && Hydra.Scheduler.Grpc.Upload.Client.tokenShape left &&
    Hydra.Scheduler.Grpc.Upload.Client.tokenShape right) "generation lost under repeated entropy"
  let table : Hydra.Scheduler.Grpc.Upload.Registration :=
    ⟨← Std.Mutex.new {}, ← Std.Mutex.new (some previous)⟩
  for startBytes in ["feffffffffffffff", "ffffffffffffffff"] do
    let .ok token ← Hydra.Scheduler.Grpc.Upload.Server.draw table
      | throw (IO.userError "refused an available upload generation")
    expect (token.startsWith startBytes && Hydra.Scheduler.Grpc.Upload.Client.tokenShape token)
      "unexpected last upload generations"
  for _ in [0:2] do
    let .error exhausted ← Hydra.Scheduler.Grpc.Upload.Server.draw table
      | throw (IO.userError "upload generation wrapped")
    expect (exhausted.code == .resourceExhausted) "wrong rollover refusal"

-- The table API accepts a token as an argument. The registered Begin
-- issues it internally. Force reuse only at the table boundary.
open Hydra.Scheduler.Grpc.Upload in
private def checkReallocatedRelease : IO Unit := do
  let token := String.ofList (List.replicate 64 'b')
  let policy : Policy := {active := 2, retainedBytes := 1024}
  let begin := Edit.begin token ⟨"same", #[⟨"cpu", 1, 0⟩], 0⟩ 32
  let release := Edit.release token
  let (.ok first, live) := begin.commit policy 0 {} | throw (IO.userError "first allocation failed")
  let (.error collision, live) := begin.commit policy 1 live
    | throw (IO.userError "replaced a live handle")
  let (.ok _, planning) := (Edit.close ⟨token, "0"⟩).commit policy 2 live
    | throw (IO.userError "first close failed")
  let (.ok _, done) := (Edit.publish token (.ok #[])).commit policy 3 planning
    | throw (IO.userError "first publish failed")
  let (.ok original, gone) := release.commit policy 4 done
    | throw (IO.userError "first Release failed")
  let (.ok second, reused) := begin.commit policy 5 gone
    | throw (IO.userError "reallocation failed")
  let (.ok retry, erased) := release.commit policy 6 reused
    | throw (IO.userError "delayed Release failed")
  expect (collision.code == .internal && !gone.contains token && reused.contains token &&
    !erased.contains token && first.encode == second.encode && original.encode == retry.encode)
    "a delayed Release must erase the new allocation with the same acknowledgement"

private def fixtureSnapshot : Snapshot :=
  let machine := String.ofList (List.replicate (48 * 1024) 'w')
  ⟨"complete-placement", #[⟨"shared slots", 8, 0⟩],
    (Array.range 8).map fun index => ⟨toString index, .evaluation, #[⟨"offer", machine, #[1]⟩]⟩⟩

private abbrev Rpc := String → ByteArray → IO (Except CallError ByteArray)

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

private def serve (listener : TCP.Socket.Server) (handler : H2.StreamHandler)
    (cut : IO.Ref Bool) (accepted : TCP.Socket.Client → IO Unit := fun _ => pure ()) : IO Unit :=
  (do
    repeat
      if ← IO.checkCanceled then return
      let socket ← listener.accept
      try
        accepted socket
        let tcp := H2.tcpTransportAsync socket
        let transport : H2.AsyncByteTransport := { tcp with
          send := fun bytes => do unless ← cut.get do tcp.send bytes
          recv? := fun n => do if ← cut.get then return none else tcp.recv? n }
        H2.serveTransportAsync transport handler
      finally
        cut.set false
        socket.close : Async Unit).block

private inductive RefusalCase where
  | trailers | trailersOnly | withData | reset | duplicate | missing | padded
  deriving BEq, Repr

-- Exercise the owned connection, including resets translated into synthetic
-- status trailers by the HTTP/2 client.
private def refusalPeer (listener : TCP.Socket.Server) (trial : RefusalCase) : IO Unit :=
  (do
    let socket ← listener.accept
    try
      let transport := H2.tcpTransportAsync socket
      let handler : H2.StreamHandler := fun id _ _ ended _ => do
        unless ended do return { finished := false }
        let status := Grpc.Status.resourceExhausted "full"
        if trial == .reset then
          (H2.sendFramesAsync transport #[H2.Frame.rstStream id 8]).block
          return { finished := false }
        if trial == .trailersOnly then return { headers := Grpc.Metadata.trailersOnly status }
        let fields := Grpc.Metadata.statusHeaders status
        let trailers := match trial with
          | .duplicate => fields ++ fields
          | .missing => #[]
          | .padded => #[⟨"grpc-status".toUTF8, "08".toUTF8⟩]
          | _ => fields
        let body := if trial == .withData then Grpc.Message.encodeId "refused".toUTF8 else ByteArray.empty
        return { headers := Grpc.Metadata.http200, body, trailers }
      H2.serveTransportAsync transport handler
    finally
      socket.close : Async Unit).block

open Hydra.Scheduler.Grpc in
private def checkRefusal : IO Unit := do
  let snapshot : Snapshot := ⟨"s", #[⟨"cpu", 1, 0⟩], #[]⟩
  for trial in [RefusalCase.trailers, .trailersOnly, .withData, .reset, .duplicate, .missing, .padded] do
    for submit in [@planRemoteBefore, @Upload.planBefore] do
      let listener ← TCP.Socket.Server.mk
      try
        listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
        listener.listen 8
        let .v4 address ← listener.getSockName | throw (IO.userError "expected IPv4")
        let server ← IO.asTask (prio := .dedicated) (refusalPeer listener trial)
        try
          let answer ← submit "127.0.0.1" address ((← IO.monoMsNow) + 5000) snapshot .default
          match trial, answer with
          | .trailers, .error (.status status) | .trailersOnly, .error (.status status) =>
            expect (status.code == .resourceExhausted) "canonical refusal changed code"
          | .withData, .error (.invalidReply _) | .reset, .error (.invalidReply _)
          | .duplicate, .error (.invalidReply _) | .missing, .error (.invalidReply _)
          | .padded, .error (.invalidReply _) => pure ()
          | _, _ => throw (IO.userError s!"wrong placement refusal for {repr trial}")
        finally
          IO.cancel server
      finally
        listener.close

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

-- An older caller sends UploadPosition. A budgeted caller adds field 3
-- at each cursor and still enforces its own decoder ceiling.
open Hydra.Scheduler.Grpc in
private def checkReadBudget (rpc : Rpc) (address : SocketAddressV4) (deadline : Nat)
    (token : String) (snapshot : Snapshot) (page : UploadOutputPage) (row : ByteArray) : IO Unit := do
  let hinted := fun (offset budget : Nat) =>
    hydra_scheduler_v1.UploadRead.encode ⟨token, toString offset, toString budget⟩
  let original := UploadPosition.encode ⟨token, "0"⟩
  let plain := hydra_scheduler_v1.UploadRead.encode ⟨token, "0", ""⟩
  expect (plain == original) "omitting the Read hint changed the request"
  for field in ["", "0", "01", "-1", "1.0", toString (Hydra.Scheduler.Envelope.nativeMaxBytes + 1),
      "99999999999999999999"] do
    refused rpc "Read" (Proto.Wire.encodeString original 3 field) .invalidArgument
  refused rpc "Read" (Proto.Wire.encodeString (hinted 0 10) 3 "20") .invalidArgument
  refused rpc "Read" (Proto.Wire.encodeVarint (Proto.Wire.encodeKey original 3 .varint) 1) .invalidArgument
  let first := UploadOutputPage.encode ⟨page.range, row⟩
  refused rpc "Read" (hinted 0 (first.size - 1)) .resourceExhausted
  let exact ← call rpc "Read" (hinted 0 first.size) (fun bytes => .ok bytes)
  expect (exact == first) "Read refused the exact one-row envelope"
  let high ← call rpc "Read" (hinted 0 Hydra.Scheduler.Envelope.nativeMaxBytes) (fun bytes => .ok bytes)
  expect (high == page.encode) "Read hint enlarged the server budget"
  let endRange := UploadAck.encode ⟨token, snapshot.id, "8", "8"⟩
  let last := UploadOutputPage.encode ⟨endRange, ByteArray.empty⟩
  refused rpc "Read" (hinted 8 (last.size - 1)) .resourceExhausted
  let endPage ← call rpc "Read" (hinted 8 last.size) (fun bytes => .ok bytes)
  expect (endPage == last) "wrong exact-end reply"
  let limit := page.encode.size - 1
  let limits ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked 1024 limit)
  let offsets ← IO.mkRef (#[] : Array String)
  let peer : Upload.Read.Call := fun method bytes => do
    let wire ← IO.ofExcept (hydra_scheduler_v1.UploadRead.decode bytes)
    expect (method == "Read" && wire.upload_id == token && wire.reply_bytes == toString limit &&
      bytes == wire.encode) "wrong request for bounded Read"
    offsets.modify (·.push wire.position)
    unaryPayloadBefore "127.0.0.1" address deadline limits Upload.service method bytes
  let .ok result ← Upload.Read.readPlan (Upload.Client.withReadBudget limits peer) token snapshot 8
    | throw (IO.userError "failed to reconstruct the retained plan under the smaller caller budget")
  expect ((← offsets.get) == #["0", "4"] && result == (← IO.ofExcept snapshot.plan))
    "bounded Reads did not advance by the returned rows"

private def check (lost : IO.Ref (Option ByteArray)) (other address : SocketAddressV4)
    (calls : IO.Ref Nat) : IO Unit := do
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
  let late ← call rpc "Append" (chunk 0 1).encode UploadAck.decode
  expect (late.position == "1") "late replay acknowledged the cursor instead of the original page"
  refused rpc "Finish" (close "7").encode .failedPrecondition
  -- Drop all response frames after the original handler published the result.
  let .error (.transport _) ← rpc "Finish" (close "8").encode
    | throw (IO.userError "expected a disconnect after Finish")
  let some original ← lost.get | throw (IO.userError "missing original Finish")
  let peer := Hydra.Scheduler.Grpc.unaryPayloadBefore "127.0.0.1" other deadline .default
    Hydra.Scheduler.Grpc.Upload.service
  refused peer "Finish" (close "8").encode .notFound
  refused peer "Read" (close "0").encode .notFound
  -- Identical input at an independent registration has its own handle.
  let secondOwner ← call peer "Begin" begin.encode UploadAck.decode
  expect (secondOwner.upload_id != token) "expected independent draws for the two registrations"
  let .ok () ← Hydra.Scheduler.Grpc.Upload.Client.sendPages peer .default secondOwner.upload_id snapshot
    | throw (IO.userError "second registration did not receive the same snapshot")
  let cleanup := UploadId.encode ⟨token⟩
  refused peer "Release" cleanup .notFound
  let replayed ← call rpc "Finish" (close "8").encode (fun bytes => .ok bytes)
  expect (replayed == original) "the same listener changed the retained Finish"
  let done ← IO.ofExcept (UploadAck.decode replayed)
  let recovered ← call rpc "Finish" (close "8").encode UploadAck.decode
  expect (done.total == "8" && recovered.total == done.total && (← calls.get) == 1)
    "the exact close did not retain one result"
  let page ← call rpc "Read" (close "0").encode UploadOutputPage.decode
  let head ← IO.ofExcept (Hydra.Scheduler.Grpc.decodeSelectionBatch snapshot page.selected)
  expect (head.size == 5) "first result page did not use its independent reply bound"
  -- A legacy Read carries no client reply limit. Even if the first row fits,
  -- the listener still sends its own five-row batch on the same cursor.
  let size := page.encode.size
  let some row := (Hydra.Scheduler.Grpc.Upload.Delivery.encodeRows ⟨snapshot.id, head⟩)[0]?
    | throw (IO.userError "missing first selection")
  expect ((UploadOutputPage.encode ⟨page.range, row⟩).size < size) "first row occupied the whole batch"
  let readAt := fun budget => do
    let limits ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked 1024 budget)
    Hydra.Scheduler.Grpc.unaryPayloadBefore "127.0.0.1" address deadline limits
      Hydra.Scheduler.Grpc.Upload.service "Read" (close "0").encode
  let .error (.invalidReply cause) ← readAt (size - 1)
    | throw (IO.userError "client accepted a batch one byte over its budget")
  expect (cause == "decompressed message too large") s!"unexpected Read refusal {cause}"
  let .ok same ← readAt size | throw (IO.userError "client refused its exact Read budget")
  expect (same == page.encode && (← calls.get) == 1) "retry changed the batch or reran the solver"
  checkReadBudget rpc address deadline token snapshot page row
  expect ((← calls.get) == 1) "Read budgets changed the retained solve"
  let page ← call rpc "Read" (close (toString head.size)).encode UploadOutputPage.decode
  let tail ← IO.ofExcept (Hydra.Scheduler.Grpc.decodeSelectionBatch snapshot page.selected)
  let reference ← IO.ofExcept (snapshot.plan)
  expect (decide (head ++ tail = reference.selected)) "positional response changed the full plan"
  discard <| call rpc "Release" cleanup UploadAck.decode
  refused rpc "Release" cleanup .notFound
  refused peer "Release" cleanup .notFound
  discard <| call peer "Release" (UploadId.encode ⟨secondOwner.upload_id⟩) UploadAck.decode
  refused rpc "Read" (close "0").encode .notFound
  refused rpc "Finish" (close "8").encode .notFound

  -- One refused Begin above consumed generation one. The original
  -- Release must not reach the same header admitted at generation two.
  let reopened ← call rpc "Begin" begin.encode UploadAck.decode
  expect (token.startsWith "0000000000000000" && reopened.upload_id.startsWith "0200000000000000" &&
    Hydra.Scheduler.Grpc.Upload.Client.tokenShape reopened.upload_id) "registration reused a generation"
  refused rpc "Release" cleanup .notFound
  refused rpc "Read" (close "0").encode .notFound
  refused rpc "Finish" (close "8").encode .notFound
  let fresh := {chunk 0 1 with upload_id := reopened.upload_id}
  let advanced ← call rpc "Append" fresh.encode UploadAck.decode
  expect (advanced.upload_id == reopened.upload_id && advanced.position == "1")
    "delayed cleanup reached the new upload"
  discard <| call rpc "Release" (UploadId.encode ⟨reopened.upload_id⟩) UploadAck.decode

  let deadline := (← IO.monoMsNow) + 20000
  let limits ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked
    Hydra.Scheduler.Grpc.maxRequestBytes (size - 1))
  let plan ← match ← Hydra.Scheduler.Grpc.Upload.planWithReadBudgetBefore
      "127.0.0.1" address deadline snapshot limits with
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
    (exercise : SocketAddressV4 → IO.Ref Nat → IO Unit)
    (decorate : Grpc.Server → Grpc.Server := id) (cut : Option (IO.Ref Bool) := none)
    (active : Nat := 1) (standalone := false)
    (observe : UInt32 → IO Unit := fun _ => pure ())
    (solve : Nat → Snapshot → IO (Except Grpc.Status Snapshot.Plan) :=
      fun _ => Hydra.Scheduler.Grpc.firstFitPlanner)
    (accepted : TCP.Socket.Client → IO Unit := fun _ => pure ())
    (record : UInt32 → Array Hpack.HeaderField → ByteArray → H2.StreamResponse → IO Unit :=
      fun _ _ _ _ => pure ())
    (limits : Hydra.Scheduler.Envelope.Limits := .default) : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let planner : Snapshot → IO (Except Grpc.Status Snapshot.Plan) := fun snapshot => do
      expect (decide (snapshot = expected)) "the planner received a different logical snapshot"
      let index ← calls.modifyGet fun n => (n, n + 1)
      solve index snapshot
  let base := Hydra.Scheduler.Grpc.nativeServer planner limits
  let next : H2.StreamHandler ← if standalone then
      pure (Hydra.Transport.Grpc.limitUnaryRequest limits.requestWireBytes
        (decorate base).handlerFor)
    else do
      let server ← Hydra.Scheduler.Grpc.Upload.register base
        { active, retainedBytes := 1024 * 1024 } limits planner
      pure (Hydra.Scheduler.Grpc.Upload.handler (decorate server) limits)
  let handler : H2.StreamHandler := fun stream headers body ended sent => do
    if ended then observe stream
    let reply ← next stream headers body ended sent
    if ended then record stream headers body reply
    return reply
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 8
    let .v4 address ← listener.getSockName | throw (IO.userError "expected IPv4")
    let flag ← match cut with
      | some flag => pure flag
      | none => IO.mkRef false
    let peer ← IO.asTask (prio := .dedicated) (serve listener handler flag accepted)
    try
      exercise address calls
    finally
      IO.cancel peer
  finally
    listener.close

-- The peer port identifies the socket only during this controlled loopback
-- run. The listener also records each accept, since stream one is reused.
open Hydra.Scheduler.Grpc in
private def checkChannelLifetime : IO Unit := do
  let input : Snapshot := ⟨"reconnect", #[], #[]⟩
  let peers ← IO.mkRef (#[] : Array SocketAddress)
  let visits ← IO.mkRef (#[] : Array (Nat × UInt32))
  let accepted := fun (socket : TCP.Socket.Client) => do
    let peer ← socket.getPeerName
    peers.modify (·.push peer)
  let observe := fun stream => do
    let n := (← peers.get).size
    visits.modify (·.push (n, stream))
  withServer input (standalone := true) (accepted := accepted) (observe := observe) fun address calls => do
    let sent ← IO.mkRef (#[] : Array SocketAddress)
    for index in [:2] do
      let socket ← TCP.Socket.Client.mk
      try
        let writes ← IO.mkRef (0 : Nat)
        let (localAddress, connection) ← (do
          socket.connect (.v4 address)
          let localAddress ← socket.getSockName
          let tcp := H2.tcpTransportAsync socket
          let connection ← H2.Client.connectTransportAsync { tcp with send := fun bytes => do
            writes.modify (· + 1)
            tcp.send bytes }
          return (localAddress, connection) : Async _).block
        sent.modify (·.push localAddress)
        let call := planOn ⟨connection, "127.0.0.1"⟩ input
        let submit := do
          let .ok result ← call | throw (IO.userError "valid Plan stream failed")
          expect (result == ⟨input.id, #[]⟩) "changed empty Plan reply"
        submit
        if index == 0 then submit
        else
          let state ← connection.state.get
          let refuse := do
            let count ← writes.get
            let .error (.transport cause) ← call | throw (IO.userError "accepted invalid stream")
            expect (cause.toString.contains "unused odd 31-bit" && (← writes.get) == count)
              "stream preflight emitted bytes or failed for the wrong reason"
          -- One already belongs to this connection. Zero and two are reserved.
          for stream in #[0, 1, 2, 0xffffffff] do
            connection.state.set { state with nextClientStreamId := stream }
            refuse
          connection.state.set { state with nextClientStreamId := 0x7fffffff }
          submit
          expect ((← connection.state.get).nextClientStreamId == 0x80000001) "unexpected stream advance"
          refuse
      finally socket.close
    let #[a, b] ← sent.get | throw (IO.userError "expected two connections")
    expect (a != b && (← peers.get) == #[a, b] && (← calls.get) == 4 &&
      (← visits.get) == #[(1, 1), (1, 3), (2, 1), (2, 0x7fffffff)])
      "caller sockets and accepted Plan stream history differ"

-- Distinguish two concurrently registered listeners on loopback. The server
-- observes the sockets on accept and the complete input and output at half-close.
open Hydra.Scheduler.Grpc in
private def checkPlanListeners : IO Unit := do
  let input : Snapshot := ⟨"same", #[], #[]⟩
  let frame := Grpc.Message.encodeId (encodeRequest input)
  let path := Grpc.Metadata.path "hydra.scheduler.v1.Scheduler" "Plan"
  let receipts ← IO.mkRef (#[] : Array (SocketAddress × SocketAddress × UInt32 × ByteArray))
  let listen := fun standalone (use : SocketAddressV4 → IO Unit) => do
    let endpoints ← IO.mkRef (none : Option (SocketAddress × SocketAddress))
    let accepted := fun (socket : TCP.Socket.Client) => do
      endpoints.set (some (← socket.getSockName, ← socket.getPeerName))
    let record := fun stream (headers : Array Hpack.HeaderField) data (reply : H2.StreamResponse) => do
      let some (server, client) ← endpoints.get | throw (IO.userError "missing accepted socket")
      let paths := headers.filterMap fun h => if h.name == path.name then some h.value else none
      expect (paths == #[path.value] && reply.finished) "unexpected Plan path or unfinished reply"
      let status := Grpc.Client.statusFromHeaders reply.headers reply.trailers
      if stream == 1 then
        expect (data == frame && status.code == .ok) "changed request or rejected Plan"
        let payload ← Hydra.Transport.Grpc.unaryBody "Plan" Grpc.Message.defaultMaxMsgSize
          { headers := reply.headers, trailers := reply.trailers, data := reply.body }
        receipts.modify (·.push (server, client, stream, payload))
      else
        expect (stream == 3 && data == frame ++ frame && status.code == .invalidArgument)
          "multi-message Plan reached a successful callback"
    withServer input (standalone := standalone) (accepted := accepted) (record := record)
        fun address calls => do
      use address
      expect ((← calls.get) == 1) "expected exactly one planner invocation per listener"
  let submit := fun (address : SocketAddressV4) => do
    let socket ← TCP.Socket.Client.mk
    try
      let connection ← (do
        socket.connect (.v4 address)
        H2.Client.connectTransportAsync (H2.tcpTransportAsync socket) : Async _).block
      let stream := (← connection.state.get).nextClientStreamId
      let .ok advice ← planOn ⟨connection, "127.0.0.1"⟩ input
        | throw (IO.userError "valid Plan request failed")
      expect (advice == ⟨input.id, #[]⟩) "unexpected advice"
      -- Send two whole gRPC messages on successive DATA frames of one stream.
      let headers := #[Grpc.Metadata.methodPost, Grpc.Metadata.schemeHttp,
        ⟨Grpc.Metadata.ascii ":authority", Grpc.Metadata.ascii "127.0.0.1"⟩,
        path, Grpc.Metadata.contentTypeGrpc, Grpc.Metadata.teTrailers]
      let refused ← (do
        let second ← H2.Client.startRequestAsync connection headers frame false
        H2.sendFramesAsync connection.transport #[H2.Frame.data second frame true]
        H2.Client.awaitUnaryAsync connection second : Async _).block
      let status := Grpc.Client.statusFromHeaders refused.headers refused.trailers
      expect (status.code == .invalidArgument && status.message == "expected one request message")
        "multi-message request did not fail at the cardinality check"
      return (← socket.getPeerName, ← socket.getSockName, stream)
    finally socket.close
  listen true fun plain => listen false fun uploads => do
    let first ← submit plain
    let second ← submit uploads
    let #[(a, x, i, p), (b, y, j, q)] ← receipts.get | throw (IO.userError "missing Plan callback")
    expect (a != b && i == 1 && i == j && p == q &&
      (a, x, i) == first && (b, y, j) == second && (a, x, i) != second)
      "equal replies on separate listeners lost their socket identity"

-- Submit identical bytes on separate connections and on two streams of one channel.
-- Preserve both handler results before substituting a stale reply.
open Hydra.Scheduler.Grpc in
private def checkRepeatedPlan : IO Unit := do
  let s : Snapshot := ⟨"same", #[⟨"cpu", 1, 0⟩], #[⟨"job", .realization, #[⟨"slot", "A", #[1]⟩]⟩]⟩
  let both := [false, true]
  for (reuse, standalone, replay) in both.product (both.product both) do
    let streams ← IO.mkRef (#[] : Array UInt32)
    let replies ← IO.mkRef (#[] : Array ByteArray)
    let wrap := fun (method : _root_.Grpc.ServiceMethod) => Id.run do
      if method.method != "Plan" then return method
      let .clientStream handle := method.handler | return method
      return { method with handler := .clientStream fun messages => do
        expect (messages == #[encodeRequest s]) "repeated Plan changed its request"
        let (payload, status) ← handle messages
        expect (status.code == .ok) "repeated Plan handler failed"
        replies.modify (·.push payload)
        if replay then
          let some first := (← replies.get)[0]? | throw (IO.userError "missing first Plan result")
          return (first, status)
        return (payload, status) }
    withServer s (decorate := fun server => { server with methods := server.methods.map wrap })
        (standalone := standalone) (observe := fun stream => streams.modify (·.push stream))
        (solve := fun index input =>
          if index == 0 then firstFitPlanner input else pure (.ok ⟨input.id, #[]⟩)) fun address calls => do
      let twice (submit : IO (Except CallError Snapshot.Plan)) := do
        let .ok first ← submit | throw (IO.userError "first Plan failed")
        let .ok second ← submit | throw (IO.userError "second Plan failed")
        return (first, second)
      let (first, second) ← if reuse then do
          let socket ← TCP.Socket.Client.mk
          try
            let connection ← (do
              socket.connect (.v4 address)
              H2.Client.connectTransportAsync (H2.tcpTransportAsync socket) : Async _).block
            let expected ← IO.mkRef (#[] : Array UInt32)
            let answers ← twice do
              let stream := (← connection.state.get).nextClientStreamId
              expected.modify (·.push stream)
              planOn ⟨connection, "127.0.0.1"⟩ s
            expect ((← expected.get) == #[1, 3] && (← streams.get) == (← expected.get))
              "reused Plan did not reach the expected streams"
            pure answers
          finally
            socket.close
        else do
          let answers ← twice (planRemote "127.0.0.1" address 10000 s)
          expect ((← streams.get) == #[1, 1]) "fresh connections should each use stream one"
          pure answers
      let #[a, b] ← replies.get | throw (IO.userError "expected two Plan replies")
      let expected ← IO.ofExcept s.plan
      let empty : Snapshot.Plan := ⟨s.id, #[]⟩
      let rows := fun payload => do
        let body ← IO.ofExcept (hydra_scheduler_v1.PlanReply.decode payload)
        IO.ofExcept (decodeSelectionBatch s body.selected)
      expect ((← calls.get) == 2 && (← rows a) == expected.selected && (← rows b).isEmpty)
        "the repeated Plan handlers did not return one selection then zero"
      expect (first == expected && second == (if replay then expected else empty))
        "wrong repeated Plan attribution"

-- Each unary call opens a socket. Close only the connection carrying the first
-- successful Finish, then retry explicitly against each registered table.
private def checkReconnect : IO Unit := do
  let lost ← IO.mkRef (none : Option ByteArray)
  let drop ← IO.mkRef false
  let wrap := fun (method : Grpc.ServiceMethod) => Id.run do
    if method.method != "Finish" then return method
    let .clientStream handle := method.handler | return method
    return { method with handler := .clientStream fun messages => do
      let reply ← handle messages
      if reply.2.code == .ok && (← lost.get).isNone then
        lost.set (some reply.1)
        drop.set true
      return reply }
  withServer fixtureSnapshot fun other unused => do
    withServer fixtureSnapshot (check lost other) (fun s => { s with methods := s.methods.map wrap }) (some drop)
    expect ((← unused.get) == 0) "a replacement listener solved an unknown upload"

-- Keep the real tables independent. Translate the second listener's handle
-- only at the test boundary to simulate a collision without changing draw.
-- Vary either the planner or the order of offers on the second listener.
open Hydra.Scheduler.Grpc in
private def checkRetryRoute (reorder : Bool) : IO Unit := do
  let a : Snapshot.Alternative := ⟨"a", "A", #[1]⟩
  let b : Snapshot.Alternative := ⟨"b", "B", #[1]⟩
  let input : Snapshot := ⟨"equal", #[⟨"cpu", 1, 0⟩], #[⟨"j", .evaluation, #[a, b]⟩]⟩
  let expected ← IO.ofExcept input.plan
  let other : Snapshot.Plan := ⟨input.id, #[⟨"j", .evaluation, b⟩]⟩
  expect (expected != other) "fixture needs two different feasible answers"
  let handles ← IO.mkRef (none : Option (String × String))
  let translate := fun (method : _root_.Grpc.ServiceMethod) => Id.run do
    if method.method != "Finish" && method.method != "Read" then return method
    let .clientStream handle := method.handler | return method
    return { method with handler := .clientStream fun messages => do
      let some (visible, actual) ← handles.get | throw (IO.userError "missing test handles")
      let #[bytes] := messages | throw (IO.userError "expected one position")
      let pos ← IO.ofExcept (UploadPosition.decode bytes)
      expect (pos.upload_id == visible) "wrong visible handle"
      let (body, status) ← handle #[{ pos with upload_id := actual }.encode]
      expect (status.code == .ok) "second listener lost its upload"
      let rewrite := fun raw => do
        let ack ← IO.ofExcept (UploadAck.decode raw)
        expect (ack.upload_id == actual) "wrong underlying handle"
        return { ack with upload_id := visible }.encode
      if method.method == "Finish" then return (← rewrite body, status)
      let page ← IO.ofExcept (UploadOutputPage.decode body)
      return ({ page with range := ← rewrite page.range }.encode, status) }
  let drop ← IO.mkRef false
  let finishes ← IO.mkRef (#[] : Array (ByteArray × ByteArray))
  let methods ← IO.mkRef (#[] : Array String)
  let interrupt := fun (method : _root_.Grpc.ServiceMethod) => Id.run do
    let .clientStream handle := method.handler | return method
    return { method with handler := .clientStream fun messages => do
      methods.modify (·.push method.method)
      let reply ← handle messages
      if method.method == "Finish" then
        let #[bytes] := messages | throw (IO.userError "expected one Finish")
        expect (reply.2.code == .ok) "Finish did not publish or replay"
        finishes.modify (·.push (bytes, reply.1))
        if (← finishes.get).size == 1 then drop.set true
      return reply }
  let secondInput := if reorder then { input with requests := #[⟨"j", .evaluation, #[b, a]⟩] } else input
  if reorder then
    expect ((Upload.Client.header secondInput).encode == (Upload.Client.header input).encode &&
      (← IO.ofExcept secondInput.plan) == other) "reordering must change first fit under the same header"
  withServer secondInput (decorate := fun s => { s with methods := s.methods.map translate })
      (solve := fun _ => if reorder then firstFitPlanner else fun _ => pure (.ok other))
      fun replacement count => do
    let deadline := (← IO.monoMsNow) + 15000
    let rpc := fun addr => unaryPayloadBefore "127.0.0.1" addr deadline .default Upload.service
    let peer := rpc replacement
    let opened ← call peer "Begin" (Upload.Client.header secondInput).encode UploadAck.decode
    let .ok () ← Upload.Client.sendPages peer .default opened.upload_id secondInput
      | throw (IO.userError "second listener did not accept the snapshot")
    withServer input (decorate := fun s => { s with methods := s.methods.map interrupt })
        (cut := some drop) fun original solves => do
      let .ok plan ← Upload.planWithFinishRetryBefore "127.0.0.1" original deadline input
        | throw (IO.userError "lost Finish did not recover")
      let #[first, second] ← finishes.get | throw (IO.userError "expected two Finish attempts")
      expect (plan == expected && first == second && (← solves.get) == 1 && (← count.get) == 0 &&
        (← methods.get) == #["Begin", "Append", "Finish", "Finish", "Read", "Release"])
        "the retry changed the request, response, listener, call sequence or result"
      let pos ← IO.ofExcept (UploadPosition.decode first.1)
      refused (rpc original) "Read" (UploadPosition.encode ⟨pos.upload_id, "0"⟩) .notFound
      handles.set (some (pos.upload_id, opened.upload_id))
      let remote ← call peer "Finish" first.1 (fun bytes => .ok bytes)
      expect (remote == first.2) "expected identical Finish responses on both routes"
      let ack ← IO.ofExcept (UploadAck.decode remote)
      let .ok extent := Upload.Client.finishExtent ack pos.upload_id input
        | throw (IO.userError "matching Finish was rejected")
      let .ok mistaken ← Upload.Read.readPlan peer pos.upload_id input extent
        | throw (IO.userError "second listener did not return its feasible plan")
      expect (mistaken == other && mistaken != plan && (← count.get) == 1 &&
        @decide _ (acceptedOutsideFirstFit input mistaken))
        "equal receipts failed to distinguish the two service histories"
      discard <| call peer "Release" (UploadId.encode ⟨opened.upload_id⟩) UploadAck.decode

-- A second Finish cut ends the retry. Neither a Read cut nor a Finish
-- refusal gets another invocation. All three outcomes still attempt Release.
open Hydra.Scheduler.Grpc in
private def checkRetryStops : IO Unit := do
  let input : Snapshot := ⟨"stop", #[⟨"cpu", 1, 0⟩],
    #[⟨"j", .evaluation, #[⟨"a", "A", #[1]⟩]⟩]⟩
  for phase in ["Finish", "Read", "refusal"] do
    let drop ← IO.mkRef false
    let methods ← IO.mkRef (#[] : Array String)
    let wrap := fun (method : _root_.Grpc.ServiceMethod) => Id.run do
      let .clientStream handle := method.handler | return method
      return { method with handler := .clientStream fun messages => do
        methods.modify (·.push method.method)
        let reply ← handle messages
        if method.method == phase then drop.set true
        return reply }
    let solve := fun (_ : Nat) snapshot =>
      if phase == "refusal" then pure (.error (.resourceExhausted "busy")) else firstFitPlanner snapshot
    withServer input (decorate := fun s => { s with methods := s.methods.map wrap })
        (cut := some drop) (solve := solve) fun address solves => do
      let answer ← Upload.planWithFinishRetryBefore "127.0.0.1" address ((← IO.monoMsNow) + 5000) input
      let extra := if phase == "refusal" then #[] else #[phase]
      expect ((← methods.get) == #["Begin", "Append", "Finish"] ++ extra ++ #["Release"] &&
        (← solves.get) == 1) s!"wrong retry sequence at {phase}"
      match phase, answer with
      | "refusal", .error (.status status) => expect (status.code == .resourceExhausted) "wrong refusal"
      | "Finish", .error (.transport _) | "Read", .error (.transport _) => pure ()
      | _, _ => throw (IO.userError s!"wrong retry result at {phase}")

-- Lose the first cleanup before or after its table edit. Both clients
-- see a transport error at Release. Keep a second live allocation with
-- the same header to distinguish per-handle cleanup from a table reset.
open Hydra.Scheduler.Grpc in
private def checkCleanupCut : IO Unit := do
  let input : Snapshot := ⟨"cleanup", #[⟨"cpu", 1, 0⟩],
    #[⟨"build", .realization, #[⟨"slot", "A", #[1]⟩]⟩]⟩
  let expected ← IO.ofExcept input.plan
  let header := (Upload.Client.header input).encode
  for delivered in [false, true] do
    let drop ← IO.mkRef false
    let intercepted ← IO.mkRef false
    let wrap := fun (method : _root_.Grpc.ServiceMethod) => Id.run do
      if method.method != "Release" then return method
      let .clientStream handle := method.handler | return method
      return { method with handler := .clientStream fun messages => do
        if ← intercepted.get then return ← handle messages
        intercepted.set true
        let reply ← if delivered then handle messages else pure (ByteArray.empty, .ok)
        expect (reply.2.code == .ok) "cleanup did not commit"
        drop.set true
        return reply }
    withServer input (active := 2) (cut := some drop)
        (decorate := fun s => { s with methods := s.methods.map wrap }) fun address solves => do
      let deadline := (← IO.monoMsNow) + 10000
      let rpc := fun d => unaryPayloadBefore "127.0.0.1" address d .default Upload.service
      let sibling ← call (rpc deadline) "Begin" header UploadAck.decode
      let issued ← IO.mkRef (none : Option String)
      let peer : Upload.Client.Endpoint := fun d method bytes => do
        let result ← rpc d method bytes
        if method == "Begin" then
          let .ok body := result | throw (IO.userError "failed second Begin")
          issued.set (some (← IO.ofExcept (UploadAck.decode body)).upload_id)
        if method == "Release" then
          let .error (.transport _) := result | throw (IO.userError "missing Release disconnect")
          expect ((← issued.get) == some (← IO.ofExcept (UploadId.decode bytes)).upload_id)
            "cleanup used a different handle"
        return result
      let .ok answer ← Upload.Client.run peer deadline input .default
        | throw (IO.userError "cleanup cut hid an accepted answer")
      let some token ← issued.get | throw (IO.userError "missing second handle")
      expect (token != sibling.upload_id && (← intercepted.get) && answer == expected &&
        expected.selected.size == 1 && (← solves.get) == 1) "cleanup changed the solved plan"
      let read := UploadPosition.encode ⟨token, "0"⟩
      let retry := UploadId.encode ⟨token⟩
      let send := rpc deadline
      unless delivered do
        let page ← call send "Read" read UploadOutputPage.decode
        expect ((← IO.ofExcept (decodeSelectionBatch input page.selected)) == expected.selected)
          "an undelivered Release lost the retained answer"
        refused send "Begin" header .resourceExhausted
        discard <| call send "Release" retry UploadAck.decode

      -- Complete the other handle before retrying the erased one. Avoid a
      -- new Begin until after the refusals to exclude identifier reuse.
      let batch := UploadInputPage.encode ⟨sibling.upload_id, "0",
        encodeRequestBatch input.resources input.requests⟩
      discard <| call send "Append" batch UploadAck.decode
      let close := UploadPosition.encode ⟨sibling.upload_id, "1"⟩
      let finished ← call send "Finish" close UploadAck.decode
      refused send "Read" read .notFound
      for extent in ["1", "01"] do
        refused send "Finish" (UploadPosition.encode ⟨token, extent⟩) .notFound
      refused send "Release" retry .notFound
      let replay ← call send "Finish" close UploadAck.decode
      expect (finished.upload_id == sibling.upload_id && finished.total == "1" &&
        finished.encode == replay.encode && (← solves.get) == 2)
        "a stale retry changed the sibling answer or invoked the planner"
      let page ← call send "Read" (UploadPosition.encode ⟨sibling.upload_id, "0"⟩) UploadOutputPage.decode
      expect ((← IO.ofExcept (decodeSelectionBatch input page.selected)) == expected.selected)
        "stale cleanup lost the sibling's retained output"
      let fresh ← call send "Begin" header UploadAck.decode
      for live in [sibling, fresh] do
        discard <| call send "Release" (UploadId.encode ⟨live.upload_id⟩) UploadAck.decode

-- Empty advice makes the genuine Finish and Release payloads identical.
-- Lose the publishing Finish response, then vary only the cleanup cut.
open Hydra.Scheduler.Grpc in
private def checkRetryCleanup : IO Unit := do
  let input : Snapshot := ⟨"empty", #[⟨"cpu", 1, 1⟩],
    #[⟨"job", .evaluation, #[⟨"slot", "A", #[1]⟩]⟩]⟩
  let expected ← IO.ofExcept input.plan
  expect expected.selected.isEmpty "cleanup control requires an empty solve"
  for (dispatch, deliver) in [(false, false), (true, false), (true, true)] do
    let drop ← IO.mkRef false
    let attempts ← IO.mkRef (#[] : Array String)
    let finishes ← IO.mkRef (#[] : Array (ByteArray × ByteArray))
    let cleanup ← IO.mkRef (none : Option ByteArray)
    let wrap := fun (method : _root_.Grpc.ServiceMethod) => Id.run do
      let .clientStream handle := method.handler | return method
      return { method with handler := .clientStream fun messages => do
        let #[request] := messages | throw (IO.userError "expected one request")
        let index ← attempts.modifyGet fun seen => (seen.size, seen.push method.method)
        if index ≥ 5 then return ← handle messages
        if method.method == "Release" then
          let some (wire, _) := (← finishes.get)[1]? | throw (IO.userError "no retried Finish")
          let pos ← IO.ofExcept (UploadPosition.decode wire)
          expect (request == (UploadId.mk pos.upload_id).encode) "wrong cleanup token"
          unless dispatch do
            drop.set true
            return (ByteArray.empty, .ok)
        let reply ← handle messages
        expect (reply.2.code == .ok) "registered upload call failed"
        if method.method == "Finish" then
          finishes.modify (·.push (request, reply.1))
          if index == 2 then drop.set true
        if method.method == "Release" then
          cleanup.set (some reply.1)
          unless deliver do drop.set true
        return reply }
    withServer input (decorate := fun s => {s with methods := s.methods.map wrap})
        (cut := some drop) fun address solves => do
      let deadline := (← IO.monoMsNow) + 15000
      let .ok plan ← Upload.planWithFinishRetryBefore "127.0.0.1" address deadline input
        | throw (IO.userError "cleanup cut hid empty advice")
      let #[first, second] ← finishes.get | throw (IO.userError "expected two Finish attempts")
      expect (plan == expected && first == second && (← solves.get) == 1 &&
        (← attempts.get) == #["Begin", "Append", "Finish", "Finish", "Release"])
        "unexpected calls or plan after a lost empty Finish"
      expect ((← cleanup.get) == if dispatch then some second.2 else none)
        "unexpected Release dispatch or changed acknowledgment"
      let rpc := unaryPayloadBefore "127.0.0.1" address deadline .default Upload.service
      let token := (← IO.ofExcept (UploadPosition.decode second.1)).upload_id
      let release := (UploadId.mk token).encode
      unless dispatch do
        let retained ← call rpc "Finish" first.1 (fun bytes => .ok bytes)
        let erased ← call rpc "Release" release (fun bytes => .ok bytes)
        expect (retained == first.2 && erased == retained) "undispatched cleanup erased the result"
      refused rpc "Finish" first.1 .notFound
      refused rpc "Release" release .notFound
      expect ((← solves.get) == 1) "cleanup or replay reran the planner"

private inductive FinishCase
  | empty | extension | missing | padded | duplicate | falseZero
  deriving BEq, Repr

-- Keep the native request, status, framing and trailer paths. Change only
-- the successful Finish payload after the registered handler has answered.
open Hydra.Scheduler.Grpc in
private def checkFinishFields : IO Unit := do
  for trial in [FinishCase.empty, .extension, .missing, .padded, .duplicate, .falseZero] do
    let input : Snapshot := ⟨"count", #[⟨"cpu", 1, if trial == .empty then 1 else 0⟩],
      #[⟨"build", .realization, #[⟨"slot", "A", #[1]⟩]⟩]⟩
    let expected ← IO.ofExcept input.plan
    let methods ← IO.mkRef (#[] : Array String)
    let wrap := fun (method : _root_.Grpc.ServiceMethod) => Id.run do
      let .clientStream handle := method.handler | return method
      return { method with handler := .clientStream fun messages => do
        methods.modify (·.push method.method)
        let (payload, status) ← handle messages
        if method.method != "Finish" then return (payload, status)
        let wire ← IO.ofExcept (UploadAck.decode payload)
        expect (status.code == .ok && wire.total == (if trial == .empty then "0" else "1"))
          "wrong original Finish count"
        let delivered := match trial with
          | .empty => payload
          | .extension => Proto.Wire.encodeBytes payload 7 "future".toUTF8
          | .missing => { wire with total := "" }.encode
          | .padded => { wire with total := "01" }.encode
          | .duplicate => Proto.Wire.encodeBytes payload 4 wire.total.toUTF8
          | .falseZero => { wire with total := "0" }.encode
        return (delivered, status) }
    withServer input (decorate := fun s => { s with methods := s.methods.map wrap }) fun address solves => do
      let answer ← Upload.planBefore "127.0.0.1" address ((← IO.monoMsNow) + 5000) input
      let trace := if trial == .extension then #["Begin", "Append", "Finish", "Read", "Release"]
        else #["Begin", "Append", "Finish", "Release"]
      expect ((← solves.get) == 1 && (← methods.get) == trace) s!"wrong method trace for {repr trial}"
      match trial, answer with
      | .empty, .ok plan | .extension, .ok plan =>
        expect (plan == expected) "well-formed count changed the plan"
      | .falseZero, .ok plan =>
        expect (expected.selected.size == 1 && plan == ⟨input.id, #[]⟩) "wrong explicit zero result"
      | .missing, .error (.invalidReply _) | .padded, .error (.invalidReply _)
      | .duplicate, .error (.invalidReply _) => pure ()
      | _, _ => throw (IO.userError s!"wrong Finish classification for {repr trial}")

open Hydra.Scheduler.Grpc in
private def checkFinishBudget : IO Unit := do
  let snapshot : Snapshot := ⟨"s", #[⟨"cpu", 1, 0⟩], #[]⟩
  let header := Upload.Client.header snapshot
  expect (header.encode.size ≤ 36) "tiny budget must admit the Begin header"
  -- Bypass the client's preflight. At 69 bytes a two-digit count fails,
  -- but an empty upload can still claim the only slot on the same server.
  for budget in [36, 69] do
    let limits ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked budget 2048)
    let server ← Upload.register (nativeServer firstFitPlanner limits)
      { active := 1, retainedBytes := 65536 } limits firstFitPlanner
    let input := if budget == 36 then header else { header with request_count := "10" }
    let (body, refused) ← invokeUpload server "Begin" input.encode
    expect (body.isEmpty && refused.code == .resourceExhausted &&
      refused.message == "scheduler upload Finish is too large")
      "Begin did not reject the oversized Finish request"
    if budget == 69 then
      let (_, accepted) ← invokeUpload server "Begin" header.encode
      expect (accepted.code == .ok) "refused Finish budget consumed the only upload slot"
  withServer snapshot fun address calls => do
    let submit : Nat → IO (Except CallError Snapshot.Plan) := fun budget => do
      let limits ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked budget 2048)
      Upload.planBefore "127.0.0.1" address ((← IO.monoMsNow) + 5000) snapshot limits
    let .error (.invalidRequest "placement upload Finish exceeds the request limit") ← submit 68
      | throw (IO.userError "client did not reject oversized Finish locally")
    let .ok answer ← submit 69 | throw (IO.userError "exact Finish budget failed")
    expect (answer == ⟨snapshot.id, #[]⟩ && (← calls.get) == 1)
      "exact Finish budget did not deliver a single empty plan"

-- One late request fits the transport budget. Its plan can be valid for
-- the parent even though running first fit over the whole parent differs.
open Hydra.Scheduler.Grpc in
private def checkWindow : IO Unit := do
  let a : Snapshot.Request := ⟨"a", .evaluation, #[⟨"slot", "A", #[1]⟩]⟩
  let b : Snapshot.Request := ⟨"b", .realization, #[⟨"slot", "B", #[1]⟩]⟩
  let parent : Snapshot := ⟨"parent", #[⟨"cpu", 1, 0⟩], #[a, b]⟩
  let id := parent.id ++ "/remote-window"
  let expected := { parent with id, requests := #[b] }
  let budget := (encodeRequest expected).size
  let window ← IO.ofExcept <| selectWindow parent id (some a.id) budget
  let limits ← IO.ofExcept <| Hydra.Scheduler.Envelope.Limits.checked budget 2048
  withServer expected fun address calls => do
    let plan := planWindowBefore "127.0.0.1" address ((← IO.monoMsNow) + 5000) limits parent.id
    let answer ← IO.ofExcept (← plan window.snapshot)
    IO.ofExcept (parent.validate answer)
    expect (answer.snapshotId == parent.id && answer.selected.map (·.requestId) == #[b.id] &&
      answer != (← IO.ofExcept parent.plan)) "window reply lost its parent or selected the unsent request"
    let busy := { parent with resources := #[⟨"cpu", 1, 1⟩] }
    expect (busy.validate answer matches .error _) "the restored ID hid a change in held capacity"
    let empty ← IO.ofExcept (← plan { expected with requests := #[] })
    expect (empty == ⟨parent.id, #[]⟩ && (← calls.get) == 1) "empty window invoked the planner"

-- Each request has the same encoded width. Only the decimal offset grows.
open Hydra.Scheduler.Grpc in
private def checkAppendBudget : IO Unit := do
  let requests := (Array.range 11).map fun i =>
    (⟨toString (i + 10), .realization, #[⟨"x", "worker", #[1]⟩]⟩ : Snapshot.Request)
  let s : Snapshot := ⟨"s", #[⟨"cpu", 11, 0⟩], requests⟩
  let token := String.ofList (List.replicate Upload.Client.tokenBytes 'a')
  let some first := requests[0]? | throw (IO.userError "missing first input row")
  let bytes := encodeRequestEntry s.resources first
  let size := fun offset => (UploadInputPage.encode ⟨token, offset, bytes⟩).size
  expect (size "9" + 1 == size "10") "expected one more byte at offset 10"
  for budget in [size "9", size "10"] do
    let methods ← IO.mkRef (#[] : Array String)
    let wrap := fun (method : _root_.Grpc.ServiceMethod) => Id.run do
      let .clientStream handle := method.handler | return method
      return { method with handler := .clientStream fun messages => do
        methods.modify (·.push method.method)
        handle messages }
    withServer s (decorate := fun server => { server with methods := server.methods.map wrap }) fun address calls => do
      let limits ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked budget 2048)
      let answer ← Upload.planBefore "127.0.0.1" address ((← IO.monoMsNow) + 10000) s limits
      let prefixCalls := #["Begin"] ++ Array.replicate 10 "Append"
      if budget == size "9" then
        let .error (.invalidRequest "one complete placement request exceeds the upload page envelope") := answer
          | throw (IO.userError "expected a packing refusal at offset 10")
        expect ((← calls.get) == 0 && (← methods.get) == prefixCalls ++ #["Release"])
          "packing refusal changed the acknowledged prefix or skipped cleanup"
      else
        let .ok plan := answer | throw (IO.userError "exact offset 10 budget failed")
        expect ((← calls.get) == 1 && plan == (← IO.ofExcept s.plan) &&
          (← methods.get) == prefixCalls ++ #["Append", "Finish", "Read", "Release"])
          "exact offset 10 budget changed the plan or method order"

-- Two registrations receive the same header and first row. Stop each
-- first Finish before the registered method, after both Appends. The
-- transport closes that connection without delivering a response.
open Hydra.Scheduler.Grpc in
private def checkPageConnections : IO Unit := do
  let a : Snapshot.Alternative := ⟨"a", "A", #[1]⟩
  let b : Snapshot.Alternative := ⟨"b", "B", #[1]⟩
  let first : Snapshot.Request := ⟨"first", .evaluation, #[a]⟩
  let make := fun options => (⟨"shared", #[⟨"cpu", 2, 0⟩],
    #[first, ⟨"second", .realization, options⟩]⟩ : Snapshot)
  let left := make #[a, b]
  let right := make #[b, a]
  let second := fun (s : Snapshot) => encodeRequestEntry s.resources (s.requests[1]?.getD first)
  let header := (Upload.Client.header left).encode
  let bytes := encodeRequestEntry left.resources first
  let token := String.ofList (List.replicate Upload.Client.tokenBytes 'a')
  let budget := (UploadInputPage.encode ⟨token, "1", second left⟩).size
  let limits ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked budget 2048)
  expect (header == (Upload.Client.header right).encode && second left != second right &&
    @decide _ (acceptedOutsideFirstFit left (← IO.ofExcept right.plan)))
    "expected interchangeable headers and a feasible but different second plan"
  let listen := fun (input : Snapshot) (use : SocketAddressV4 → IO Unit → IO Unit) => do
    let cut ← IO.mkRef false
    let sockets ← IO.mkRef (#[] : Array (SocketAddress × SocketAddress))
    let attempts ← IO.mkRef (#[] : Array (Nat × String × ByteArray))
    let streams ← IO.mkRef (#[] : Array UInt32)
    let issued ← IO.mkRef (none : Option String)
    let accepted := fun (socket : TCP.Socket.Client) => do
      let pair := (← socket.getSockName, ← socket.getPeerName)
      sockets.modify (·.push pair)
    let wrap := fun (method : _root_.Grpc.ServiceMethod) => Id.run do
      let .clientStream handle := method.handler | return method
      return { method with handler := .clientStream fun messages => do
        let #[raw] := messages | throw (IO.userError "expected one page message")
        let index := (← sockets.get).size
        attempts.modify (·.push (index, method.method, raw))
        if index == 4 && method.method == "Finish" then
          cut.set true
          return (ByteArray.empty, .ok)
        let reply ← handle messages
        expect (reply.2.code == .ok) "registered upload method failed"
        if method.method == "Begin" then
          issued.set (some (← IO.ofExcept (UploadAck.decode reply.1)).upload_id)
        return reply }
    withServer input (accepted := accepted) (cut := some cut)
        (observe := fun stream => streams.modify (·.push stream))
        (decorate := fun s => { s with methods := s.methods.map wrap }) fun address solves => use address do
      let result ← Upload.planWithFinishRetryBefore "127.0.0.1" address ((← IO.monoMsNow) + 15000) input limits
      let .ok plan := result | throw (IO.userError "failed to reconnect after the second page")
      let some id ← issued.get | throw (IO.userError "missing registered Begin")
      let finish := UploadPosition.encode ⟨id, "2"⟩
      let history ← attempts.get
      expect (history == #[(1, "Begin", header), (2, "Append", UploadInputPage.encode ⟨id, "0", bytes⟩),
        (3, "Append", UploadInputPage.encode ⟨id, "1", second input⟩), (4, "Finish", finish),
        (5, "Finish", finish), (6, "Read", UploadPosition.encode ⟨id, "0"⟩),
        (7, "Release", UploadId.encode ⟨id⟩)]) "crossed page or Finish request"
      let peers ← sockets.get
      expect (peers.size == 7 && peers.all (·.1 == .v4 address) &&
        (← streams.get) == Array.replicate 7 1 && (← solves.get) == 1 &&
        plan == (← IO.ofExcept input.plan)) "wrong listener history, plan or solve count"
  listen left fun addr submit => listen right fun other next => do
    expect (addr != other) "expected independent listeners"
    submit
    next

private def checkConfiguredPlanner : IO Unit := do
  -- (a) A snapshot between defaultBytes (256 KiB) and requestBytes succeeds on a unary-only server.
  let baseReqs := largePlacement.1.requests
  let bigSnap : Snapshot := ⟨"configured-planner", #[⟨"cpu", 6144, 2⟩, ⟨"io", 9, 2⟩],
    baseReqs ++ baseReqs.map (fun r => { r with id := r.id ++ "a" }) ++
      baseReqs.map (fun r => { r with id := r.id ++ "b" })⟩
  let bigPlan ← IO.ofExcept bigSnap.plan
  let bigEncoded := Hydra.Scheduler.Grpc.encodeRequest bigSnap
  expect (bigEncoded.size > Hydra.Scheduler.Envelope.defaultBytes && bigEncoded.size ≤ 1024 * 1024)
    s!"expected configured-planner snapshot between 256 KiB and 1 MiB, got {bigEncoded.size}"
  let unaryLimits ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked (1024 * 1024) (1024 * 1024))
  let plannerSnap : Snapshot := bigSnap
  withServer (standalone := true) (limits := unaryLimits) plannerSnap fun addr calls => do
    let lookups ← IO.mkRef 0
    let resolve : Hydra.Transport.Grpc.AddressResolver := fun _ _ => do
      lookups.modify (· + 1)
      return #[.v4 addr]
    let remote : Hydra.Scheduler.RemotePlanner :=
      { host := "planner.test", port := addr.port.toNat, limits := unaryLimits, timeoutMs := 15000 }
    let adviser ← Hydra.Scheduler.Grpc.Upload.configuredPlanner remote resolve
    let plan ← IO.ofExcept (← adviser plannerSnap)
    expect (decide (plan = bigPlan) && (← calls.get) == 1 && (← lookups.get) == 1)
      "configuredPlanner failed to keep a >256KiB <=requestBytes snapshot on unary Plan"
  -- (b) Oversized snapshot falls back to session-pinned upload: DNS resolves once even when rotating.
  let small := bigSnap
  let uploadLimit := bigEncoded.size - 1
  expect (Hydra.Scheduler.Grpc.Upload.Client.finishBytes small.requests.size ≤ uploadLimit)
    "expected Finish to fit within uploadLimit"
  let uploadLimits ← IO.ofExcept (Hydra.Scheduler.Envelope.Limits.checked uploadLimit (1024 * 1024))
  let rawA := Hydra.Scheduler.Grpc.nativeServer (Hydra.Scheduler.Grpc.firstFitPlanner) uploadLimits
  let srvA ← Hydra.Scheduler.Grpc.Upload.register rawA { active := 2, retainedBytes := 1024 * 1024 }
    uploadLimits (fun s => do
      expect (decide (s = small)) "unexpected snapshot on A"
      Hydra.Scheduler.Grpc.firstFitPlanner s)
  let callsB ← IO.mkRef 0
  let rawB := Hydra.Scheduler.Grpc.nativeServer (Hydra.Scheduler.Grpc.firstFitPlanner) uploadLimits
  let srvB ← Hydra.Scheduler.Grpc.Upload.register rawB { active := 2, retainedBytes := 1024 * 1024 }
    uploadLimits (fun _ => do
      callsB.modify (· + 1)
      throw (IO.userError "upload split to backend B"))
  let listenSrv := fun srv (k : SocketAddressV4 → IO Unit) => do
    let listener ← TCP.Socket.Server.mk
    try
      listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
      listener.listen 8
      let .v4 addr ← listener.getSockName | throw (IO.userError "expected IPv4")
      let flag ← IO.mkRef false
      let peer ← IO.asTask (prio := .dedicated)
        (serve listener (Hydra.Scheduler.Grpc.Upload.handler srv uploadLimits) flag (fun _ => pure ()))
      try k addr finally IO.cancel peer
    finally listener.close
  listenSrv srvA fun addrA => listenSrv srvB fun addrB => do
    let lookups ← IO.mkRef 0
    let resolve : Hydra.Transport.Grpc.AddressResolver := fun _ _ => do
      let n ← lookups.modifyGet fun k => (k, k + 1)
      return #[.v4 (if n == 0 then addrA else addrB)]
    let remote : Hydra.Scheduler.RemotePlanner :=
      { host := "planner.test", port := addrA.port.toNat, limits := uploadLimits, timeoutMs := 15000 }
    let adviser ← Hydra.Scheduler.Grpc.Upload.configuredPlanner remote resolve
    let plan ← IO.ofExcept (← adviser small)
    expect (decide (plan = bigPlan) && (← lookups.get) == 1 && (← callsB.get) == 0)
      s!"configuredPlanner did not pin upload session to single resolved peer (lookups={← lookups.get}, callsB={← callsB.get})"

def main : IO Unit := do
  checkPageConnections
  checkRefusal
  checkAppendBudget
  checkWindow
  checkUnaryReply
  checkRepeatedPlan
  checkChannelLifetime
  checkPlanListeners
  checkCrossedBegin
  checkForecastReplay
  checkUploadError
  checkDelayedRead
  checkBusyRelease
  checkCleanupCut
  checkRetryCleanup
  checkBeginBudget
  checkFinishBudget
  checkFinishFields
  checkCursorBudget 10
  checkCursorBudget 100
  checkBegin
  checkResults
  checkLifetime
  checkReallocatedRelease
  checkGeneration
  checkLargePlan
  checkReconnect
  checkRetryRoute false
  checkRetryRoute true
  checkRetryStops
  checkConfiguredPlanner
  withServer largePlacement.1 checkLargeUpload
  IO.println "positional native placement upload passed"
