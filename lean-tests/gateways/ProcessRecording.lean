import HydraQueueSQLite.DurableQueue
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.ResourceReserved
import HydraPlacementHighs.Highs
import HydraEvaluation.PhaseTelemetry
import HydraPlanning.RecordingForecast.Coverage
import HydraMeteringLaws.PhaseCharges
import Std.Time
import HydraTestSupport.Assertions

/-! Linux fixture. Two logical worker roles evaluate the same expression
on this host. One process includes the launcher through exec and excludes
descendants. Clock ticks and elapsed time describe the sampled prefix.
Two further processes supply competing load. Limits are controlled. -/

open Hydra.Completion Hydra.Controller Hydra.Usage Hydra.Usage.PhaseRecording
open Hydra.Scheduler.PhaseTelemetry
open Lean (Json toJson)
open Hydra.TestSupport (check)

-- Hash a shared 4 KiB string after the known first digest. This gives
-- Iets about 128 MiB of SHA work before the first byte without retaining
-- a separate large input per digest. A short evaluation can consume less
-- than one visible CPU tick even when elapsed time exceeds a tick.
private def expression :=
  r#"let
    pad = builtins.concatStringsSep "" (builtins.genList (_: "0123456789abcdef") 256);
    digest = n: builtins.hashString "sha256" (if n == 0 then "0" else pad);
  in builtins.concatStringsSep "" (builtins.genList digest 32768)"#

-- Linux stat fields 14 and 15 include all process threads, excluding child CPU.
-- Field 22 preserves the start tick through exec. The command can change.
private def readProcess (pid : UInt32) (hz : Nat) : IO PhaseSampler.Reading := do
  let stat ← IO.FS.readFile s!"/proc/{pid}/stat"
  let time := (← IO.monoNanosNow) / 1000
  let some tail := (stat.splitOn ") ").getLast? | throw (IO.userError "missing stat")
  let fields := (tail.splitOn " ").toArray
  let field (i : Nat) : IO Nat := do
    let some n := fields[i-3]?.bind String.toNat? | throw (IO.userError "bad stat field")
    return n
  let ticks := (← field 14) + (← field 15)
  return ⟨s!"{pid}/{← field 22}", time, some (ticks * 1000000 / hz), none, none⟩

private def record (bash iets worker : String) (hz : Nat) (authority : String) :
    IO (Recording × String) := do
  -- Wait for Bash to start and hold it until the sampler takes its first reading. The 2 MiB
  -- result exceeds a default Linux pipe. Read one byte so the producer
  -- stays observable until the second reading without a timed sleep.
  let child ← IO.Process.spawn {
    cmd := bash
    args := #["-c", "echo ready; read go && exec \"$@\"", "launch", iets, "eval", "--no-cache", "--workers", "1",
      "--raw", "-E", expression]
    stdin := .piped
    stdout := .piped }
  let event := (← IO.monoNanosNow) / 1000
  try
    check ((← child.stdout.getLine) == "ready\n") "missing launcher"
    let read := readProcess child.pid hz
    let id := (← read).incarnation
    let source := Hydra.Evaluator.PhaseTelemetry.source ⟨authority, ⟨1, 0⟩, id⟩
      id worker "hashes" ⟨"proc-stat", id, .process, none⟩ .elapsed (some <$> read)
    let wait := do
      child.stdin.putStrLn "start"
      child.stdin.flush
      let first ← child.stdout.read 1
      check (first == "5".toUTF8) "unexpected first byte of sha256(0)"
    let some observed ← collectFrom source .postSpawn event 1 wait
      | throw (IO.userError "no process observation")
    let output ← child.stdout.readToEnd
    check ((← child.wait) == 0 && output.length == 2097151) "incomplete Iets result"
    return (observed, output)
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

-- Check the least integer rate directly against the endpoints.
private def checkRate (duration cpu rate : Nat) : IO Unit :=
  check (duration > 0 && cpu * 1000 ≤ rate * duration &&
    (rate == 0 || (rate - 1) * duration < cpu * 1000)) "wrong rounded CPU rate"

private def sample (row : Recording) : IO (Nat × Nat) := do
  let #[p] := row.profile.points | throw (IO.userError "expected one interval")
  let some rate := pointValue p .cpuMilli | throw (IO.userError "no CPU reading")
  check (rate > 0 && p.memoryBytes.isNone && p.runnableMilli.isNone) "unexpected process metrics"
  let some cpu := p.cpuUsec | throw (IO.userError "missing evaluation CPU")
  checkRate p.runningUsec cpu rate
  return (p.runningUsec, rate)

private def placement (row : Recording) (op : String) : Json :=
  let worker := row.profile.citation.worker
  Json.mkObj [("id", toJson worker), ("worker", toJson worker), ("claimant", toJson "42"),
    ("operation", toJson op), ("descriptor", toJson expression)]

private def offer (key : Key) (row : Recording) (op : String) (start : Nat) : Json :=
  let p := row.profile
  let target : Selection := ⟨p.citation.worker, "hashes", .evaluation, p.citation,
    p.execution, .postSpawn, 60000⟩
  (toJson target).setObjVal! "request" (toJson (Planning.requestId key))
    |>.setObjVal! "alternative" (toJson p.citation.worker)
    |>.setObjVal! "offsetUsec" (toJson (start - row.offsetUsec))
    |>.setObjVal! "claimant" (toJson "42")
    |>.setObjVal! "operation" (toJson op)
    |>.setObjVal! "descriptor" (toJson expression)

private structure Population where
  pid : UInt32
  command : String → String → IO Unit

private def Population.step (pop : Population) : IO Unit :=
  pop.command "run" "done"

-- Both background processes wait for a command. Run only shell builtins,
-- so the busy loop remains in the measured process across both readings.
private def withPopulation (bash : String) (use : Population → IO Unit) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := bash
    args := #["-c", r#"
      work() { for ((i=0;i<100000;i++)); do :; done; }
      echo ready
      while read go; do
        work
        if [[ $go == split ]]; then
          echo halfway
          read gate && [[ $gate == resume ]] || exit 1
          work
        fi
        echo done
      done"#]
    stdin := .piped
    stdout := .piped }
  try
    check ((← child.stdout.getLine) == "ready\n") "missing population"
    use ⟨child.pid, fun command reply => do
      child.stdin.putStrLn command
      child.stdin.flush
      check ((← child.stdout.getLine) == reply ++ "\n") "background task stopped"⟩
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

-- Reopen the two real segments. The accounting cursor and the forecast
-- read the same successor file, independently of the retained raw readings.
open Hydra.Scheduler.RecordingForecast in
private def checkResume (src : PhaseSampler.Source) (a b : Recording)
    (start : Nat) (boundary later : PhaseSampler.Reading) (dir : System.FilePath) : IO Unit := do
  let (some middle, some finish) := (boundary.cpuUsec, later.cpuUsec)
    | throw (IO.userError "missing process counters")
  let width := later.clockUsec - boundary.clockUsec
  check (boundary.incarnation == later.incarnation && start < middle && middle < finish &&
    width > 0 && b.stopped == .sampleLimit) "expected more CPU on the same process"
  let file := dir / "first.json"
  IO.FS.writeFile file (toJson a).compress
  let #[first] ← readHistory #[file] | throw (IO.userError "lost first segment")
  check (decide (first = a)) "changed first recording on disk"
  let prior : Allocation Unit := ⟨first, fun _ => middle - start⟩
  let resume := Allocation.resume src .postSpawn ({()} : Finset Unit)

  -- Align the second interval to one exact slot. Earlier slots have no
  -- coverage in this single-recording history. Held zero is a fixture input.
  let slot := (b.offsetUsec + width - 1) / width
  let p := b.profile
  let cut := p.citation.recordedAtMs
  let offer : Hydra.Scheduler.RecordingForecast.Offer :=
    ⟨"2/0", "a", slot * width - b.offsetUsec,
      ⟨"A", "loop", .evaluation, p.citation, src.execution, .postSpawn, 0⟩⟩
  let grid : Grid := ⟨cut, width, slot + 1,
    #[⟨"A", .cpuMilli, 10000, Array.replicate (slot + 1) (some 0), some ⟨.process, none⟩⟩],
    some .elapsed⟩
  let replay := fun (path : System.FilePath) (row : Recording) (rate : Option Nat) => do
    IO.FS.writeFile path (toJson row).compress
    let #[saved] ← readHistory #[path] | throw (IO.userError "lost successor")
    check (decide (saved = row)) "changed recording on disk"
    let feed ← generate {
      history := "resumed", grid, recordings := #[path], cutMs := cut,
      offers := #[offer] }
    let #[matched] := feed.alignment | throw (IO.userError "unmatched successor")
    check (matched.alignedUsec == slot * width && matched.observedEndUsec == (slot + 1) * width)
      "wrong persisted alignment"
    match rate with
    | some n =>
      check ((feed.checkCoverage .common).isOk &&
        feed.report.resources.map (·.name) == #[name "A" .cpuMilli slot] &&
        feed.report.offers.map (·.charges) == #[#[n]]) "wrong resumed CPU rate"
    | none =>
      let .error .noCommon := feed.checkCoverage .common
        | throw (IO.userError "missing CPU passed common coverage")
      check (feed.report.offers.isEmpty && feed.report.resources.isEmpty)
        "missing CPU became a known rate"
    return saved
  let rate := ((finish - middle) * 1000 + width - 1) / width
  let saved ← replay (dir / "second.json") b (some rate)
  let second : Allocation Unit := ⟨saved, fun _ => finish - middle⟩
  let some (cursor, batch) := resume prior second | throw (IO.userError "failed to resume")
  let charge := Allocation.charges prior second
  let post := Hydra.UsageWindow.ingest id charge prior.initial batch
  check (prior.finish == b.offsetUsec && post.totals () == finish - start)
    "owner total disagrees with process endpoints"

  let #[retriedRow] ← readHistory #[dir / "second.json"] | throw (IO.userError "lost retry")
  let some (_, again) := resume cursor { second with recording := retriedRow }
    | throw (IO.userError "lost retry of the persisted successor")
  let retried := Hydra.UsageWindow.ingest id charge post again
  check (retried.totals () == finish - start &&
    decide (retried.active.keys = {a.offsetUsec, b.offsetUsec}))
    "retry changed the measured charge"

  -- Shifting both raw endpoints together preserves the retained increment.
  let some same := PhaseSampler.interval { boundary with cpuUsec := some (middle + 1) }
      { later with cpuUsec := some (finish + 1) }
    | throw (IO.userError "invalid shifted interval")
  check (decide (p.points = #[same])) "retained points expose absolute CPU counters"

  -- Hold all labels fixed. Only the supplied boundary CPU counter changes.
  -- A false first delivery can claim idle time. A missing reading cannot.
  for cpu in #[some finish, none] do
    let some point := PhaseSampler.interval { boundary with cpuUsec := cpu } later
      | throw (IO.userError "invalid controlled interval")
    let changed := { b with profile := { p with points := #[point] } }
    let bad ← replay (dir / "control.json") changed (cpu.map fun _ => 0)
    let candidate : Allocation Unit := ⟨bad, fun _ => 0⟩
    check ((resume cursor candidate).isNone) "accepted a conflicting replay"
    match resume prior candidate with
    | none => check cpu.isNone "expected a plausible idle segment"
    | some (_, delivery) =>
      let cache := Hydra.UsageWindow.ingest id (Allocation.charges prior candidate) prior.initial delivery
      check (cpu.isSome && cache.totals () == middle - start && cache.totals () < finish - start)
        "wrong charge after the controlled boundary change"
  IO.println <| s!"{src.incarnation} CPU {start}→{middle}→{finish} us, " ++
    s!"retried {retried.totals ()} us, slot {slot} at {rate} milli"

-- The exact sampled interval fills the grid while the same live process
-- can still accrue CPU. The marker is the initial post-spawn observation.
private def checkPrefix (pop : Population) (hz : Nat) : IO Unit := do
  let first ← readProcess pop.pid hz
  let id := first.incarnation
  let scope : PhaseProfile.Scope := ⟨"proc-stat", id, .process, none⟩
  -- Only the wait action refreshes the reading. The next collection starts
  -- with the exact endpoint of its predecessor on the same event clock.
  let current ← IO.mkRef first
  let source := Hydra.Evaluator.PhaseTelemetry.source ⟨"fixture", ⟨2, 0⟩, id⟩
    id "A" "loop" scope .elapsed (some <$> current.get)
  let segment := fun command reply => do
    let wait := do
      pop.command command reply
      current.set (← readProcess pop.pid hz)
    let some row ← collectFrom source .postSpawn first.clockUsec 1 wait
      | throw (IO.userError "no process recording")
    return row
  let row ← segment "split" "halfway"
  let last ← current.get
  let (some start, some stop) := (first.cpuUsec, last.cpuUsec)
    | throw (IO.userError "no CPU endpoints")
  let p := row.profile
  let execution : PhaseProfile.Execution := ⟨"fixture", "2/0", id⟩
  let width := last.clockUsec - first.clockUsec
  let used := stop - start
  check (id == last.incarnation && width > 0 && used > 0 && row.offsetUsec == 0 &&
    row.stopped == .sampleLimit && p.citation.build == id && p.points.map (·.runningUsec) == #[width] &&
    p.cpuFor scope .elapsed execution .evaluation "A" "loop" == some used)
    "sampled segment lost its identity, elapsed span or CPU increment"
  let cut := p.citation.recordedAtMs
  let offer : Hydra.Scheduler.RecordingForecast.Offer :=
    ⟨"2/0", "a", 0, ⟨"A", "loop", .evaluation, p.citation, execution, .postSpawn, 0⟩⟩
  let replay := fun slot => do
    let grid : Grid := ⟨cut, slot, 1,
      #[⟨"A", .cpuMilli, 10000, #[some 0], some ⟨.process, none⟩⟩], some .elapsed⟩
    let feed ← IO.ofExcept (Hydra.Scheduler.RecordingForecast.project
      { history := "live", grid, recordings := #[], cutMs := cut, offers := #[offer] } (Hydra.Usage.PhaseRecording.byCitation #[row]) cut)
    let #[matched] := feed.alignment | throw (IO.userError "selection failed")
    check (matched.stopped == .sampleLimit && matched.observedEndUsec == width &&
      matched.alignedUsec == 0) "wrong measured span"
    return feed
  let exact ← replay width
  let rate := (used * 1000 + width - 1) / width
  check ((exact.checkCoverage .complete).isOk && exact.report.issues.isEmpty &&
    exact.report.offers.map (·.charges) == #[#[rate]]) "wrong projected CPU rate"
  let wider ← replay (width + 1)
  let .error .noCommon := wider.checkCoverage .complete
    | throw (IO.userError "unsupported microsecond extended coverage")
  check (wider.report.offers.isEmpty && wider.report.issues.any fun issue =>
    issue.request == some offer.request && issue.alternative == some offer.alternative &&
      issue.dimension == some (name "A" .cpuMilli 0)) "missing coverage diagnostics"
  let second ← segment "resume" "done"
  IO.FS.withTempDir (checkResume source row second start last (← current.get))

deriving instance Lean.ToJson for PhaseSampler.Reading

private structure Load where
  worker : String
  first : PhaseSampler.Reading
  last : PhaseSampler.Reading
  lastAtMs : Nat
  rate : Nat

private def observe (w : String) (hz : Nat) (pop : Population)
    (first : PhaseSampler.Reading) : IO Load := do
  let last ← readProcess pop.pid hz
  let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  let some interval := PhaseSampler.interval first last | throw (IO.userError "lost process")
  let some rate := pointValue interval .cpuMilli | throw (IO.userError "lost CPU")
  let (some start, some finish) := (first.cpuUsec, last.cpuUsec)
    | throw (IO.userError "missing background CPU")
  check (first.incarnation == last.incarnation && finish ≥ start) "changed process or reset counter"
  checkRate (last.clockUsec - first.clockUsec) (finish - start) rate
  return ⟨w, first, last, now, rate⟩

private def Load.write (load : Load) (dir : System.FilePath) (missing := false) : IO Json := do
  let ⟨w, first, last, now, _⟩ := load
  let meter := Json.mkObj [("worker", toJson w), ("clockId", toJson "fixture-host"),
    ("scope", toJson (⟨"proc-stat", first.incarnation, .process, none⟩ : PhaseProfile.Scope)),
    ("incarnation", toJson first.incarnation)]
  let file := dir / (w ++ "-meter.json")
  let reading := if missing then { last with cpuUsec := none } else last
  IO.FS.writeFile file (Json.mkObj [("meter", meter), ("first", toJson first),
    ("last", toJson reading), ("lastAtMs", toJson now)]).compress
  let binding := Json.mkObj [("sample", toJson file), ("expected", meter),
    ("maxAgeUsec", toJson 60000000), ("persistUsec", toJson 60000000)]
  return binding

private inductive Trial where | inline | oneOver | exact deriving BEq

-- Observe both calls through the injected planner interface, without a network.
-- Only A's advisory limit differs. Both alternatives use one hard slot.
open Hydra.Scheduler in
private def checkBoundary (seen : Array Snapshot) (slot rateA rateB busyA busyB idleB : Nat)
    (exact : Bool) : IO Unit := do
  let #[hard, phase] := seen | throw (IO.userError "expected hard and advisory snapshots")
  let expected : Snapshot := ⟨"1/0/0", #[⟨"evaluation", 1, 0⟩],
    #[⟨"1/0", .evaluation, #[⟨"A", "A", #[1]⟩, ⟨"B", "B", #[1]⟩]⟩]⟩
  check (hard == expected) "advice changed hard offers"
  let a : Snapshot.Alternative := ⟨"A", "A", #[1, rateA, 0]⟩
  let b : Snapshot.Alternative := ⟨"B", "B", #[1, 0, rateB]⟩
  let limit := rateA + busyA - (if exact then 0 else 1)
  check (phase.id == hard.id ++ "/forecast" &&
    phase.resources == hard.resources ++ #[⟨name "A" .cpuMilli slot, limit, busyA⟩,
      ⟨name "B" .cpuMilli slot, rateB + busyB - 1, idleB⟩] &&
    phase.requests == #[⟨"1/0", .evaluation, #[a, b]⟩]) "wrong aligned rates or competing load"
  let fits := fun choice => (phase.validate ⟨phase.id, #[⟨"1/0", .evaluation, choice⟩]⟩).isOk
  check (fits a == exact && fits b) "advisory capacity boundary changed"
  IO.println s!"slot {slot}: A historical {rateA} + held {busyA}, limit {limit}, B fits"

-- Replay the measured projection at a separate named-capacity authority.
-- A rival takes only the shared slot after the solve and before submission.
open Hydra.Scheduler in
private def checkShared (solver : Highs.Config) (sqlite ledger : System.FilePath)
    (phase : Snapshot) (key : Key) : IO Unit := do
  let store ← ResourceReservedSQLite.openStore sqlite ledger "replay" #[⟨"shared", 1⟩, ⟨"B", 1⟩, ⟨"A", 1⟩]
  let authority := store.authority
  authority.reserve key
  let #[request] := phase.requests | throw (IO.userError "expected one evaluation")
  let #[a, b] := request.alternatives | throw (IO.userError "missing worker")
  let a := { a with charges := #[1, 0] ++ a.charges }
  let b := { b with charges := #[0, 1] ++ b.charges }
  let read (held : Nat) : IO Snapshot := do
    let loads ← store.capacity
    check (loads == #[⟨"A", 1, 0⟩, ⟨"B", 1, 0⟩, ⟨"shared", 1, held⟩]) "unexpected named capacity"
    let resources := loads.map fun row => (⟨row.name, row.limit, row.held⟩ : Snapshot.Resource)
    return ⟨s!"named/{held}", resources ++ phase.resources.extract 1 phase.resources.size,
      #[{ request with alternatives := #[a, b] }]⟩
  let solve (snapshot : Snapshot) : IO Snapshot.Plan := do
    let .ok (.candidate candidate _) ← Highs.solve solver snapshot
      | throw (IO.userError s!"missing HiGHS candidate for {snapshot.id}")
    return candidate.val
  let free ← read 0
  let choice := fun offer => (⟨request.id, request.kind, offer⟩ : Snapshot.Selection)
  check ((free.validate ⟨free.id, #[]⟩).isOk && !(free.validate ⟨free.id, #[choice a]⟩).isOk &&
    (free.validate ⟨free.id, #[choice b]⟩).isOk) "expected only B or deferral"
  let plan ← solve free
  check (plan == (← IO.ofExcept free.plan) && plan == ⟨free.id, #[choice b]⟩) "expected the feasible B selection"
  let #[selected] := plan.selected | throw (IO.userError "missing selection")
  let demand := (free.resources.zip selected.alternative.charges).extract 0 3
    |>.filterMap fun (r, n) => if n > 0 then some (⟨r.name, n⟩ : ResourceReservation.Charge) else none
  check (demand == #[⟨"B", 1⟩, ⟨"shared", 1⟩]) "unexpected hard demand"
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨expression, demand⟩)
  let rival : Key := ⟨100, 0⟩
  authority.reserve rival
  let other ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"rival", #[⟨"shared", 1⟩]⟩)
  let .grant (.recorded (.granted assignment)) ← authority.grant rival 90 ⟨90, none, other⟩
    | throw (IO.userError "failed to charge shared slot")
  let .reservationRefused ← authority.grant key 2 ⟨42, none, descriptor⟩
    | throw (IO.userError "stale solve bypassed shared capacity")
  check ((← authority.dispatch key).isNone &&
    (← authority.lookupGrantReceipt key 2 ⟨42, none, descriptor⟩).isNone) "refused proposal recorded"
  let full ← read 1
  -- Rebind to the new ID so only the capacity change can reject B.
  check (!(full.validate ⟨full.id, plan.selected⟩).isOk &&
    !(full.validate ⟨full.id, #[choice a]⟩).isOk && (← IO.ofExcept full.plan) == ⟨full.id, #[]⟩ &&
    (← solve full) == ⟨full.id, #[]⟩)
    "expected a checked empty plan after charging shared capacity"
  let .committed ← authority.resolve rival 90 assignment .succeeded
    | throw (IO.userError "rival resolution failed")
  check (← authority.release rival assignment) "rival charge did not settle"
  let .grant (.recorded (.granted _)) ← authority.grant key 2 ⟨42, none, descriptor⟩
    | throw (IO.userError "same B proposal failed after release")
  check ((← store.capacity) == #[⟨"A", 1, 0⟩, ⟨"B", 1, 1⟩, ⟨"shared", 1, 1⟩]) "wrong retry charges"
  IO.println "HiGHS chose B, shared-only grant blocked submission, refreshed candidate empty, retry granted"

-- Replay the exact-fit projection with a controlled second request using
-- A's profile. Only the first three dimensions are hard reservations.
open Hydra.Scheduler in
private def checkFrontier (solver : Highs.Config) (sqlite ledger : System.FilePath)
    (phase : Snapshot) (key : Key) : IO Unit := do
  let store ← ResourceReservedSQLite.openStore sqlite ledger "pair" #[⟨"shared", 2⟩, ⟨"A", 1⟩, ⟨"B", 1⟩]
  let authority := store.authority
  let #[request] := phase.requests | throw (IO.userError "expected one measured request")
  let #[left, right] := request.alternatives | throw (IO.userError "expected both workers")
  let a := { left with charges := #[1, 0] ++ left.charges }
  let b := { right with charges := #[0, 1] ++ right.charges }
  let pinned := { request with id := "2/0", alternatives := #[a] }
  let x : Snapshot.Selection := ⟨request.id, request.kind, a⟩
  let y : Snapshot.Selection := ⟨request.id, request.kind, b⟩
  let z : Snapshot.Selection := ⟨pinned.id, pinned.kind, a⟩
  let singles := #[#[x], #[y], #[z]]
  let choices := #[#[]] ++ singles ++ #[#[x,z], #[y,z]]
  let inspect (held : Nat) : IO (Snapshot × Snapshot.Plan) := do
    let rows ← store.capacity
    check (rows == #[⟨"A", 1, 0⟩, ⟨"B", 1, 0⟩, ⟨"shared", 2, held⟩]) "unexpected quota baseline"
    let hard := rows.map fun r => (⟨r.name, r.limit, r.held⟩ : Snapshot.Resource)
    let snapshot : Snapshot := ⟨s!"pair/{held}", hard ++ phase.resources.extract 1 phase.resources.size,
      #[{ request with alternatives := #[a,b] }, pinned]⟩
    -- One original offer or deferral per request, in request order.
    let feasible := choices.filter fun xs => (snapshot.validate ⟨snapshot.id, xs⟩).isOk
    let best := if held == 0 then #[#[y,z]] else singles
    check (feasible == #[#[]] ++ singles ++ (if held == 0 then #[#[y,z]] else #[]))
      "unexpected feasible combinations"
    let first ← IO.ofExcept snapshot.plan
    check (first.selected == #[x] && (snapshot.validate first).isOk) "unexpected first fit in A-first order"
    let .ok (.candidate result _) ← Highs.solve solver snapshot
      | throw (IO.userError "missing HiGHS pair candidate")
    check ((snapshot.validate result.val).isOk && best.contains result.val.selected)
      "unexpected HiGHS selection on the measured pair"
    IO.println s!"{snapshot.id}: {feasible.size} feasible, first fit 1, HiGHS {result.val.selected.size}"
    return (snapshot, result.val)
  let settle (k : Key) (claimant : UInt64) := do
    let .committed ← authority.resolve k claimant 0 .succeeded | throw (IO.userError "failed resolution")
    check (← authority.release k 0) "failed release"
  let rival : Key := ⟨100, 0⟩
  authority.reserve rival
  let other ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"rival", #[⟨"shared", 1⟩]⟩)
  let .grant (.recorded (.granted 0)) ← authority.grant rival 90 ⟨90, none, other⟩
    | throw (IO.userError "missing rival hold")
  discard <| inspect 1
  settle rival 90
  let (free, pair) ← inspect 0
  for selection in pair.selected do
    let flexible := selection.requestId == request.id
    let k : Key := if flexible then key else ⟨2, 0⟩
    let op : UInt64 := if flexible then 2 else 1
    let claimant : UInt64 := if flexible then 42 else 41
    let demand := (free.resources.zip selection.alternative.charges).extract 0 3
      |>.filterMap fun (r, n) => if n > 0 then some (⟨r.name, n⟩ : ResourceReservation.Charge) else none
    check (demand == #[⟨if flexible then "B" else "A", 1⟩, ⟨"shared", 1⟩]) "wrong hard projection"
    let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨expression, demand⟩)
    authority.reserve k
    for _ in [:2] do
      let .grant (.recorded (.granted 0)) ← authority.grant k op ⟨claimant, none, descriptor⟩
        | throw (IO.userError "missing grant or replay")
    let some grant ← authority.dispatch k | throw (IO.userError "missing pair dispatch")
    check (grant.operation == op && grant.claimant == claimant && grant.assignment == 0 &&
      grant.descriptor == descriptor) "pair dispatch changed after replay"
  check ((← store.capacity) == #[⟨"A", 1, 1⟩, ⟨"B", 1, 1⟩, ⟨"shared", 2, 2⟩]) "wrong pair charges"
  settle key 42
  check ((← store.capacity) == #[⟨"A", 1, 1⟩, ⟨"B", 1, 0⟩, ⟨"shared", 2, 1⟩]) "wrong surviving charge"
  settle ⟨2, 0⟩ 41
  check ((← store.capacity) == #[⟨"A", 1, 0⟩, ⟨"B", 1, 0⟩, ⟨"shared", 2, 0⟩]) "unreleased pair charge"

-- Reuse the two historical files with a fresh authority per control.
private def trial (solver : Hydra.Scheduler.Highs.Config) (sqlite : System.FilePath) (a b : Recording) (files : Array System.FilePath)
    (busyA busyB : Nat) (left right : Load) (missing : Bool) (expected : UInt64) (effect : String)
    (mode : Trial) (dir : System.FilePath) : IO Unit := do
  let ledger := dir / "ledger"
  let source := dir / "source"
  let pool := "evaluation"
  let evaluator ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  discard <| SQLiteRealizationRegistration.openRegistration sqlite source
    DurableQueue.firstRealization DurableQueue.lastRealization
  let authority ← ReservedSQLite.openStore sqlite ledger pool 1
  let some lineage := authority.lineage | throw (IO.userError "missing ledger identity")
  let placements := #[placement a "1", placement b "2"]
  let enrollment := (Json.mkObj [("placements", toJson placements)]).compress.toUTF8
  let .accepted run ← evaluator.ensure "jobs".toUTF8 "next".toUTF8 ByteArray.empty enrollment
    | throw (IO.userError "evaluation registration failed")
  let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let (durationA, rateA) ← sample a
  let (durationB, rateB) ← sample b
  let width := min durationA durationB
  let start := max a.offsetUsec b.offsetUsec
  let skip := (start + width - 1) / width
  let aligned := skip * width
  let meterA ← left.write dir
  let meterB ← right.write dir missing
  -- The inline controls and first injected trial exceed the busy limit by one.
  -- Increase A alone to exact fit for the second injected trial.
  let cpu := fun (w : String) (rate busy : Nat) =>
    let limit := if mode == .exact && w == "A" then rate + busy else rate + busy - 1
    Json.mkObj [("worker", toJson w), ("limit", toJson limit), ("metric", toJson "cpuMilli"),
      ("measurement", toJson (⟨.process, none⟩ : Measurement))]
  let baseline := Json.mkObj [("slotUsec", toJson width), ("slots", toJson (skip + 1)),
    ("budgets", toJson #[cpu "A" rateA busyA, cpu "B" rateB busyB]), ("bindings", toJson #[meterA, meterB])]
  let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  IO.println s!"recorded {rateA}/{rateB}, observed {left.rate}/{right.rate}, missing={missing}"
  let manifest := dir / "manifest.json"
  IO.FS.writeFile manifest (Json.mkObj [
    ("domain", toJson lineage.domain), ("ledger", toJson lineage.identity), ("pool", toJson pool),
    ("snapshotId", toJson "1/0/0"), ("history", toJson "process-evaluations"),
    ("baseline", baseline), ("validUntilMs", toJson (now + 60000)),
    ("recordings", toJson files),
    ("offers", toJson #[offer key a "1" aligned, offer key b "2" aligned])]).compress
  let config := dir / "queue.json"
  let settings := Json.mkObj [
    ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
    ("pool", toJson pool), ("slots", toJson 1), ("evaluationScopes", toJson #["jobs"]),
    ("recordingForecast", toJson manifest), ("reportAuthority", toJson "process-test")]
  let seen ← IO.mkRef (#[] : Array Hydra.Scheduler.Snapshot)
  let capture : DurableQueue.OpenRemotePlanner := fun _ _ => pure fun _ => pure fun snapshot => do
    seen.modify (·.push snapshot)
    return snapshot.plan
  let settings := if mode == .inline then settings else settings.setObjVal! "remotePlanner"
    (Json.mkObj [("host", toJson "localhost"), ("port", toJson 50080)])
  IO.FS.writeFile config settings.compress
  let report := dir / "report.jsonl"
  IO.FS.withFile report .write fun output =>
    IO.withStdout (IO.FS.Stream.ofHandle output) do
      discard <| DurableQueue.runFile config true (if mode == .inline then none else some capture)
  if mode != .inline then
    checkBoundary (← seen.get) skip rateA rateB busyA busyB right.rate (mode == .exact)
  if mode == .oneOver then
    let #[_, phase] ← seen.get | throw (IO.userError "missing comparison")
    checkShared solver sqlite (dir / "replay.sqlite") phase key
  if mode == .exact then
    let #[_, phase] ← seen.get | throw (IO.userError "missing exact comparison")
    checkFrontier solver sqlite (dir / "pair.sqlite") phase key
  let first ← IO.FS.withFile report .read fun input => input.getLine
  let plan ← IO.ofExcept (Json.parse first)
  check ((← IO.ofExcept (plan.getObjValAs? String "phaseAdvice")) == effect)
    s!"expected {effect}, got {first}"
  IO.println plan.compress
  let some grant ← authority.dispatch key | throw (IO.userError "missing dispatch")
  let #[choice] ← IO.ofExcept (plan.getObjValAs? (Array Json) "selections")
    | throw (IO.userError "expected one proposed evaluation")
  let worker := if expected == 1 then "A" else "B"
  check ((← IO.ofExcept (choice.getObjValAs? String "machine")) == worker &&
    (← IO.ofExcept (choice.getObjValAs? String "alternative")) == worker &&
    (← IO.ofExcept (choice.getObjValAs? String "operation")) == toString grant.operation &&
    (← IO.ofExcept (choice.getObjValAs? (Array String) "charges")) == #["1"])
    "reported selection did not restore the hard offer"
  check (grant.operation == expected && grant.claimant == 42 && grant.assignment == 0 &&
    grant.descriptor == expression && (← authority.held) == #[(key, grant.assignment)])
    "wrong grant or hard charge"

private def run (solver : Hydra.Scheduler.Highs.Config) (bash iets : String) (sqlite : System.FilePath) (hz : Nat) (directory : System.FilePath) : IO Unit := do
  let (a, x) ← record bash iets "A" hz directory.toString
  let (b, y) ← record bash iets "B" hz directory.toString
  check (x == y && a.profile.execution != b.profile.execution) "result mismatch or reused occurrence"
  let files := #[directory / "A.json", directory / "B.json"]
  for file in files, row in #[a, b] do IO.FS.writeFile file (toJson row).compress
  IO.println (toJson #[a, b]).compress
  withPopulation bash fun left => withPopulation bash fun right => do
    checkPrefix left hz
    let measure (busy : Population) := do
      let firstA ← readProcess left.pid hz
      let firstB ← readProcess right.pid hz
      busy.step
      return (← observe "A" hz left firstA, ← observe "B" hz right firstB)
    let (busyA, idleB) ← measure left
    let (idleA, busyB) ← measure right
    check (busyA.rate > idleA.rate && busyB.rate > idleB.rate) "indistinguishable process loads"
    let compare := trial solver sqlite a b files busyA.rate busyB.rate
    IO.FS.withTempDir (compare busyA idleB false 2 "changed" .inline)
    IO.FS.withTempDir (compare busyA idleB true 1 "unavailable" .inline)
    IO.FS.withTempDir (compare idleA busyB false 1 "preserved" .inline)
    IO.FS.withTempDir (compare busyA idleB false 2 "changed" .oneOver)
    IO.FS.withTempDir (compare busyA idleB false 1 "preserved" .exact)

def main (args : List String) : IO Unit := do
  let [bash, iets, ticks, sqlite, highs, timeout] := args | throw (IO.userError "expected Bash, Iets, CLK_TCK, SQLite, HiGHS and timeout")
  let some hz := ticks.toNat? | throw (IO.userError "invalid CLK_TCK")
  check (hz > 0) "zero CLK_TCK"
  IO.FS.withTempDir (run ⟨highs, timeout, 1500⟩ bash iets sqlite hz)
