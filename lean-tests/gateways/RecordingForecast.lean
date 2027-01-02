import HydraPlacementHighs.Highs
import HydraPlanningFiles.Planning.Baseline.File
import HydraPlanningFiles.Planning.RecordingFile
import HydraQueueSQLite.DurableQueue
import HydraPlanning.PhaseTelemetry.Advice
import HydraPlanning.RecordingForecast.Coverage
import HydraPlanning.RecordingForecast.RetainedCpu
import HydraMeteringLaws.PhaseAccounting
import HydraSystemLaws.Placement.Planning.RecordingFile.SettledCpu
import HydraTestSupport.Assertions

open Hydra.Scheduler Hydra.Scheduler.PhaseTelemetry
open Hydra.Usage.PhaseRecording
open Hydra.Controller
open Lean (Json toJson fromJson?)
open Hydra.TestSupport (expect)

private def hard : Snapshot := ⟨"1/0/0", #[⟨"slots", 1, 0⟩],
  #[⟨"1/0", .evaluation, #[⟨"a", "A", #[1]⟩, ⟨"b", "B", #[1]⟩]⟩]⟩

private def recording (worker : String) (cpu : Array (Option Nat)) : Recording :=
  let profile : RetainedProfile := {
    citation := ⟨"capture-" ++ worker, worker, "jobs", 90⟩
    execution := ⟨"history", "past", "observed-" ++ worker⟩
    kind := .evaluation
    points := cpu.map fun charge => ⟨100, charge, none, none⟩
    clock := some .elapsed
    scope := some ⟨"meter", "group-" ++ worker, .resourceGroup, some .charged⟩ }
  ⟨profile, .postSpawn, 40, .sampleLimit⟩

private def left := recording "A" #[some 95, none, some 80]
private def right := recording "B" #[some 40, some 50, some 60]

private def offer (id : String) (row : Recording) : Json :=
  let selection : Selection := ⟨row.profile.citation.worker, "jobs", .evaluation,
    row.profile.citation, row.profile.execution, .postSpawn, 5⟩
  ((toJson selection).setObjVal! "request" (toJson "1/0")).setObjVal! "alternative" (toJson id)
    |>.setObjVal! "offsetUsec" (toJson 60)

private def onA := offer "a" left
private def onB := offer "b" right

private def cpu (worker : String) (held : Array (Option Nat)) : Series :=
  ⟨worker, .cpuMilli, 1000, held, some ⟨.resourceGroup, none⟩⟩

private def seriesA := cpu "A" #[some 0, some 100, some 0, some 0, some 0]
private def seriesB := cpu "B" #[some 0, some 600, some 0, none, some 0]

private def grid (series : Array Series) : Json := Json.mkObj [
  ("originMs", toJson 100), ("clock", toJson "elapsed"), ("slotUsec", toJson 100),
  ("slots", toJson 5), ("series", toJson series)]

private def inputs (directory : System.FilePath) : IO Json := do
  let a := directory / "a.json"
  let b := directory / "b.json"
  IO.FS.writeFile a (toJson left).compress
  IO.FS.writeFile b (toJson right).compress
  return Json.mkObj [
    ("history", toJson "observations"), ("recordings", toJson #[a, b]),
    ("cutMs", toJson 95), ("grid", grid #[seriesA, seriesB]), ("offers", toJson #[onA, onB]),
    ("snapshotId", toJson hard.id), ("validUntilMs", toJson 200)]

private def run (exe : String) (file : System.FilePath) (input : Json) : IO Json := do
  IO.FS.writeFile file input.compress
  let result ← IO.Process.output { cmd := exe, args := #[file.toString] }
  expect (result.exitCode == 0 && result.stderr.isEmpty) s!"forecast failed: {result.stderr}"
  IO.ofExcept (Json.parse result.stdout)

private def chosen (id worker : String) : Snapshot.Plan :=
  ⟨hard.id, #[⟨"1/0", .evaluation, ⟨id, worker, #[1]⟩⟩]⟩

private def checkPlanner (directory : System.FilePath) (output : Json) : IO Unit := do
  let path := directory / "forecast.json"
  IO.FS.writeFile path output.compress
  let incumbent ← IO.ofExcept (PhaseAdvice.firstFit hard)
  expect (incumbent == chosen "a" "A") "unexpected hard placement"
  let planner : DurableQueue.Planner := fun projected => pure projected.plan
  let compare (now : Nat) := DurableQueue.refineForecastAt (pure now) (some path) planner hard incumbent
  expect ((← compare 100).result == (chosen "b" "B", some .changed))
    "serialized common cells did not move the same hard request to B"
  expect ((← compare 200).result == (incumbent.val, some .unavailable))
    "expired serialized recording changed the placement"
  for mode in [toJson "common", toJson "complete", toJson "unknown", Json.null] do
    IO.FS.writeFile path (output.setObjVal! "coverage" mode).compress
    expect ((← compare 100).result == (incumbent.val, some .unavailable))
      "raw forecast ignored a coverage policy without a requested grid"

-- Keep the native profile path available without requiring the new
-- reference, offsets, age policy or separate envelope files.
private def legacy (exe : String) (directory : System.FilePath) : IO Unit := do
  let profiles := directory / "profiles.json"
  IO.FS.writeFile profiles (toJson #[left.profile]).compress
  let series := { seriesA with held := #[some 0], limit := 2000 }
  let oldGrid := (grid #[series]).setObjVal! "slots" (toJson 1)
  let old : Offer := ⟨"1/0", "a", false, left.profile.citation, none, .evaluation⟩
  let result ← run exe (directory / "legacy.json") (Json.mkObj [
    ("history", toJson "observations"), ("profiles", toJson profiles),
    ("grid", oldGrid), ("offers", toJson #[old])])
  let #[row] ← IO.ofExcept (result.getObjValAs? (Array Json) "offers")
    | throw (IO.userError "legacy placement missing")
  expect ((← IO.ofExcept (row.getObjValAs? (Array Nat) "charges")) == #[950] &&
    !(result.getObjVal? "alignment").isOk) "changed legacy slot-zero projection"

private def malformed (exe : String) (directory : System.FilePath) : IO Unit := do
  let fields ← IO.ofExcept (toJson right.profile).getObj?
  let missingKind := (toJson right).setObjVal! "profile" (.obj (fields.erase "kind"))
  IO.FS.writeFile (directory / "b.json") missingKind.compress
  let result ← IO.Process.output { cmd := exe, args := #[(directory / "config.json").toString] }
  expect (result.exitCode != 0 && result.stdout.isEmpty)
    "an unattributed envelope entered the placement feed"

private def rejectionCases (input : Json) : IO Unit := do
  let reject (label : String) (raw : Json) (rows : Array Recording := #[left, right]) : IO Unit := do
    let config : RecordingForecast.Config ← IO.ofExcept (fromJson? raw)
    let projection ← IO.ofExcept (RecordingForecast.project config (byCitation rows) 120)
    let report := projection.report
    expect (report.resources.isEmpty && report.offers.isEmpty && !report.issues.isEmpty &&
      PhaseAdvice.plan hard (report.forecast hard.id (some 100)) == hard.plan)
      s!"{label} produced usable placement advice"
  let replaceB (offer : Json) := input.setObjVal! "offers" (toJson #[onA, offer])
  for bad in [input.setObjVal! "profiles" (toJson "profiles.json"),
      replaceB (onB.setObjVal! "offsetUsec" Json.null), replaceB (onB.setObjVal! "assumeFinished" (toJson true))] do
    expect (!(fromJson? (α := RecordingForecast.Config) bad).isOk) "accepted ambiguous or unbound alignment"
  let config : RecordingForecast.Config ← IO.ofExcept (fromJson? input)
  expect (!(RecordingForecast.project { config with cutMs := 101 } (byCitation #[left, right]) 120).isOk)
    "planning after the grid origin was accepted"
  for (field, value) in [
      ("maxAgeMs", toJson 4), ("reference", toJson "launch"), ("workKey", toJson "unrelated"),
      ("kind", toJson "realization"), ("worker", toJson "A"), ("offsetUsec", toJson 61),
      ("execution", toJson left.profile.execution)] do
    reject field (replaceB (onB.setObjVal! field value))
  reject "future profile" (input.setObjVal! "cutMs" (toJson 89))
  reject "missing citation" input #[left]
  let duplicate := { right with profile := { right.profile with kind := .realization } }
  reject "duplicate citation" input #[left, right, duplicate]
  let invalid := {duplicate with profile.points := #[]}
  for rows in [#[invalid, left, right], #[left, right, invalid, duplicate]] do
    let feed ← IO.ofExcept (RecordingForecast.project config (byCitation rows) 120)
    expect (feed.report.issues.any fun i => i.alternative == some "b" &&
      i.reason == "recording citation ambiguous") "validated a row before rejecting ambiguity"
  for profile in [
      { right.profile with clock := some .running }, { right.profile with scope := none },
      { right.profile with scope := some ⟨"meter", "group-B", .process, none⟩ }] do
    reject "incompatible recording" input #[left, { right with profile }]
  let baseline (series : Array Series) := input.setObjVal! "grid" (grid series)
  let process := { right.profile with scope := some ⟨"meter", "group-B", .process, none⟩ }
  let processSeries := { seriesB with measurement := some ⟨.process, none⟩ }
  reject "individually matched but incomparable populations"
    (baseline #[seriesA, processSeries]) #[left, { right with profile := process }]
  reject "missing worker" (baseline #[seriesA])
  reject "missing held load" (baseline #[seriesA, { seriesB with held := Array.replicate 5 none }])
  -- Each worker supports a cell, but no common slot remains.
  reject "disjoint cells" (baseline #[seriesA, cpu "B" #[some 0, none, some 0, none, some 0]])

open Hydra.Usage Hydra.UsageWindow Hydra.Controller.Planning.RecordingFile.SettledCpu in
private def checkSettled (cfg : RecordingForecast.Config) (rows : Array Recording)
    (now : Nat) (inc : Snapshot.Plan) (input : Snapshot) (plan : Snapshot.Plan)
    (pick : Snapshot.Selection) (run : Planning.RecordingFile.Run) : IO Unit := do
  let source (e : Nat) : PhaseSampler.Source := {
    execution := if e == 2 then run.execution else ⟨"authority", "baseline", s!"role-{e}"⟩
    incarnation := if e == 2 then run.build else s!"build-{e}"
    worker := run.worker, workKey := "jobs", kind := .evaluation
    scope := if e == 2 then run.scope else { run.scope with identity := s!"group-{e}" }
    clock := .elapsed, read := pure none }
  let batch (i shared tail shift : Nat) : CpuHistory.Settlement Nat Nat Nat Nat :=
    let used := fun e : Nat => if e == 0 then 3 else if e == 1 then shared else if i == 0 then 95 else tail
    let span := fun e =>
      let build := (source e).incarnation
      let start := 700 + 100 * i
      let before := 70 + if i == 0 then 0 else (if e == 2 then 95 else used e) + shift
      (⟨⟨build, start, some before, none, none⟩,
        ⟨build, start + 100, some (before + used e), none, none⟩⟩ : CpuHistory.Span)
    let replay := fun e =>
      let src := source e
      let bounds := span e
      let p : PhaseProfile.RetainedProfile := {
        citation := ⟨src.incarnation, src.worker, src.workKey, now + 1⟩
        execution := src.execution, kind := src.kind, clock := some src.clock, scope := some src.scope
        points := #[⟨100, some (used e), none, none⟩] }
      let history : CpuHistory Nat Nat := {
        stamp := fun _ => now, source := fun _ => src
        profile := fun _ _ => some p, owner := fun _ _ => e }
      let bill : CpuHistory.Statement Nat Nat Nat := {
        revision := 1, cutoff := now, keys := {i}, source := src, epoch := e, bounds
        stamp := fun _ => now, owner := fun _ => e, spans := fun _ => bounds }
      (⟨history, bill, ⟨1, ⟨now, {i}⟩⟩, [], src, bounds, fun _ => bounds,
        fun _ _ => some e⟩ : CpuHistory.Replay Nat Nat Nat)
    { ids := {0, 1, 2}, epochs := {0, 1, 2}, window := span, row := replay,
      separate := fun _ _ => some true }
  let epoch : Role → Nat := fun
    | .held => 0
    | .shared => 1
    | .proposed _ => 2
  let observed : Observation Nat Nat Nat Nat := {
    worker := "B", originMs := cfg.grid.originMs, originUsec := 700
    epoch, source := source ∘ epoch, assignment := fun _ => run
    owners := {0, 1, 2}, slot := fun i => batch i 2 0 0 }
  let check := fun (o : Observation Nat Nat Nat Nat) => o.check cfg rows now hard inc now input plan
  for role in observed.roster plan do
    let extra := { recording "C" #[some 0] with profile.execution := (observed.source role).execution }
    let mixed := rows.push extra
    expect ((Planning.RecordingFile.auditCpu cfg mixed now .complete hard inc now input).isSome &&
      !(observed.check cfg mixed now hard inc now input plan))
      "a current execution occurs in an unselected historical row"
  let first := observed.slot 0
  let last := observed.slot 1
  let missing := { last with ids := {0, 2}, epochs := {0, 2} }
  let gap := batch 1 2 0 1
  let burst := batch 1 2 1 0
  expect (pick.alternative.machine == "B" && check observed &&
    first.combine.map (fun f => f 0 + f 1 + f 2) == some 100 &&
    last.combine.map (fun f => f 0 + f 1 + f 2) == some 5)
    "aligned CPU settlement failed at capacity or in the measured idle tail"
  expect (missing.combine.isSome && gap.combine.isSome && burst.combine.isSome)
    "the slot controls must pass independent settlement"
  for other in [missing, gap, burst, first, { last with ids := ∅, epochs := ∅ }, { last with separate := fun _ _ => none },
      { last with window := fun e => { last.window e with last.cpuUsec := none } }] do
    expect (!(check { observed with slot := fun i => if i == 0 then first else other }))
      "incomplete roster, broken join, excess CPU, shifted or missing evidence"
  expect (!(check { observed with slot := fun i => batch i 3 0 0 }) &&
    !(check { observed with epoch := fun _ => 2 }) &&
    !(check { observed with owners := {0, 2} }) &&
    !(check { observed with originUsec := 800, assignment := fun _ =>
      { run with originUsec := 800, eventUsec := 800 } }) &&
    !(check { observed with assignment := fun _ => { run with eventUsec := 800 } }))
    "excess shared demand, repeated epoch, missing owner or shifted start"

open Hydra.Controller.Planning in
private def checkRun (cfg : RecordingForecast.Config) (retained : RecordingForecast.RetainedCpu)
    (pick : Snapshot.Selection) (rows : Array Recording) (now : Nat)
    (inc plan : Snapshot.Plan) : IO Unit := do
  let run : RecordingFile.Run := {
    request := pick.requestId, alternative := pick.alternative.id, worker := "B"
    execution := ⟨"authority", pick.requestId, "assigned-B"⟩
    build := "current-B", scope := ⟨"meter", "active-B", .resourceGroup, some .charged⟩
    reference := .postSpawn, originMs := cfg.grid.originMs, originUsec := 700, eventUsec := 700 }
  checkSettled cfg rows now inc retained.projection plan pick run
  let collect (event delay : Nat) (counters : Array (Option Nat)) : IO Recording := do
    let index ← IO.mkRef 0
    let source : Hydra.Usage.PhaseSampler.Source := {
      execution := run.execution, incarnation := run.build, worker := run.worker
      workKey := "jobs", kind := .evaluation, scope := run.scope, clock := .elapsed
      read := do
        let i ← index.get
        index.set (i + 1)
        let some value := counters[i]? | return none
        return some ⟨run.build, event + delay + i * 100, value, none, none⟩ }
    let some row ← collectFrom source run.reference event 4 (pure ())
      | throw (IO.userError "lost selected execution")
    return row
  let check := fun (x : RecordingFile.Run) => x.fits cfg retained
  let busy := #[some 70, some 165]
  let row ← collect 700 0 busy
  let late := { run with eventUsec := 800 }
  expect (!(check run { row with profile.citation.recordedAtMs := run.originMs - 1 }))
    "recorded before the calibrated origin"
  expect (check run row && check run (← collect 700 0 (busy.push (some 165))))
    "aligned selected prefix did not fit"
  expect (check late (← collect 800 0 #[some 70, some 70])) "measured zero in idle slot"
  expect (!(check late (← collect 800 0 busy)) && !(check run (← collect 700 100 busy)))
    "late event or first reading reused the busy slot"
  expect (!(check run (← collect 700 0 #[some 70, some 165, some 165, some 315])) &&
    !(check run (← collect 700 1 busy))) "clipped high phase or partial cell"
  for endValue in [none, some 69, some 166] do
    expect (!(check run (← collect 700 0 #[some 70, endValue]))) "unknown or excessive CPU"
  for other in [{ run with worker := "A" }, { run with execution.occurrence := "replacement" },
      { run with build := "other" }, { run with reference := .launch },
      { run with originMs := run.originMs + 1 }, { run with eventUsec := 699 },
      { run with scope.identity := "other" }] do
    expect (!(check other row)) "unmatched selected occurrence"

private inductive ForecastCase where
  | disabled
  | unavailable
  | projected (heldA heldB : Nat) (tailB : Nat := 950)

open Hydra.Controller.Planning in
private def checkComparison (clippedA : Bool) (solver : Option Highs.Config) (path : System.FilePath)
    (lineage : Hydra.Completion.LedgerLineage) (offers : Offers UInt64 UInt64 String)
    (now : Nat) (label : String) (mode : ForecastCase) : IO Unit := do
  -- A failed second planner call can also return unavailable. Count entries
  -- independently so a failed call cannot stand in for a suppressed one.
  let calls ← IO.mkRef 0
  let trace ← IO.mkRef (#[] : Array (Snapshot × Snapshot.Plan))
  let planner : DurableQueue.Planner := fun snapshot => do
    calls.modify (· + 1)
    let result ← match solver with
      | none => IO.ofExcept (← DurableQueue.planLocal none snapshot)
      | some config => do
        let .ok (.candidate result .optimal) ← Highs.solve config snapshot
          | throw (IO.userError "expected HiGHS to solve this finite comparison")
        pure result.val
    IO.ofExcept (snapshot.validate result)
    trace.modify (·.push (snapshot, result))
    return .ok result
  let refine := match mode with
    | .disabled => none
    | _ => some (RecordingFile.refine (pure now) path (some lineage) "pool" planner)
  let events ← IO.mkRef #[]
  let .ok #[selected] ← candidates offers planner
      (some fun obs => events.modify (·.push (obs.snapshot, obs.phaseAdvice))) refine
    | throw (IO.userError s!"{label}: expected one checked call")
  let #[(input, effect)] ← events.get | throw (IO.userError "missing observation")
  expect ((← calls.get) == (← trace.get).size) "planner failed before validation"
  let (initial, incumbent) :: rest := (← trace.get).toList | throw (IO.userError "missing incumbent")
  expect (input == hard && initial == hard && incumbent.selected.size == 1) "changed hard snapshot"
  let expected ← match mode, rest with
    | .disabled, [] => do
      expect effect.isNone "unexpected advice"
      pure incumbent
    | .unavailable, [] => do
      expect (effect == some .unavailable) "silent loss of comparison"
      pure incumbent
    | .projected heldA heldB tailB, [(forecast, proposed)] => do
      let dimensions := fun (w : String) (held : Nat) =>
        #[0, 1].map fun slot => (⟨PhaseTelemetry.name w .cpuMilli slot, 1000, held⟩ : Snapshot.Resource)
      let expected : Snapshot := ⟨hard.id ++ "/forecast",
        hard.resources ++ dimensions "A" heldA ++ dimensions "B" heldB,
        #[⟨"1/0", .evaluation, #[⟨"a", "A", #[1,950,950,0,0]⟩, ⟨"b", "B", #[1,0,0,950,tailB]⟩]⟩]⟩
      expect (forecast == expected) "unexpected projection or changed offers"
      -- Files stay fixed during this comparison and its diagnostic replay.
      let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
      let feed ← Baseline.generate (pure now) raw
      let replay := feed.report
      let files ← IO.ofExcept (raw.getObjValAs? (Array System.FilePath) "recordings")
      let rows ← RecordingForecast.readHistory files
      -- HeldLoad.project receives the decoded rows separately.
      let cfg : RecordingForecast.Config := {
        history := replay.history
        grid := ⟨replay.originMs, replay.slotUsec, replay.slots, replay.series, replay.clock⟩
        recordings := #[]
        cutMs := now
        offers := ← IO.ofExcept (raw.getObjValAs? (Array RecordingForecast.Offer) "offers")
        snapshotId := replay.snapshotId
        validUntilMs := replay.validUntilMs }
      let audit := fun input => (RecordingFile.auditCpu cfg rows now .complete hard incumbent now input).isSome
      expect ((feed.checkCoverage .complete).isOk && audit forecast == !clippedA)
        "slot coverage and whole-history CPU replay disagreed"
      let some replay := RecordingForecast.replayCpu cfg rows now .complete hard incumbent now
        | throw (IO.userError "no replay for complete grid")
      let single := replay.retainedCpu? "1/0"
      expect ((single "b").isSome && (single "a").isSome == !clippedA)
        "clipping one recording changed another worker's CPU replay"
      let onlyB := forecast.requests.map fun job =>
        { job with alternatives := job.alternatives.filter (·.machine == "B") }
      expect (!(audit { forecast with requests := #[] }) &&
        !(audit { forecast with requests := onlyB }) &&
        !(audit { forecast with id := forecast.id ++ "/other" }))
        "empty or different planner input passed CPU replay"
      if heldA + 950 > 1000 && heldB + 950 > 1000 then
        expect (proposed.selected.isEmpty && effect == some .declined) "lost work on overload"
        pure incumbent
      else
        let #[pick] := proposed.selected | throw (IO.userError "missed a feasible offer")
        if tailB == 0 then
          let some retained := single pick.alternative.id | throw (IO.userError "missing replay")
          expect (retained.projection == forecast && retained.alternative == pick.alternative)
            "wrong selected replay"
          checkRun cfg retained pick rows now incumbent proposed
        let restored := chosen pick.alternative.id pick.alternative.machine
        expect (effect == some (if restored == incumbent then .preserved else .changed))
          "effect did not describe the projected choice"
        pure restored
    | _, _ => throw (IO.userError s!"{label}: unexpected planner calls")
  IO.ofExcept (hard.validate expected)
  let #[pick] := expected.selected | throw (IO.userError "expected one evaluation")
  let some call := offers.callFor pick.requestId pick.alternative.id | throw (IO.userError "lost call")
  expect (selected == call.val) "wrong original grant call"
  let backend := if solver.isSome then "highs" else "reference"
  let #[first] := incumbent.selected | throw (IO.userError "missing hard selection")
  IO.println s!"{backend} {label} {first.alternative.machine} → {pick.alternative.machine} {repr effect}"

open Hydra.Controller.Planning in
private def checkCalls (solver : Highs.Config) (directory : System.FilePath) (input : Json) : IO Unit := do
  let path := directory / "manifest.json"
  let key : Hydra.Completion.Key := ⟨1, 0⟩
  let a : Hydra.GrantProposal.Call UInt64 UInt64 String := ⟨key, 1, ⟨11, none, "A inputs"⟩⟩
  let b : Hydra.GrantProposal.Call UInt64 UInt64 String := ⟨key, 2, ⟨12, none, "B inputs"⟩⟩
  let bind := fun (offer : Json) (call : Hydra.GrantProposal.Call UInt64 UInt64 String) =>
    offer.setObjVal! "operation" (toJson (toString call.operation))
      |>.setObjVal! "claimant" (toJson (toString call.request.claimant))
      |>.setObjVal! "descriptor" (toJson call.request.descriptor)
  let one := bind onA a
  let two := bind onB b
  let raw := input.setObjVal! "domain" (toJson "reserved")
    |>.setObjVal! "ledger" (toJson "instance")
    |>.setObjVal! "pool" (toJson "pool")
    |>.setObjVal! "offers" (toJson #[one, two])
  let lineage : Hydra.Completion.LedgerLineage := ⟨"reserved", "instance", pure ()⟩
  let captureFor := fun descriptor => do
    let second := { b with request := { b.request with descriptor } }
    IO.ofExcept (Offers.capture hard.id hard.resources #[⟨key, .evaluation,
      #[⟨⟨"a", "A", #[1]⟩, a, rfl⟩, ⟨⟨"b", "B", #[1]⟩, second, rfl⟩]⟩])
  let projected ← IO.mkRef (none : Option Snapshot)
  let runAt (before : Nat) (manifest : Json) (descriptor : String) (changed : Bool) (expectedCalls after : Nat)
      (expectedReads : Option Nat) (onFirstRead : IO Unit) : IO Unit := do
    IO.FS.writeFile path manifest.compress
    let capture ← captureFor descriptor
    expect (capture.snapshot == hard) "grant inputs escaped into the planner snapshot"
    projected.set none
    let calls ← IO.mkRef 0
    let plan : DurableQueue.Planner := fun snapshot => do
      calls.modify (· + 1)
      if (← calls.get) == 2 then projected.set (some snapshot)
      pure snapshot.plan
    let reads ← IO.mkRef 0
    let clock : IO Nat := do
      reads.modify (· + 1)
      if (← reads.get) == 1 then onFirstRead
      return if (← calls.get) == 2 then after else before
    let effect ← IO.mkRef (none : Option PhaseAdvice.Effect)
    let refine := RecordingFile.refine clock path (some lineage) "pool" plan
    let .ok #[selected] ← candidates capture plan
        (some fun obs => effect.set obs.phaseAdvice) (some refine)
      | throw (IO.userError "recording comparison lost the checked plan")
    expect (selected == (if changed then b else a) && (← calls.get) == expectedCalls)
      "recording comparison ignored the local binding or missed a supported placement"
    if let some count := expectedReads then
      expect ((← reads.get) == count && (← effect.get) == some (if changed then .changed else .unavailable))
        "unexpected decision clock count or comparison effect"
  let runTrial := runAt 120
  let trial := fun manifest descriptor changed calls after =>
    runTrial manifest descriptor changed calls after none (pure ())
  let unavailable := fun manifest reads =>
    runTrial manifest "B inputs" false 1 120 (some reads) (pure ())
  let check := fun manifest descriptor changed =>
    trial manifest descriptor changed (if changed then 2 else 1) 120
  let deadline := fun manifest => do
    let fields ← IO.ofExcept (Json.getObj? manifest)
    trial (.obj (fields.erase "validUntilMs")) "B inputs" false 1 120
    -- Change only the reading after the projected planner has returned.
    trial manifest "B inputs" true 2 199
    trial manifest "B inputs" false 2 200
    trial manifest "B inputs" false 2 119
  check raw "B inputs" true
  deadline raw
  -- All offered destinations have a complete first slot when aligned at zero.
  let aligned := #[one, two].map fun item => item.setObjVal! "offsetUsec" (toJson 0)
  let files ← #[left, right].mapM fun row => do
    let dest := directory / (row.profile.citation.worker ++ "-aligned.json")
    IO.FS.writeFile dest (toJson { row with offsetUsec := 0 }).compress
    return dest
  let single := (grid #[cpu "A" #[some 100], cpu "B" #[some 600]]).setObjVal! "slots" (toJson 1)
  let strict := raw.setObjVal! "coverage" (toJson "complete")
    |>.setObjVal! "grid" single |>.setObjVal! "recordings" (toJson files) |>.setObjVal! "offers" (toJson aligned)
  check strict "B inputs" true
  let complete ← RecordingForecast.generate (← IO.ofExcept (fromJson? strict))
  let noWitness := { complete with report.observed := #[] }
  let hardPlan ← IO.ofExcept (PhaseAdvice.firstFit hard)
  let compared ← Measured.compareCovered .complete (fun _ => pure ()) (pure 120)
    lineage (fun snapshot => pure snapshot.plan) hard hardPlan noWitness 120
  expect (compared.result == (chosen "b" "B", some .changed))
    "comparison required an observation witness"
  let synthetic := (toJson complete).setObjVal! "observed" (Json.arr #[])
  let admission := directory / "synthetic.json"
  IO.FS.writeFile admission synthetic.compress
  let advisory ← DurableQueue.refineForecastAt (pure 120) (some admission)
    (fun snapshot => pure snapshot.plan) hard hardPlan
  expect (advisory.result == (chosen "b" "B", some .changed))
    "cached file required an observation witness"
  let #[first, second] := complete.report.resources
    | throw (IO.userError "expected two aligned resources")
  for resources in [#[first, first], #[second, first]] do
    let changed := { complete with report.resources := resources }
    let .error (.incomplete 2 2) := changed.checkCoverage .complete
      | throw (IO.userError "matching counts concealed a repeated or misplaced dimension")
  -- Both destinations have full baselines and counters, including B's
  -- measured zero. Delay only B by one microsecond on either timeline.
  let early := directory / "early.json"
  let late := directory / "late.json"
  IO.FS.writeFile early (toJson { recording "A" #[some 95, some 95] with offsetUsec := 0 }).compress
  for (lag, offset) in [(0, 0), (1, 0), (0, 1)] do
    IO.FS.writeFile late (toJson { recording "B" #[some 0, some 0] with offsetUsec := lag }).compress
    let delayed := aligned.set! 1 (aligned[1]!.setObjVal! "offsetUsec" (toJson offset))
    let test := strict.setObjVal! "recordings" (toJson #[early, late])
      |>.setObjVal! "offers" (toJson delayed)
    let both := grid #[cpu "A" #[some 100, some 100], cpu "B" #[some 600, some 600]]
    let longer := test.setObjVal! "grid" (both.setObjVal! "slots" (toJson 2))
    let timely := lag + offset == 0
    check longer "B inputs" timely
    -- These files stay fixed through callback and replay. The diagnostic
    -- uses the supplied history and the same comparison clock reading.
    let cfg ← IO.ofExcept (fromJson? (α := RecordingForecast.Config) longer)
    let history ← RecordingForecast.readHistory cfg.recordings
    let initial ← IO.ofExcept hard.plan
    let audit := fun mode id => (RecordingForecast.replayCpu cfg history 120 mode hard initial 120).bind
      fun replay => replay.retainedCpu? "1/0" id
    let names := Planning.RecordingFile.gridNames cfg
    expect ((Array.range 2).all fun i => Planning.RecordingFile.identifiesCpu names "A" i &&
      Planning.RecordingFile.identifiesCpu names "B" i) "ambiguous projected CPU name"
    if timely then
      let some busy := audit .complete "a" | throw (IO.userError "lost measured CPU")
      let some idle := audit .complete "b" | throw (IO.userError "lost measured idle")
      expect ((← projected.get) == some busy.projection && idle.projection == busy.projection &&
        busy.alternative.charges == #[1,950,950,0,0] && idle.alternative.charges == #[1,0,0,0,0] &&
        busy.rate? 0 == some 950 && busy.rate? 1 == some 950 && idle.rate? 1 == some 0)
        "retained rates differ from the actual second planner input"
    else
      expect ((audit .common "a").isNone && (audit .common "b").isNone)
        "a dropped early slot was counted as a complete CPU history"
    check (longer.setObjVal! "coverage" (toJson "common")) "B inputs" true
    check (test.setObjVal! "coverage" (toJson "common")) "B inputs" timely
    let feed ← RecordingForecast.generate (← IO.ofExcept (fromJson? longer))
    expect (feed.required.size == 4 && feed.report.resources.size == (if timely then 4 else 2))
      "late alignment must remove the first slot on both workers"
  check (raw.setObjVal! "coverage" (toJson "common")) "B inputs" true
  for mode in [toJson "complete", toJson "unknown", Json.null] do
    check (raw.setObjVal! "coverage" mode) "B inputs" false
  check raw "other inputs" false
  check (raw.setObjVal! "offers" (toJson #[one])) "B inputs" false
  check (raw.setObjVal! "ledger" (toJson "older")) "B inputs" false
  check (raw.setObjVal! "offers" (toJson #[one, two.setObjVal! "claimant" (toJson "13")])) "B inputs" false
  check (raw.setObjVal! "validUntilMs" (toJson 120)) "B inputs" false
  check (raw.setObjVal! "recordings" (toJson #[directory / "a.json"])) "B inputs" false
  -- Read both histories and population pairs before taking the cut at
  -- 120 ms. Last samples at 119 ms consume 1000 us of each budget.
  let workers := #["A", "B"]
  let file := fun (w : String) => directory / (w ++ "-load.json")
  let meter := fun (w : String) => Json.mkObj [
    ("worker", toJson w), ("clockId", toJson ("boot-" ++ w)), ("incarnation", toJson w),
    ("scope", toJson (⟨"meter", w, .resourceGroup, none⟩ : Hydra.Usage.PhaseProfile.Scope))]
  let sample := fun (w : String) (last : Option Nat) (atMs : Nat) => Id.run do
    let start := if w == "A" then 1000 else 200000
    let reading := fun (t : Nat) (n : Option Nat) => Json.mkObj [
      ("incarnation", toJson w), ("clockUsec", toJson t), ("cpuUsec", toJson n)]
    return Json.mkObj [("meter", meter w), ("lastAtMs", toJson atMs),
      ("first", reading start (some 0)), ("last", reading (start + 100) last)]
  let bindings := workers.map fun w => Json.mkObj [("sample", toJson (file w)), ("expected", meter w),
    ("maxAgeUsec", toJson 1100), ("persistUsec", toJson 1200)]
  let budgets := workers.map fun w => Json.mkObj [("worker", toJson w), ("metric", toJson "cpuMilli"),
    ("limit", toJson 1000), ("measurement", toJson (⟨.resourceGroup, none⟩ : Measurement))]
  let baseline := Json.mkObj [("bindings", toJson bindings), ("budgets", toJson budgets),
    ("slotUsec", toJson 100), ("slots", toJson 5)]
  let fields ← IO.ofExcept raw.getObj?
  let old := (Json.obj ((fields.erase "grid").erase "cutMs")).setObjVal! "baseline" baseline
  let metered := old.setObjVal! "offers" (toJson (#[one, two].map fun item =>
    item.setObjVal! "maxAgeMs" (toJson 30)))
  IO.FS.writeFile (file "A") (sample "A" (some 10) 119).compress
  check metered "B inputs" false
  IO.FS.writeFile (file "B") (sample "B" (some 0) 119).compress
  check metered "B inputs" true
  -- Even an unselected history file must decode before the decision clock.
  let extra := #[directory / "a.json", directory / "b.json", directory / "missing.json"]
  for manifest in [raw, metered] do
    unavailable (manifest.setObjVal! "recordings" (toJson extra)) 0
  -- A missing counter in a decoded pair reaches the cut. A measured zero permits B.
  IO.FS.writeFile (file "B") (sample "B" none 119).compress
  unavailable metered 1
  let zero := (sample "B" (some 0) 119).compress
  IO.FS.writeFile (file "B") zero
  -- Overwrite both files as the first clock call begins. This comparison uses
  -- the earlier reads. The next two calls encounter each malformed file in turn.
  let historyB := directory / "b.json"
  let original ← IO.FS.readFile historyB
  runTrial metered "B inputs" true 2 120 (some 3) do
    IO.FS.writeFile historyB "{"
    IO.FS.writeFile (file "B") "{"
  IO.FS.writeFile (file "B") zero
  unavailable metered 0
  IO.FS.writeFile historyB original
  IO.FS.writeFile (file "B") "{"
  unavailable metered 0
  IO.FS.writeFile (file "B") zero
  deadline metered
  check (metered.setObjVal! "coverage" (toJson "complete")) "B inputs" false
  check old "B inputs" false
  for clock in [Json.null, toJson "running"] do
    check (metered.setObjVal! "baseline" (baseline.setObjVal! "clock" clock)) "B inputs" false
  let mixed := budgets.map fun item => item.setObjVal! "held" (toJson #[0])
  check (metered.setObjVal! "baseline" (baseline.setObjVal! "budgets" (toJson mixed))) "B inputs" false
  check metered "other inputs" false
  check (raw.setObjVal! "baseline" baseline) "B inputs" false
  let feed ← Baseline.generate (pure 120) metered
  expect (feed.cutMs == 120 && feed.report.originMs == 120 &&
    feed.report.resources.map (·.held) == #[100, 0] &&
    feed.alignment.map (·.observedEndUsec) == #[400, 400])
    "metered comparison used the wrong cut, persistence horizon or phase alignment"
  for bad in [sample "B" none 119, sample "B" (some 0) 118, sample "B" (some 0) 121,
      sample "A" (some 0) 119] do
    IO.FS.writeFile (file "B") bad.compress
    check metered "B inputs" false
  -- Read the collector's own envelopes, including their wall timestamps.
  -- Both sources stop on a changed incarnation after two full intervals.
  let collect (worker : String) (step : Nat) : IO Recording := do
    let incarnation := "capture-" ++ worker
    let index ← IO.mkRef 0
    let source : Hydra.Usage.PhaseSampler.Source := {
      execution := ⟨"history", "past", "observed-" ++ worker⟩
      incarnation, worker, workKey := "jobs", kind := .evaluation
      scope := ⟨"meter", "group-" ++ worker, .resourceGroup, some .charged⟩
      clock := .elapsed
      read := do
        let i ← index.get
        index.set (i + 1)
        return some ⟨if i < 3 then incarnation else "replacement",
          500 + i * 100, some (70 + i * step), none, none⟩ }
    let some row ← collectFrom source .postSpawn 500 4 (pure ())
      | throw (IO.userError "collector lost the measured prefix")
    expect (row.stopped == .sourceUnavailable && row.offsetUsec == 0 &&
      row.profile.points.map (·.cpuUsec) == #[some step, some step])
      "collector crossed an incarnation boundary"
    return row
  let busy ← collect "A" 95
  let idle ← collect "B" 0
  let cut := max busy.profile.citation.recordedAtMs idle.profile.citation.recordedAtMs + 1
  let target := fun (now : Nat) id row call =>
    (bind (offer id row) call).setObjVal! "offsetUsec" (toJson 0)
      |>.setObjVal! "maxAgeMs" (toJson (now - row.profile.citation.recordedAtMs))
  let targets := fun now => toJson #[target now "a" busy a, target now "b" idle b]
  let sourceA := directory / "collected-A.json"
  let sourceB := directory / "collected-B.json"
  let write := fun (path : System.FilePath) (row : Recording) => IO.FS.writeFile path (toJson row).compress
  write sourceA busy
  write sourceB idle
  IO.FS.writeFile (file "A") (sample "A" (some 10) cut).compress
  IO.FS.writeFile (file "B") (sample "B" (some 0) cut).compress
  let observed := metered.setObjVal! "coverage" (toJson "complete")
    |>.setObjVal! "baseline" (baseline.setObjVal! "slots" (toJson 2))
    |>.setObjVal! "validUntilMs" (toJson (cut + 10))
    |>.setObjVal! "recordings" (toJson #[sourceA, sourceB])
    |>.setObjVal! "offers" (targets cut)
  let revised := { idle with profile.points := #[⟨100, some 0, none, none⟩, ⟨100, some 101, none, none⟩] }
  -- Reuse the first measured interval of A's past recording as its
  -- competing load. The checks cannot identify physical overlap.
  let sharedMeter := (meter "A").setObjVal! "scope" (toJson busy.profile.scope)
    |>.setObjVal! "incarnation" (toJson busy.profile.citation.build)
  let shared := fun (age persist : Nat) =>
    let policy := bindings[0]!.setObjVal! "expected" sharedMeter
      |>.setObjVal! "maxAgeUsec" (toJson age) |>.setObjVal! "persistUsec" (toJson persist)
    observed.setObjVal! "baseline" ((baseline.setObjVal! "slots" (toJson 2))
      |>.setObjVal! "bindings" (toJson #[policy, bindings[1]!]))
  let publishPair := fun (incarnation : String) (last : Option Nat) => do
    let start : Hydra.Usage.PhaseSampler.Reading :=
      ⟨busy.profile.citation.build, 500, some 70, none, none⟩
    let finish : Hydra.Usage.PhaseSampler.Reading := ⟨incarnation, 600, last, none, none⟩
    IO.FS.writeFile (file "A") (Json.mkObj [("meter", sharedMeter), ("lastAtMs", toJson (cut - 1)),
      ("first", toJson start), ("last", toJson finish)]).compress
  let deny := fun config => runAt cut config "B inputs" false 1 cut (some 1) (pure ())
  publishPair "capture-A" (some 165)
  runAt cut (shared 1100 1200) "B inputs" true 2 cut (some 3) (pure ())
  let some predicted ← projected.get | throw (IO.userError "missing paired forecast")
  let #[_, x, y, _, _] := predicted.resources | throw (IO.userError "wrong paired grid")
  let #[job] := predicted.requests | throw (IO.userError "wrong paired request")
  let #[candidate, _] := job.alternatives | throw (IO.userError "wrong paired offers")
  expect (x.held == 950 && y.held == 950 && candidate.charges == #[1,950,950,0,0])
    "held and proposed CPU did not count the common interval"
  deny (shared 1099 1200)
  deny (shared 1100 1199)
  for (id, value) in [("capture-A", none), ("capture-A", some 69), ("replacement", some 165)] do
    publishPair id value
    deny (shared 1100 1200)
  IO.FS.writeFile (file "A") (sample "A" (some 10) cut).compress
  -- Replace the file as the reader takes its cut. Only the next comparison
  -- sees the revision, although both versions have the same citation.
  runAt cut observed "B inputs" true 2 cut (some 3) (write sourceB revised)
  let originalPlan ← projected.get
  runAt cut observed "B inputs" false 2 cut none (pure ())
  let rates := fun (snapshot : Option Snapshot) => do
    let job ← (← snapshot).requests[0]?
    return (← job.alternatives[1]?).charges
  expect (rates originalPlan == some #[1,0,0,0,0] && rates (← projected.get) == some #[1,0,0,0,1010])
    "same citation concealed a different second-slot charge"
  let refuse := fun manifest now => runAt now manifest "B inputs" false 1 now (some 1) (pure ())
  let firstCopy := directory / "first-copy.json"
  write firstCopy idle
  refuse (observed.setObjVal! "recordings" (toJson #[sourceA, sourceB, firstCopy])) cut
  write sourceB idle
  -- Keep the live pair fresh while aging the recording beyond its inclusive limit.
  IO.FS.writeFile (file "A") (sample "A" (some 10) (cut + 1)).compress
  IO.FS.writeFile (file "B") (sample "B" (some 0) (cut + 1)).compress
  refuse observed (cut + 1)
  runAt (cut + 1) (observed.setObjVal! "offers" (targets (cut + 1)))
    "B inputs" true 2 (cut + 1) (some 3) (pure ())

  -- Exercise both choices without assuming a common tie-break. Keep the
  -- retained histories and offer bindings fixed throughout each comparison.
  let other ← collect "B" 95
  let now := max cut (other.profile.citation.recordedAtMs + 1)
  write sourceB other
  let manifest := observed.setObjVal! "validUntilMs" (toJson (now + 10))
    |>.setObjVal! "offers" (toJson #[target now "a" busy a, target now "b" other b])
  -- The synthetic cut is one millisecond past both historical captures.
  IO.sleep 2
  let capture ← captureFor b.request.descriptor
  let load := fun worker n => IO.FS.writeFile (file worker) (sample worker (some n) now).compress
  for backend in [none, some solver] do
    IO.FS.writeFile path manifest.compress
    let run := checkComparison false backend path lineage capture now
    load "A" 10
    load "B" 5
    run "without" .disabled
    run "only B fits" (.projected 100 50)
    write sourceB { other with
      profile.points := #[⟨100, some 95, none, none⟩, ⟨100, some 0, none, none⟩] }
    run "busy then idle" (.projected 100 50 0)
    write sourceB other
    -- Keep the two visible slots unchanged and append a busier interval
    -- to A alone. Checking the winning B would miss A's unscored tail.
    write sourceA { busy with profile.points := busy.profile.points.push ⟨100, some 150, none, none⟩ }
    checkComparison true backend path lineage capture now "A clipped" (.projected 100 50)
    write sourceA busy
    load "A" 5
    load "B" 10
    run "only A fits" (.projected 50 100)
    run "without" .disabled
    load "B" 5
    run "tie" (.projected 50 50)
    load "A" 10
    load "B" 10
    run "neither fits" (.projected 100 100)
    load "B" 5
    IO.FS.writeFile (file "A") (sample "A" (some 10) (now - 2)).compress
    run "old pair" .unavailable
    IO.FS.writeFile (file "A") (sample "A" none now).compress
    run "missing CPU" .unavailable
    let reset := sample "A" (some 10) now
    let first ← IO.ofExcept (reset.getObjVal? "first")
    IO.FS.writeFile (file "A") (reset.setObjVal! "first" (first.setObjVal! "cpuUsec" (toJson 11))).compress
    run "counter reset" .unavailable
    let changed := first.setObjVal! "incarnation" (toJson "other")
    IO.FS.writeFile (file "A") (reset.setObjVal! "first" changed).compress
    run "replaced meter" .unavailable
    IO.FS.removeFile (file "A")
    run "missing pair" .unavailable
    load "A" 10
    let later := checkComparison false backend path lineage capture (now + 1)
    later "old recording" .unavailable
    let renewed := toJson #[target (now + 1) "a" busy a, target (now + 1) "b" other b]
    IO.FS.writeFile path (manifest.setObjVal! "offers" renewed).compress
    later "inclusive age" (.projected 100 50)

-- Complete coverage asks whether all configured slots survived. It does
-- not ask whether those slots cover the recording used for CPU accounting.
private def checkSpan : IO Unit := do
  let replay (later slots : Nat) : IO RecordingForecast.Report := do
    let row := { left with offsetUsec := 0, profile.points :=
      #[⟨10, some 0, none, none⟩, ⟨10, some later, none, none⟩] }
    let selection : Selection := ⟨"A", "jobs", .evaluation, left.profile.citation,
      left.profile.execution, .postSpawn, 5⟩
    let scope : Hydra.Usage.PhaseProfile.Scope := ⟨"meter", "group-A", .resourceGroup, some .charged⟩
    expect (row.profile.cpuFor scope .elapsed selection.execution .evaluation "A" "jobs" == some later)
      "wrong CPU for the measured segment"
    let series := cpu "A" (Array.replicate slots (some 0))
    let config : RecordingForecast.Config := ⟨"history", ⟨100, 10, slots, #[series], some .elapsed⟩,
      #[], 95, #[⟨"1/0", "a", 0, selection⟩], none, none⟩
    let feed ← IO.ofExcept (RecordingForecast.project config (byCitation #[row]) 100)
    let single : Snapshot := ⟨hard.id, hard.resources, #[⟨"1/0", .evaluation, #[⟨"a", "A", #[1]⟩]⟩]⟩
    let retained := (RecordingForecast.replayCpu config #[row] 100 .common single
      (chosen "a" "A") 100).bind (·.retainedCpu? "1/0" "a")
    expect (retained.isSome == (slots == 2)) "grid did not tile the recorded CPU span"
    if slots == 2 then
      -- Drop the idle slot and reuse its name and zero charge in the
      -- hard prefix. The remaining CPU slot still permits comparison.
      let clipped := {config with grid.series := #[{series with held := #[none, some 0]}]}
      let collision : Snapshot := ⟨single.id, #[⟨PhaseTelemetry.name "A" .cpuMilli 0, 1, 0⟩],
        #[⟨"1/0", .evaluation, #[⟨"a", "A", #[0]⟩]⟩]⟩
      let start ← IO.ofExcept collision.plan
      let partialFeed ← IO.ofExcept (RecordingForecast.project clipped (byCitation #[row]) 100)
      let comparison ← IO.ofExcept (PhaseAdvice.prepare collision start
        (partialFeed.report.forecast collision.id (some 100)))
      let audit := (RecordingForecast.replayCpu clipped #[row] 100 .common collision start 100).bind
        (·.retainedCpu? "1/0" "a")
      expect (comparison.projection.isSome && audit.isNone) "hard zero replaced missing CPU slot"
    expect (feed.alignment.map (·.alignedUsec) == #[0] &&
      feed.alignment.map (·.observedEndUsec) == #[20] &&
      feed.report.observed.map (·.trackedUsec) == #[20]) "lost the recording span"
    return feed
  let short ← replay 10 1
  let idle ← replay 0 1
  expect ((short.checkCoverage .complete).isOk && short.report.issues.isEmpty &&
    (idle.checkCoverage .complete).isOk && toJson short == toJson idle &&
    short.report.offers.map (·.charges) == #[#[0]])
    "one slot should hide the later CPU increment"
  let exact ← replay 10 2
  expect ((exact.checkCoverage .complete).isOk && exact.report.issues.isEmpty &&
    exact.report.offers.map (·.charges) == #[#[0, 1000]]) "exact grid lost the second interval"
  let long ← replay 10 3
  let .error (.incomplete 3 2) := long.checkCoverage .complete
    | throw (IO.userError "expected only two of three slots to be covered")
  expect ((long.checkCoverage .common).isOk && long.report.offers.map (·.charges) == #[#[0, 1000]] &&
    long.report.issues.any (·.dimension == some (PhaseTelemetry.name "A" .cpuMilli 2)))
    "unmeasured tail changed the two covered slots"

-- Replay the two meter contracts through collection and the aligned
-- projector. A third, synthetic source can actually observe runnable zero.
private def endpointGauges : IO Unit := do
  let capture := fun (scope : Hydra.Usage.PhaseProfile.Scope) (runnable : Option Nat) => do
    let samples : Array Hydra.Usage.PhaseSampler.Reading := #[
      ⟨"child", 500, some 7, none, some 999⟩,
      ⟨"child", 600, some 7, none, some 17⟩,
      ⟨"child", 700, some 57, runnable, some 0⟩,
      ⟨"replacement", 800, some 57, some 1000, some 999⟩]
    let next ← IO.mkRef 0
    let source : Hydra.Usage.PhaseSampler.Source := {
      execution := ⟨"history", "1", "start"⟩
      incarnation := "child", worker := "A", workKey := "jobs", scope, clock := .elapsed
      read := do
        let i ← next.get
        next.set (i + 1)
        return samples[i]? }
    let some row ← collectFrom source .launch 500 4 (pure ())
      | throw (IO.userError "missing realization recording")
    expect (row.stopped == .sourceUnavailable && row.profile.points.size == 2)
      "replacement contributed a gauge"
    return row
  let process ← capture ⟨"process", "child", .process, some .physicalFootprint⟩ none
  let group ← capture ⟨"group", "unit", .resourceGroup, some .charged⟩ none
  let measured ← capture ⟨"probe", "child", .process, some .physicalFootprint⟩ (some 0)
  let charges := fun (row : Recording) (worker : String) (metric : Metric)
      (basis : Measurement) (width : Nat) =>
    let offer : RecordingForecast.Offer := ⟨"1/0", "a", 0,
      ⟨"A", "jobs", .realization, row.profile.citation, row.profile.execution, .launch, 1⟩⟩
    let series : Series := ⟨worker, metric, 1000, #[some 0, some 0], some basis⟩
    let grid : Grid := ⟨row.profile.citation.recordedAtMs, width, 2, #[series], some .elapsed⟩
    (offer.recordedCharges grid row grid.originMs series).map Except.toOption
  let footprint : Measurement := ⟨.process, some .physicalFootprint⟩
  let charged : Measurement := ⟨.resourceGroup, some .charged⟩
  for (row, basis) in [(process, footprint), (group, charged)] do
    expect (charges row "A" .cpuMilli basis 100 == #[some 0, some 500] &&
      charges row "A" .memoryBytes basis 100 == #[some 17, some 0] &&
      charges row "A" .runnableMilli basis 100 == #[none, none] &&
      charges row "B" .runnableMilli basis 100 == #[some 0, some 0])
      "mixed CPU use, endpoint gauges or other-worker zeros"
  expect (charges process "A" .cpuMilli charged 100 == #[none, none] &&
    charges group "A" .cpuMilli footprint 100 == #[none, none] &&
    charges process "A" .memoryBytes { footprint with memoryBasis := some .charged } 100 == #[none, none])
    "crossed measurement domain or byte basis"
  expect (charges measured "A" .runnableMilli footprint 100 == #[none, some 0] &&
    charges measured "A" .runnableMilli footprint 200 == #[none, none])
    "a measured zero filled an overlapping gap"

private def fixture (solver : Highs.Config) (exe : String) (directory : System.FilePath) : IO Unit := do
  checkSpan
  let input ← inputs directory
  checkCalls solver directory input
  let exportPath := directory / "checked.json"
  discard <| run exe exportPath (input.setObjVal! "coverage" (toJson "common"))
  IO.FS.writeFile exportPath (input.setObjVal! "coverage" (toJson "complete")).compress
  let strict ← IO.Process.output { cmd := exe, args := #[exportPath.toString] }
  expect (strict.exitCode != 0 && strict.stdout.isEmpty && strict.stderr.contains "incomplete recording grid")
    "strict forecast export published a reduced grid"
  let config : RecordingForecast.Config ← IO.ofExcept (fromJson? input)
  let result ← IO.ofExcept (RecordingForecast.project config (byCitation #[right, left]) 120)
  let report := result.report
  let #[first, second] := report.offers | throw (IO.userError "wrong offer count")
  let #[request] := hard.requests | throw (IO.userError "wrong request count")
  let #[a, b] := request.alternatives | throw (IO.userError "wrong alternative count")
  let distractors := #[{first with machine := b.machine}, {first with kind := .realization},
    {first with request := first.alternative, alternative := first.request}]
  let edited := {report with offers := distractors ++ #[first, second, {first with charges := #[4, 5]}]}
  let price := (edited.forecast hard.id (some 100)).charge
  expect (price request a == some first.charges && price request b == some second.charges &&
    (price request {a with machine := "elsewhere"}).isNone &&
    (price {request with kind := .realization} b).isNone) "incorrect first correlated forecast"
  -- 60 to the proposed marker plus 40 to the first reading. The slot
  -- before it and the unmeasured tail cannot contribute. Slot 2 lacks A's
  -- charge and slot 3 lacks B's baseline. Only slot 1 supports both.
  -- Both charges fit alone. With held load A exceeds 1000 and B exactly fits.
  let dimension := fun worker slot => PhaseTelemetry.name worker .cpuMilli slot
  expect (report.resources == #[⟨dimension "A" 1, 1000, 100⟩, ⟨dimension "B" 1, 1000, 600⟩] &&
    report.offers.map (·.charges) == #[#[950, 0], #[0, 400]] &&
    report.issues.any (·.dimension == some (dimension "A" 2)) &&
    report.issues.any (·.dimension == some (dimension "B" 3)))
    "projection lost known support or filled a gap with zero"
  expect (result.alignment.size == 2 && result.alignment.all fun row =>
      row.offsetUsec == 60 && row.lagUsec == 40 && row.alignedUsec == 100 && row.observedEndUsec == 400 &&
      row.reference == .postSpawn && row.stopped == .sampleLimit)
    "recorded lag, placement offset or observation stop lost"
  expect (report.observed.map (·.execution) == #[some left.profile.execution, some right.profile.execution] &&
    report.observed.all (fun row => row.acquiredAtMs == 120 && row.trackedUsec == 300))
    "acquisition, tracked duration or historical occurrence lost"
  let raw ← run exe (directory / "config.json") input
  let expected := toJson result
  for key in ["resources", "offers", "alignment", "issues", "snapshotId", "originMs", "validUntilMs", "cutMs"] do
    expect ((← IO.ofExcept (raw.getObjVal? key)) == (← IO.ofExcept (expected.getObjVal? key)))
      s!"file replay changed {key}"
  checkPlanner directory raw
  -- A measured zero restores slot 2 on both destinations.
  let zero := recording "A" #[some 95, some 0, some 80]
  let more ← IO.ofExcept (RecordingForecast.project config (byCitation #[zero, right]) 120)
  expect (more.report.resources.map (·.name) ==
      #[dimension "A" 1, dimension "A" 2, dimension "B" 1, dimension "B" 2] &&
    more.report.offers.map (·.charges) == #[#[950, 0, 0, 0], #[0, 0, 400, 500]])
    "a measured zero was treated as missing support"
  -- Equal CPU totals do not determine the within-interval burst.
  let checkRates (points : Array Point) (a b : Nat) : IO Unit := do
    let changed := { left with profile := { left.profile with points } }
    let projected ← IO.ofExcept (RecordingForecast.project config (byCitation #[changed, right]) 120)
    expect (projected.report.offers.map (·.charges) == #[#[a, b, 0, 0], #[0, 0, 400, 500]])
      "CPU slot rates lost interval alignment or upward rounding"
  checkRates #[⟨200, some 100, none, none⟩] 500 500
  checkRates #[⟨100, some 100, none, none⟩, ⟨100, some 0, none, none⟩] 1000 0
  checkRates #[⟨300, some 100, none, none⟩] 334 334
  rejectionCases input
  malformed exe directory
  legacy exe directory

def main (args : List String) : IO Unit := do
  let [exe, solver, timeout] := args | throw (IO.userError "expected hydra-phase-forecast, highs and timeout")
  endpointGauges
  IO.FS.withTempDir (fixture ⟨solver, timeout, 5000⟩ exe)
