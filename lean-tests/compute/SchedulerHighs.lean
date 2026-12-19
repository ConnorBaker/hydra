import HydraPlacementHighs.Highs
import HydraPlanning.PhaseTelemetry.Advice
import HydraPlanning.HeldLoad
import HydraPlanning.RecordingForecast.Coverage

open Hydra.Scheduler

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def request (id : String) (kind : Snapshot.Kind) (charge : Array Nat) : Snapshot.Request :=
  ⟨id, kind, #[⟨"candidate", "worker-A", charge⟩]⟩

private def batch (id evalId buildId : String) : Snapshot :=
  ⟨id, #[⟨"cpu", 4, 1⟩, ⟨"memory", 8, 2⟩], #[
    request "large" .realization #[3, 6],
    request evalId .evaluation #[1, 3],
    request buildId .realization #[2, 3]
  ]⟩

private def exampleSnapshot := batch "two fit" "evaluate" "realize"

-- Each observation restores the same residual budget and offers fresh
-- competitors. No grant, completion or release is inferred between calls.
private def checkContention (config : Highs.Config) : IO Unit := do
  for round in [:3] do
    let evalId := s!"evaluate-{round}"
    let buildId := s!"realize-{round}"
    let snapshot := batch s!"round-{round}" evalId buildId
    let first ← IO.ofExcept snapshot.plan
    require ((snapshot.validate first).isOk && first.selected.map (·.requestId) == #["large"])
      "first fit missed the leading request"
    let .ok (.candidate plan _) ← Highs.solve config snapshot
      | throw (IO.userError "missing candidate under repeated contention")
    require ((snapshot.validate plan.val).isOk && plan.val.selected.map (·.requestId) == #[evalId, buildId])
      "expected both fresh competitors to fit together"

private def solution (values : String) (objective : Nat := 2) : String :=
  s!"Model status\nOptimal\n\n# Primal solution values\nFeasible\nObjective {objective}\n# Columns 3\n{values}\n# Rows 5\n"

private def optimum (config : Highs.Config) (snapshot : Snapshot) : IO Snapshot.Plan := do
  let .ok (.candidate result .optimal) ← Highs.solve config snapshot
    | throw (IO.userError s!"expected HiGHS to report Optimal for {snapshot.id}")
  return result.val

-- The first offer consumes all shared scratch space. HiGHS can instead
-- fit both smaller requests, one per machine, in either orientation.
private def phaseSnapshot : Snapshot :=
  ⟨"split", #[⟨"scratch", 4, 0⟩, ⟨"A-slots", 1, 0⟩, ⟨"B-slots", 1, 0⟩], #[
    ⟨"large", .realization, #[⟨"large-A", "A", #[4, 1, 0]⟩]⟩,
    ⟨"evaluate", .evaluation, #[⟨"eval-A", "A", #[1, 1, 0]⟩, ⟨"eval-B", "B", #[1, 0, 1]⟩]⟩,
    ⟨"build", .realization, #[⟨"build-A", "A", #[3, 1, 0]⟩, ⟨"build-B", "B", #[3, 0, 1]⟩]⟩]⟩

-- Evaluation peaks early and realization peaks late. Only their timing
-- differs. There is deliberately no forecast for the deferred request.
private def forecast (earlyA lateA earlyB lateB : Nat) : PhaseAdvice.Forecast where
  snapshotId := phaseSnapshot.id
  dimensions := #[⟨"A-cpu-early", 1, earlyA⟩, ⟨"A-cpu-late", 1, lateA⟩,
                  ⟨"B-cpu-early", 1, earlyB⟩, ⟨"B-cpu-late", 1, lateB⟩]
  charge request offer :=
    match request.id, offer.machine with
    | "evaluate", "A" => some #[1, 0, 0, 0]
    | "evaluate", "B" => some #[0, 0, 1, 0]
    | "build", "A" => some #[0, 1, 0, 0]
    | "build", "B" => some #[0, 0, 0, 1]
    | _, _ => none

private def checkPhases (config : Highs.Config) : IO Unit := do
  let greedy ← IO.ofExcept phaseSnapshot.plan
  require (greedy.selected.map (·.requestId) == #["large"]) "expected a distinct first-fit incumbent"
  let incumbent ← optimum config phaseSnapshot
  let work := incumbent.selected.map (·.requestId)
  require (work == #["evaluate", "build"]) "unexpected hard-capacity optimum"
  -- An absent history or one unmeasured alternative of selected work
  -- prevents the second call. No estimates are needed for "large".
  let complete := forecast 0 1 1 0
  let incomplete := { complete with charge := fun request offer =>
    if offer.id == "build-B" then none else complete.charge request offer }
  for prediction in [{ complete with dimensions := #[], charge := fun _ _ => none }, incomplete] do
    let comparison ← IO.ofExcept (PhaseAdvice.prepare phaseSnapshot incumbent prediction)
    require (comparison.projection.isNone && PhaseAdvice.finish comparison none == incumbent)
      "missing estimates changed the hard incumbent"
  let compareFit := fun (prediction : PhaseAdvice.Forecast) (machines : Array String) => do
    let comparison ← IO.ofExcept (PhaseAdvice.prepare phaseSnapshot incumbent prediction)
    let some projected := comparison.projection
      | throw (IO.userError "missing phase comparison for the incumbent")
    require (projected.requests.map (·.id) == work) "phase comparison reconsidered deferred work"
    let proposed ← optimum config projected
    require (proposed.selected.map (·.alternative.machine) == machines) "unexpected phase optimum"
    let result := PhaseAdvice.finish comparison (some proposed)
    require (result.selected.map (·.requestId) == work && (phaseSnapshot.validate result).isOk)
      "phase comparison changed the work or failed to restore the original hard offers"
    if machines.size == work.size then
      require (result.selected.map (·.alternative.machine) == machines) "phase placement was lost"
    else
      require (result == incumbent) "a partial phase solution displaced the incumbent"
  -- Each has a unique full placement. At least one must differ from the
  -- hard incumbent, regardless of how the solver breaks its tie.
  compareFit (forecast 0 1 1 0) #["A", "B"]
  compareFit (forecast 1 0 0 1) #["B", "A"]
  -- Both early slots are occupied. The build alone fits on B.
  compareFit (forecast 1 1 1 0) #["B"]

-- Each worker has an early job. Only the third job can move. Synthetic
-- histories in separate trials agree on duration, total CPU and peak CPU.
open HeldLoad Hydra.Usage.PhaseRecording in
private def checkHistory (solver : Highs.Config) : IO Unit := do
  let a : Snapshot.Alternative := ⟨"a", "A", #[1, 0]⟩
  let b : Snapshot.Alternative := ⟨"b", "B", #[0, 1]⟩
  let hard : Snapshot := ⟨"history", #[⟨"A slots", 2, 0⟩, ⟨"B slots", 2, 0⟩],
    #[⟨"left", .evaluation, #[a]⟩, ⟨"right", .realization, #[b]⟩, ⟨"job", .evaluation, #[a, b]⟩]⟩
  let plan (choice : Snapshot.Alternative) : Snapshot.Plan :=
    ⟨hard.id, #[⟨"left", .evaluation, a⟩, ⟨"right", .realization, b⟩, ⟨"job", .evaluation, choice⟩]⟩
  let firstFit ← IO.ofExcept hard.plan
  require (firstFit == plan a && (hard.validate firstFit).isOk) "unexpected first-fit placement"
  let incumbent ← optimum solver hard
  require (incumbent == plan a || incumbent == plan b) "expected all three hard requests"
  let workers := #["A", "B"]
  let meter (w : String) : Meter :=
    ⟨w, ⟨"groups", "pool-" ++ w, .resourceGroup, none⟩, "current-" ++ w, "clock-" ++ w⟩
  let samples := workers.map fun w =>
    let m := meter w
    (⟨m, ⟨m.incarnation, 0, some 17, none, none⟩,
      ⟨m.incarnation, 1000, some 517, none, none⟩⟩ : Sample)
  let bindings := workers.map fun w => (⟨meter w, 1000, 1000, 1000⟩ : Binding)
  let budgets := workers.map fun w => (⟨w, .cpuMilli, 1000, ⟨.resourceGroup, none⟩⟩ : Budget)
  let offers := hard.requests.flatMap fun r => r.alternatives.map fun alt =>
    let w := alt.machine
    let id := r.id ++ "-" ++ w
    let kind : Hydra.Usage.PhaseProfile.Kind := if r.kind == .evaluation then .evaluation else .realization
    (⟨r.id, alt.id, 0, ⟨w, r.id, kind, ⟨id, w, r.id, 9⟩,
      ⟨"producer", r.id, id⟩, .launch, 1⟩⟩ : RecordingForecast.Offer)
  let config : Config := ⟨"history", ⟨hard.id, 10, 10, 12, bindings⟩, 500, 2, budgets, offers⟩
  let replay := fun history => do
    let feed ← IO.ofExcept (HeldLoad.project config samples history 10)
    let comparison ← IO.ofExcept (PhaseAdvice.prepare hard incumbent (feed.report.forecast hard.id (some 10)))
    return (feed, comparison)
  let missing := fun rows => do
    let (feed, comparison) ← replay rows
    require (feed.checkCoverage .complete == .error .noCommon && comparison.projection.isNone &&
      PhaseAdvice.finishObserved comparison none == (incumbent, .unavailable))
      "missing history changed the original plan"
  missing #[]
  for late in [a, b] do
    let rows := offers.map fun offer =>
      let s := offer.selection
      let first := if offer.request == "job" && offer.alternative == late.id then 0 else 250
      (⟨⟨s.profile, s.execution, #[⟨500, some first, none, none⟩,
        ⟨500, some (250 - first), none, none⟩], some .elapsed,
        some ⟨"groups", s.profile.build, .resourceGroup, none⟩, s.kind⟩,
        .launch, 0, .sampleLimit⟩ : Recording)
    missing (rows.filter fun row => row.profile.citation.build != "job-" ++ late.machine)
    -- Hold the history, all three requests and their hard charges fixed.
    -- An unchanged counter is measured zero. A reset or a new incarnation
    -- between readings cannot supply the same evidence.
    let zero := samples.map fun s => { s with last := { s.last with cpuUsec := s.first.cpuUsec } }
    let idle ← IO.ofExcept (HeldLoad.project config zero rows 10)
    require ((idle.checkCoverage .complete).isOk &&
      idle.report.resources.map (·.held) == #[0, 0, 0, 0]) "measured idle workers lost coverage"
    let (feed, comparison) ← replay rows
    let some projected := comparison.projection | throw (IO.userError "expected complete comparison")
    require ((feed.checkCoverage .complete).isOk && feed.alignment.size == 4 &&
      feed.report.resources.map (·.held) == #[500, 500, 500, 500] &&
      feed.report.offers.map (·.charges) == #[#[500, 0, 0, 0], #[0, 0, 500, 0],
        if late == a then #[0, 500, 0, 0] else #[500, 0, 0, 0],
        if late == b then #[0, 0, 0, 500] else #[0, 0, 500, 0]])
      "phase or destination lost in historical replay"
    let #[left, right, job] := projected.requests
      | throw (IO.userError "lost projected requests")
    let (#[l], #[r], #[x, y]) := (left.alternatives, right.alternatives, job.alternatives)
      | throw (IO.userError "lost projected alternatives")
    let fits := fun choice => (projected.validate ⟨projected.id,
      #[⟨"left", .evaluation, l⟩, ⟨"right", .realization, r⟩, ⟨"job", .evaluation, choice⟩]⟩).isOk
    require (fits x == (late == a) && fits y == (late == b))
      "expected only the placement avoiding the early peak to fit"
    let reply ← optimum solver projected
    require (reply.selected.map (·.alternative) == #[l, r, if late == a then x else y])
      "HiGHS missed the only full projected placement"
    -- The same measured comparison is valid until 12, exclusively.
    -- Keep both planners' own hard incumbents even if their ties coincide.
    let reference ← IO.ofExcept projected.plan
    let policies := [("first fit", firstFit, reference), ("HiGHS", incumbent, reply)]
    for (label, original, answer) in policies do
      let fresh ← IO.ofExcept (PhaseAdvice.prepare hard original (feed.report.forecast hard.id (some 11)))
      let effect := if plan late == original then PhaseAdvice.Effect.preserved else .changed
      require (fresh.projection == some projected &&
        PhaseAdvice.finishObserved fresh (some answer) == (plan late, effect) &&
        (hard.validate (plan late)).isOk) s!"{label} missed the only full placement"
      IO.println s!"{label} historical replay placed job on {late.machine} ({repr effect})"
    let unavailable := fun (reason : String) forecast => do
      for (label, original, answer) in policies do
        let fallback ← IO.ofExcept (PhaseAdvice.prepare hard original forecast)
        require (fallback.projection.isNone &&
          PhaseAdvice.finishObserved fallback none == (original, .unavailable) &&
          PhaseAdvice.finishObserved fallback (some answer) == (original, .unavailable))
          s!"{reason} changed {label} placement or admitted a stale reply"
    unavailable "expiry" (feed.report.forecast hard.id (some 12))
    let reset := samples.map fun s => { s with last := { s.last with cpuUsec := some 16 } }
    let replaced := samples.map fun s =>
      { s with last := { s.last with incarnation := s.last.incarnation ++ "-new" } }
    for (reason, readings) in [("reset", reset), ("replacement", replaced), ("missing", #[])] do
      -- Keep A measured. Without B there is no common CPU slot for
      -- comparing destinations, even though A's raw samples survive.
      let mixed := samples.extract 0 1 ++ readings.extract 1 2
      let lost ← IO.ofExcept (HeldLoad.project config mixed rows 10)
      require (lost.report.series.map (·.held) == #[#[some 500, some 500], #[none, none]] &&
        lost.checkCoverage .common == .error .noCommon &&
        lost.checkCoverage .complete == .error .noCommon) s!"unexpected coverage after {reason} on B"
      unavailable reason (lost.report.forecast hard.id (some 10))

-- A one-request gap can fit within the solver's relative tolerance.
-- Validate a fixed witness even if a later solver closes the gap.
private def checkGap (config : Highs.Config) : IO Unit := do
  let rows := (Array.range 5).map fun j => (Array.range 40).map fun i =>
    ((j + 1) * (i + 1) * (i + 7) + j * 23 + i * 5 + 3) % 99 + 1
  let resources := rows.mapIdx fun i row =>
    (⟨s!"d{i}", row.toList.sum / 2, 0⟩ : Snapshot.Resource)
  let offer := fun (i : Nat) =>
    (⟨"e", "A", rows.map fun row => row[i]?.getD 0⟩ : Snapshot.Alternative)
  let indices := Array.range 10080
  let snapshot : Snapshot := ⟨"gap", resources,
    indices.map fun i => ⟨toString i, .evaluation, #[offer i]⟩⟩
  let chosen := #[0, 1, 3, 6, 11, 12, 14, 15, 17, 19, 21, 24, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 39]
  let feasible := indices.filter fun i => i ≥ 40 || chosen.contains i
  let witness : Snapshot.Plan := ⟨snapshot.id,
    feasible.map fun i => ⟨toString i, .evaluation, offer i⟩⟩
  IO.ofExcept (snapshot.validate witness)
  require (witness.selected.size == 10063) "unexpected placement witness size"
  match ← Highs.solve config snapshot with
  | .ok (.candidate plan stop) =>
    IO.println s!"HiGHS reported {stop.description} with {plan.val.selected.size} placements, validated witness 10063"
  | .ok (.noIncumbent stop) =>
    unless decide (stop = .timeLimit ∨ stop = .processTimeout) do
      throw (IO.userError s!"unexpected gap model status {stop.description}")
    IO.println s!"HiGHS reported {stop.description} without a candidate, validated witness 10063"
  | .error cause => throw (IO.userError s!"HiGHS gap comparison failed: {repr cause}")

def main : List String → IO Unit
  | [solver, timeout] => do
    let snapshot := exampleSnapshot
    let config : Highs.Config := ⟨solver, timeout, 1500⟩
    checkContention config
    checkPhases config
    checkHistory config
    checkGap config
    let firstFit ← IO.ofExcept snapshot.plan
    require (firstFit.selected.size == 1) "the control policy should realize only the large offer"
    let .ok (.candidate result .optimal) ← Highs.solve config snapshot
      | throw (IO.userError "pinned HiGHS did not report Optimal")
    require (result.val.selected.map (·.requestId) == #["evaluate", "realize"])
      "HiGHS should place both smaller requests under CPU and memory charges"
    require ((snapshot.validate result.val).isOk) "the candidate failed exact capacity validation"

    let limited := "Model status\nTime limit reached\n\n# Primal solution values\nNone\n"
    let .ok (.noIncumbent .timeLimit) := Highs.interpretSolution snapshot limited
      | throw (IO.userError "time limit without an incumbent was misclassified")
    let incumbent := (solution "x0 0\nx1 1\nx2 1").replace "Optimal" "Time limit reached"
    let .ok (.candidate valid .timeLimit) := Highs.interpretSolution snapshot incumbent
      | throw (IO.userError "time limit with a valid incumbent lost its candidate")
    require (valid.val.selected.size == 2) "the time-limited incumbent should keep its placements"
    let infeasible := "Model status\nInfeasible\n\n# Primal solution values\nNone\n"
    let .ok (.noIncumbent .infeasible) := Highs.interpretSolution snapshot infeasible
      | throw (IO.userError "solver infeasibility was misclassified")

    -- A binary dual vector or a later solve cannot fill a missing primal.
    let report := solution "x0 0\nx1 1\nx2 1"
    let crossed := report.replace "# Columns" "# Dual solution values\nFeasible\n# Columns"
    let later := report.replace "# Columns" "# Rows 5\n# Columns"
    for malformed in [crossed, later, report ++ report, solution "x0 1\nx1 0\nx2 0"] do
      let .error (.invalidSolution _) := Highs.interpretSolution snapshot malformed
        | throw (IO.userError "accepted a crossed, duplicate or inconsistent solver report")
    -- A consistent objective and exact feasibility still cannot certify
    -- the solver's status. Both smaller requests fit in place of one.
    let .ok (.candidate smaller .optimal) :=
        Highs.interpretSolution snapshot (solution "x0 1\nx1 0\nx2 0" 1)
      | throw (IO.userError "lost a feasible advisory placement")
    require (smaller.val.selected.size < result.val.selected.size)
      "the synthetic optimum label should admit a plan with more requests"

    let oversized := solution "x0 1\nx1 1\nx2 0"
    let .error (.invalidSolution _) := Highs.interpretSolution snapshot oversized
      | throw (IO.userError "a solver-declared feasible solution exceeded the Hydra capacity")
    for invalid in [solution "x0 0\nx1 1\nx1 0", solution "x0 0.01\nx1 1\nx2 1",
        solution "x0 0\nx1 1", solution "x0 0\nx1 1\nx9 1"] do
      let .error (.invalidSolution _) := Highs.interpretSolution snapshot invalid
        | throw (IO.userError "the checker accepted malformed HiGHS columns")
    let withAlternatives := { snapshot with requests := #[
      request "large" .realization #[3, 6],
      ⟨"evaluate", .evaluation, #[
        ⟨"candidate", "worker-A", #[1, 3]⟩, ⟨"candidate-2", "worker-B", #[1, 3]⟩]⟩] }
    let repeated := solution "x0 0\nx1 1\nx2 1"
    let .error (.invalidSolution _) := Highs.interpretSolution withAlternatives repeated
      | throw (IO.userError "the checker accepted two alternatives for one request")

    let saturated := { snapshot with resources := snapshot.resources.map fun resource =>
      { resource with held := resource.limit } }
    let .ok (.candidate empty .optimal) ← Highs.solve config saturated
      | throw (IO.userError "a saturated model should yield a feasible empty plan")
    require empty.val.selected.isEmpty "a saturated model should leave all requests unselected"
    let noOffers := { snapshot with requests := #[] }
    let .ok (.candidate empty .emptyModel) ← Highs.solve config noOffers
      | throw (IO.userError "an empty model should yield a feasible empty plan")
    require empty.val.selected.isEmpty "an empty model should leave all requests unselected"

    let largeUnits := { snapshot with resources := #[⟨"cpu", 2^53, 0⟩, ⟨"memory", 8, 2⟩] }
    let .error (.outsideNumericDomain "cpu") ← Highs.solve config largeUnits
      | throw (IO.userError "HiGHS accepted a capacity outside its exact input domain")
    let boundary := 2^53 - 1
    let exactUnits : Snapshot :=
      ⟨"integer boundary", #[⟨"bytes", boundary, 0⟩], #[request "build" .realization #[boundary]]⟩
    let .ok (.candidate fit .optimal) ← Highs.solve config exactUnits
      | throw (IO.userError "HiGHS failed at the exact integer boundary")
    require (fit.val.selected.size == 1) "HiGHS omitted the fitting boundary request"
    IO.println "HiGHS changed placements for the same requests and preserved distinct solver outcomes"
  | _ => throw (IO.userError "expected pinned HiGHS and timeout executables")
