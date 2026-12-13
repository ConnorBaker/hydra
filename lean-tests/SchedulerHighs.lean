import Hydra.Scheduler.Highs
import Hydra.Scheduler.PhaseAdvice

open Hydra.Scheduler

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def request (id : String) (kind : Snapshot.Kind) (charge : Array Nat) : Snapshot.Request :=
  ⟨id, kind, #[⟨"candidate", "worker-A", charge⟩]⟩

private def exampleSnapshot : Snapshot :=
  ⟨"two fit", #[⟨"cpu", 4, 1⟩, ⟨"memory", 8, 2⟩], #[
    request "large" .realization #[3, 6],
    request "evaluate" .evaluation #[1, 3],
    request "realize" .realization #[2, 3]
  ]⟩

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
    checkPhases config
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
