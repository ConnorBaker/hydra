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

private def solution (values : String) : String :=
  s!"Model status\nOptimal\n\n# Primal solution values\nFeasible\nObjective 2\n# Columns 3\n{values}\n# Rows 5\n"

private def optimum (config : Highs.Config) (snapshot : Snapshot) : IO Snapshot.Plan := do
  let .ok (.candidate result .optimal) ← Highs.solve config snapshot
    | throw (IO.userError s!"expected an optimal HiGHS candidate for {snapshot.id}")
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

def main : List String → IO Unit
  | [solver, timeout] => do
    let snapshot := exampleSnapshot
    let config : Highs.Config := ⟨solver, timeout, 1500⟩
    checkPhases config
    let firstFit ← IO.ofExcept snapshot.plan
    require (firstFit.selected.size == 1) "the control policy should realize only the large offer"
    let .ok (.candidate result .optimal) ← Highs.solve config snapshot
      | throw (IO.userError "pinned HiGHS failed to supply an optimal candidate")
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
