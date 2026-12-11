import Hydra.Scheduler.Highs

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

def main : List String → IO Unit
  | [solver, timeout] => do
    let snapshot := exampleSnapshot
    let config : Highs.Config := ⟨solver, timeout, 1500⟩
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
    IO.println "HiGHS selected a larger exact placement and preserved distinct solver outcomes"
  | _ => throw (IO.userError "expected pinned HiGHS and timeout executables")
