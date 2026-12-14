module

public import HydraPlacement.Placement
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.Reservation
import all HydraPlacement.Placement

/-! The order of offers can change which work a greedy planner selects. -/

namespace Hydra.Scheduler.Placement

open Hydra.Reservation

/-- Two one-slot workers can run both jobs. The flexible job tries the first
worker before the second. When considered first it blocks the job that can
only use the first worker. -/
public theorem reordered_plans_admit_different_work :
    let limit (_ : Unit) (_ : Bool) : ℕ := 1
    let charge (_ : Unit) (allocation : Bool × Bool) (machine : Bool) : ℕ :=
      if allocation.2 = machine then 1 else 0
    let allowed (_ : State (Bool × Bool) Unit) (_ : Proposal (Bool × Bool) Unit) : Prop := True
    letI : DecidableRel allowed := fun _ _ => isTrue trivial
    let initial : State (Bool × Bool) Unit := ⟨∅, ()⟩
    let flexible : WorkItem Bool (Bool × Bool) Unit :=
      ⟨false, [⟨(), [(false, false)]⟩, ⟨(), [(false, true)]⟩]⟩
    let restricted : WorkItem Bool (Bool × Bool) Unit := ⟨true, [⟨(), [(true, false)]⟩]⟩
    (plan limit charge allowed allowed initial [flexible, restricted]).choices.map Prod.fst = [false] ∧
      (plan limit charge allowed allowed initial [restricted, flexible]).choices.map Prod.fst =
        [true, false] := by
  intro limit charge allowed initial flexible restricted
  simp [plan, planFrom, firstAlternative, State.reserve, allowed, charge, flexible, restricted,
    initial, limit, List.findSome?, Finset.sum_insert, Capacity.checkWithinCapacity_eq_true_iff,
    Capacity.withinCapacity, Capacity.load]

end Hydra.Scheduler.Placement
