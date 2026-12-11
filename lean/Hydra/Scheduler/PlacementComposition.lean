module

public import Hydra.Scheduler.Placement
import all Hydra.Denotation.Capacity
import all Hydra.Denotation.Reservation
import all Hydra.Scheduler.Placement

/-! Feasibility composes through the intermediate reservation state. The
order of offers can change which work a greedy planner selects. -/

namespace Hydra.Scheduler.Placement

open Hydra.Reservation

/-- A sequence of reservation choices is feasible exactly when its two
segments are feasible through the same intermediate reservation state. -/
public theorem feasible_append_iff {Allocation Context Claim Work Resource Quantity : Type*}
    [DecidableEq Allocation] [AddCommMonoid Quantity] [LE Quantity]
    (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
    (authorized eligible : State Allocation Context → Proposal Allocation Claim → Prop)
    (initial final : State Allocation Context)
    (first second : List (Work × Proposal Allocation Claim)) :
    Feasible limit charge authorized eligible initial (first ++ second) final ↔
      ∃ middle, Feasible limit charge authorized eligible initial first middle ∧
        Feasible limit charge authorized eligible middle second final := by
  induction first generalizing initial with
  | nil =>
    constructor
    · intro complete
      exact ⟨initial, .nil initial, complete⟩
    · rintro ⟨_, segment, remaining⟩
      cases segment
      exact remaining
  | cons item first ih =>
    obtain ⟨work, proposal⟩ := item
    constructor
    · intro complete
      cases complete with
      | cons allowed rest =>
        obtain ⟨middle, firstSegment, suffix⟩ := (ih _).mp rest
        exact ⟨middle, .cons allowed firstSegment, suffix⟩
    · rintro ⟨middle, firstSegment, suffix⟩
      cases firstSegment with
      | cons allowed rest => exact .cons allowed ((ih _).mpr ⟨middle, rest, suffix⟩)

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
