module

public import HydraPlacement.Model
public import HydraFoundationAlgebras.MealyLog
import HydraCompletionApi.Reservation

/-!
Check an ordered batch from any planner against the mathematical
placement contract. Validation simulates reservations on the supplied input.
-/

namespace Hydra.Scheduler.Placement

open Hydra.Reservation

variable {Work Allocation Context Claim Resource Quantity : Type*}
variable [DecidableEq Allocation] [AddCommMonoid Quantity] [LE Quantity]
variable (limit : Context → Resource → Quantity)
variable (charge : Context → Allocation → Resource → Quantity)
variable (authorized eligible : State Allocation Context → Proposal Allocation Claim → Prop)

variable [Fintype Resource] [DecidableLE Quantity]
variable [DecidableRel authorized] [DecidableRel eligible]

private def replayReservations (state : State Allocation Context)
    (choices : List (Work × Proposal Allocation Claim)) : Option (State Allocation Context) :=
  Hydra.Semantics.MealyLog.replayOption
    (fun (_, proposal) st =>
      let reservation := st.reserve limit charge authorized eligible proposal
      if reservation.1 then some reservation.2 else none)
    state choices

private theorem replayReservations_iff (initial final : State Allocation Context)
    (choices : List (Work × Proposal Allocation Claim)) :
    replayReservations limit charge authorized eligible initial choices = some final ↔
      Feasible limit charge authorized eligible initial choices final := by
  induction choices generalizing initial with
  | nil =>
    constructor
    · intro same
      cases Option.some.inj same
      exact .nil _
    · intro feasible
      cases feasible
      rfl
  | cons choice rest ih =>
    obtain ⟨work, proposal⟩ := choice
    by_cases allowed : initial.admissible limit charge authorized eligible proposal
    · have accepted := (initial.reserve_succeeds_iff limit charge authorized eligible proposal).mpr
        allowed
      rw [replayReservations, Hydra.Semantics.MealyLog.replayOption_cons]
      simp only [accepted, ↓reduceIte]
      rw [show Hydra.Semantics.MealyLog.replayOption _ _ rest =
          replayReservations limit charge authorized eligible _ rest from rfl,
        ih, initial.reserve_state_of_success limit charge authorized eligible proposal accepted]
      exact ⟨.cons allowed, fun feasible => by cases feasible; assumption⟩
    · have rejected : (initial.reserve limit charge authorized eligible proposal).1 = false :=
        Bool.eq_false_iff.mpr fun accepted => allowed
          ((initial.reserve_succeeds_iff limit charge authorized eligible proposal).mp accepted)
      rw [replayReservations, Hydra.Semantics.MealyLog.replayOption_cons]
      simp only [rejected, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro feasible
      cases feasible
      contradiction

local instance [DecidableEq Claim] : DecidableEq (Proposal Allocation Claim) :=
  fun left right => decidable_of_iff (left.claim = right.claim ∧ left.allocations = right.allocations)
    (by cases left; cases right; simp)

variable [DecidableEq Work]

private def checkOffered [DecidableEq Claim] (items : List (WorkItem Work Allocation Claim))
    (choices : List (Work × Proposal Allocation Claim)) : Bool :=
  choices.all fun choice => items.any fun item =>
    decide (item.work = choice.1 ∧ choice.2 ∈ item.alternatives)

private theorem checkOffered_iff [DecidableEq Claim] (items : List (WorkItem Work Allocation Claim))
    (choices : List (Work × Proposal Allocation Claim)) :
    checkOffered items choices = true ↔
      ∀ choice ∈ choices, ∃ item ∈ items, item.work = choice.1 ∧ choice.2 ∈ item.alternatives := by
  simp [checkOffered, List.all_eq_true, List.any_eq_true]

/-- Validate ordered selections from any planner against the offered alternatives
and current snapshot. Return the same simulated state as replaying their
reservations. This check does not grant authority or change the snapshot. -/
public def validate [DecidableEq Claim] (state : State Allocation Context)
    (items : List (WorkItem Work Allocation Claim)) (choices : List (Work × Proposal Allocation Claim)) :
    Option (State Allocation Context) :=
  if (choices.map Prod.fst).Nodup ∧ checkOffered items choices = true then
    replayReservations limit charge authorized eligible state choices
  else
    none

/-- The validator accepts exactly plans listed in the batch whose selections
are distinct and replay successfully to the returned simulation. -/
public theorem validate_iff [DecidableEq Claim] (initial final : State Allocation Context)
    (items : List (WorkItem Work Allocation Claim)) (choices : List (Work × Proposal Allocation Claim)) :
    validate limit charge authorized eligible initial items choices = some final ↔
      Valid limit charge authorized eligible items initial ⟨choices, final⟩ := by
  unfold validate
  split
  · rename_i passed
    rw [replayReservations_iff]
    exact ⟨fun replay => ⟨replay, passed.1, (checkOffered_iff items choices).mp passed.2⟩,
      fun valid => valid.feasible⟩
  · rename_i failed
    simp
    intro valid
    exact failed ⟨valid.unique, (checkOffered_iff items choices).mpr valid.offered⟩

end Hydra.Scheduler.Placement
