module

public import Hydra.Scheduler.Placement.Validation

/-!
Plan a finite batch against one reservation snapshot. The caller orders work
and its candidate placements. The executable reference planner takes the
first admissible alternative for each work identity and carries the simulated
load into subsequent decisions. Resource types can include time slots.

A plan makes no durable reservation. Recheck its proposals at the authority
against the current state before dispatch. Greedy selection supplies no
optimality or service guarantee.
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

private def firstAlternative (state : State Allocation Context)
    (alternatives : List (Proposal Allocation Claim)) :
    Option (Proposal Allocation Claim × State Allocation Context) :=
  alternatives.findSome? fun proposal =>
    let reservation := state.reserve limit charge authorized eligible proposal
    if reservation.1 then some (proposal, reservation.2) else none

private theorem firstAlternative_sound (state : State Allocation Context)
    (alternatives : List (Proposal Allocation Claim))
    {proposal : Proposal Allocation Claim} {next : State Allocation Context}
    (found : firstAlternative limit charge authorized eligible state alternatives =
      some (proposal, next)) :
    proposal ∈ alternatives ∧
      (state.reserve limit charge authorized eligible proposal).1 = true ∧
      (state.reserve limit charge authorized eligible proposal).2 = next := by
  unfold firstAlternative at found
  obtain ⟨candidate, member, accepted⟩ := List.exists_of_findSome?_eq_some found
  dsimp at accepted
  split at accepted
  · rename_i success
    rcases Option.some.inj accepted with ⟨rfl, rfl⟩
    exact ⟨member, success, rfl⟩
  · contradiction

section

variable [DecidableEq Work]

private def planFrom (state : State Allocation Context) (selected : Finset Work) :
    List (WorkItem Work Allocation Claim) → Plan Work Allocation Claim Context
  | [] => ⟨[], state⟩
  | item :: remaining =>
    if item.work ∈ selected then
      planFrom state selected remaining
    else
      match firstAlternative limit charge authorized eligible state item.alternatives with
      | none => planFrom state selected remaining
      | some (proposal, next) =>
        let tail := planFrom next (insert item.work selected) remaining
        ⟨(item.work, proposal) :: tail.choices, tail.simulated⟩

/-- Simulate the caller's ordered batch, taking the first fitting alternative
for each as-yet-unselected work identity. -/
public def plan (state : State Allocation Context) (items : List (WorkItem Work Allocation Claim)) :
    Plan Work Allocation Claim Context :=
  planFrom limit charge authorized eligible state ∅ items

private theorem planFrom_valid (state : State Allocation Context) (selected : Finset Work)
    (items : List (WorkItem Work Allocation Claim)) :
    let result := planFrom limit charge authorized eligible state selected items
    Valid limit charge authorized eligible items state result ∧
      ∀ work ∈ result.choices.map Prod.fst, work ∉ selected := by
  induction items generalizing state selected with
  | nil =>
    exact ⟨⟨.nil state, List.nodup_nil, by simp [planFrom]⟩, by simp [planFrom]⟩
  | cons item remaining ih =>
    have skip : let result := planFrom limit charge authorized eligible state selected remaining
        Valid limit charge authorized eligible (item :: remaining) state result ∧
          ∀ work ∈ result.choices.map Prod.fst, work ∉ selected := by
      obtain ⟨⟨feasible, unique, offered⟩, avoid⟩ := ih state selected
      refine ⟨⟨feasible, unique, ?_⟩, avoid⟩
      intro choice present
      obtain ⟨source, member, related⟩ := offered choice present
      exact ⟨source, List.mem_cons_of_mem _ member, related⟩
    by_cases already : item.work ∈ selected
    · simpa only [planFrom, ite_eq_left already] using skip
    · cases found : firstAlternative limit charge authorized eligible state item.alternatives with
      | none => simpa only [planFrom, ite_eq_right already, found] using skip
      | some chosen =>
        obtain ⟨proposal, next⟩ := chosen
        obtain ⟨listed, accepted, result⟩ :=
          firstAlternative_sound limit charge authorized eligible state item.alternatives found
        have nextState := result.symm.trans
          (state.reserve_state_of_success limit charge authorized eligible proposal accepted)
        clear result
        subst next
        obtain ⟨⟨feasible, unique, offered⟩, avoid⟩ :=
          ih { state with held := state.held ∪ proposal.allocations.toFinset }
            (insert item.work selected)
        have allowed := (state.reserve_succeeds_iff limit charge authorized eligible proposal).mp
          accepted
        simp only [planFrom, ite_eq_right already, found]
        refine ⟨⟨.cons allowed feasible, List.nodup_cons.mpr ⟨?_, unique⟩, ?_⟩, ?_⟩
        · intro present
          exact avoid _ present (Finset.mem_insert_self _ _)
        · intro choice present
          rcases List.mem_cons.mp present with rfl | previous
          · exact ⟨item, List.mem_cons_self, rfl, listed⟩
          · obtain ⟨source, member, related⟩ := offered choice previous
            exact ⟨source, List.mem_cons_of_mem _ member, related⟩
        · intro work present
          rcases List.mem_cons.mp present with rfl | previous
          · exact already
          · exact fun chosen => avoid _ previous (Finset.mem_insert_of_mem chosen)

/-- For any supplied order, the greedy plan chooses distinct work identities
from the offered batch and replays admissibly against the supplied state. -/
public theorem plan_valid (state : State Allocation Context)
    (items : List (WorkItem Work Allocation Claim)) :
    Valid limit charge authorized eligible items state
      (plan limit charge authorized eligible state items) :=
  (planFrom_valid limit charge authorized eligible state ∅ items).1

end

end Hydra.Scheduler.Placement
