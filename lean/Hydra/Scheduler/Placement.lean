module

public import Hydra.Denotation.Reservation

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

/-- One logical work identity and its candidate reservation proposals. -/
public structure WorkItem (Work Allocation Claim : Type*) where
  /-- The identity used to avoid placing the same work twice in a batch. -/
  work : Work
  /-- Candidate placements in caller-supplied order. -/
  alternatives : List (Proposal Allocation Claim)

/-- The selected proposals and their simulated final reservation state. -/
public structure Plan (Work Allocation Claim Context : Type*) where
  /-- Accepted proposals in the order in which the simulation checked them. -/
  choices : List (Work × Proposal Allocation Claim)
  /-- The reservation snapshot after simulating those proposals. -/
  simulated : State Allocation Context

variable {Work Allocation Context Claim Resource Quantity : Type*}
variable [DecidableEq Allocation] [AddCommMonoid Quantity] [LE Quantity]
variable (limit : Context → Resource → Quantity)
variable (charge : Context → Allocation → Resource → Quantity)
variable (authorized eligible : State Allocation Context → Proposal Allocation Claim → Prop)

/-- Each selected proposal is admissible in the state left by its predecessors. -/
public inductive Feasible :
    State Allocation Context → List (Work × Proposal Allocation Claim) →
      State Allocation Context → Prop
  | nil (state) : Feasible state [] state
  | cons {state final work proposal rest}
      (allowed : state.admissible limit charge authorized eligible proposal)
      (remaining : Feasible
        { state with held := state.held ∪ proposal.allocations.toFinset } rest final) :
      Feasible state ((work, proposal) :: rest) final

/-- A valid plan chooses listed alternatives, uses each work identity at most
once, and passes the same cumulative adjudication used by reservation. -/
public structure Valid (items : List (WorkItem Work Allocation Claim))
    (initial : State Allocation Context) (result : Plan Work Allocation Claim Context) : Prop where
  /-- The simulated replay follows the reservation rules. -/
  feasible : Feasible limit charge authorized eligible initial result.choices result.simulated
  /-- Selected work identities are distinct. -/
  unique : (result.choices.map Prod.fst).Nodup
  /-- Every choice came from a supplied item with the matching identity. -/
  offered : ∀ choice ∈ result.choices, ∃ item ∈ items,
    item.work = choice.1 ∧ choice.2 ∈ item.alternatives

variable [Fintype Resource] [DecidableLE Quantity]
variable [DecidableRel authorized] [DecidableRel eligible]

/-- A feasible replay preserves capacity on an initially feasible snapshot. -/
public theorem Feasible.withinCapacity
    {initial final : State Allocation Context} {choices : List (Work × Proposal Allocation Claim)}
    (replay : Feasible limit charge authorized eligible initial choices final)
    (within : Capacity.withinCapacity (limit initial.context) (charge initial.context) initial.held) :
    Capacity.withinCapacity (limit final.context) (charge final.context) final.held := by
  induction replay with
  | nil => exact within
  | @cons state _ _ proposal _ allowed _ ih =>
    have accepted := (state.reserve_succeeds_iff limit charge authorized eligible proposal).mpr
      allowed
    have preserved := state.reserve_preserves_capacity limit charge authorized eligible proposal
      within
    dsimp only at preserved
    rw [state.reserve_state_of_success limit charge authorized eligible proposal accepted] at preserved
    exact ih preserved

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

private def replayReservations (state : State Allocation Context) :
    List (Work × Proposal Allocation Claim) → Option (State Allocation Context)
  | [] => some state
  | (_, proposal) :: remaining =>
    let reservation := state.reserve limit charge authorized eligible proposal
    if reservation.1 then replayReservations reservation.2 remaining else none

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
      rw [replayReservations, ite_eq_left accepted, ih,
        initial.reserve_state_of_success limit charge authorized eligible proposal accepted]
      exact ⟨.cons allowed, fun feasible => by cases feasible; assumption⟩
    · have rejected : (initial.reserve limit charge authorized eligible proposal).1 = false :=
        Bool.eq_false_iff.mpr fun accepted => allowed
          ((initial.reserve_succeeds_iff limit charge authorized eligible proposal).mp accepted)
      simp [replayReservations, rejected]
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
