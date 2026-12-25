module

public import HydraCompletionApi.Capacity

/-! Reserve a proposed placement against the currently held allocations and
the current policy context. A deployment must refine the whole decision and
update as one operation over the affected scope. Which allocations continue
to count, including after replacement or cancellation, belongs to the policy
that maintains the held set. -/

namespace Hydra.Reservation

/-- The allocation identities currently counted and the authority and policy
observations used by the reservation decision. -/
public structure State (Allocation Context : Type*) where
  /-- The allocation identities that currently count against capacity. -/
  held : Finset Allocation
  /-- The current observations needed to decide the proposed placement. -/
  context : Context

/-- A typed request for new allocations. The list preserves duplicate identities
for validation before counting. -/
public structure Proposal (Allocation Claim : Type*) where
  /-- The typed claim supplied to the authorization and eligibility policies. -/
  claim : Claim
  /-- The requested identities, with repeats retained for validation. -/
  allocations : List Allocation
  deriving DecidableEq

namespace State

variable {Allocation Context Claim Resource Quantity : Type*}
variable [DecidableEq Allocation] [AddCommMonoid Quantity] [LE Quantity]
variable (limit : Context → Resource → Quantity)
variable (charge : Context → Allocation → Resource → Quantity)
variable (authorized eligible : State Allocation Context → Proposal Allocation Claim → Prop)

/-- The current snapshot permits the proposed reservations. -/
@[expose] public def admissible (state : State Allocation Context) (proposal : Proposal Allocation Claim) :
    Prop :=
  proposal.allocations.Nodup ∧ Disjoint state.held proposal.allocations.toFinset ∧
    authorized state proposal ∧ eligible state proposal ∧
    Capacity.withinCapacity (limit state.context) (charge state.context)
      (state.held ∪ proposal.allocations.toFinset)

variable [Fintype Resource] [DecidableLE Quantity]
variable [DecidableRel authorized] [DecidableRel eligible]

/-- Decide and install a reservation in one reference transition. -/
public def reserve (state : State Allocation Context) (proposal : Proposal Allocation Claim) :
    Bool × State Allocation Context :=
  let held := state.held ∪ proposal.allocations.toFinset
  if proposal.allocations.Nodup ∧ Disjoint state.held proposal.allocations.toFinset ∧
      authorized state proposal ∧ eligible state proposal ∧
      Capacity.checkWithinCapacity (limit state.context) (charge state.context) held = true then
    (true, { state with held })
  else
    (false, state)

/-- Reservation succeeds exactly when the current snapshot permits the proposal. -/
public theorem reserve_succeeds_iff (state : State Allocation Context)
    (proposal : Proposal Allocation Claim) :
    (state.reserve limit charge authorized eligible proposal).1 = true ↔
      state.admissible limit charge authorized eligible proposal := by
  dsimp only [reserve, admissible]
  split <;> simp_all

/-- Success adds exactly the proposed allocations and preserves the policy context. -/
public theorem reserve_state_of_success (state : State Allocation Context)
    (proposal : Proposal Allocation Claim)
    (accepted : (state.reserve limit charge authorized eligible proposal).1 = true) :
    (state.reserve limit charge authorized eligible proposal).2 =
      { state with held := state.held ∪ proposal.allocations.toFinset } := by
  dsimp only [reserve] at accepted ⊢
  split at accepted
  · rename_i allowed
    rw [ite_eq_left allowed]
  · contradiction

/-- A rejected proposal leaves the entire reservation state unchanged. -/
public theorem reserve_unchanged_of_rejection (state : State Allocation Context)
    (proposal : Proposal Allocation Claim)
    (rejected : (state.reserve limit charge authorized eligible proposal).1 = false) :
    (state.reserve limit charge authorized eligible proposal).2 = state := by
  dsimp only [reserve] at rejected ⊢
  split at rejected
  · contradiction
  · rename_i denied
    rw [ite_eq_right denied]

/-- A reservation step preserves capacity from a state that fits. -/
public theorem reserve_preserves_capacity (state : State Allocation Context)
    (proposal : Proposal Allocation Claim)
    (within : Capacity.withinCapacity (limit state.context) (charge state.context) state.held) :
    let next := (state.reserve limit charge authorized eligible proposal).2
    Capacity.withinCapacity (limit next.context) (charge next.context) next.held := by
  dsimp only
  cases accepted : (state.reserve limit charge authorized eligible proposal).1 with
  | false =>
    rwa [reserve_unchanged_of_rejection limit charge authorized eligible state proposal accepted]
  | true =>
    rw [reserve_state_of_success limit charge authorized eligible state proposal accepted]
    obtain ⟨_, _, _, _, fits⟩ :=
      (reserve_succeeds_iff limit charge authorized eligible state proposal).mp accepted
    exact fits

/-- If two proposals together would overload the current scope, two consecutive
reservation steps cannot both accept them. Each step uses its own current held set. -/
public theorem reserve_cannot_both_succeed (state : State Allocation Context)
    (first second : Proposal Allocation Claim)
    (overloaded : ¬ Capacity.withinCapacity (limit state.context) (charge state.context)
      ((state.held ∪ first.allocations.toFinset) ∪ second.allocations.toFinset)) :
    ¬ ((state.reserve limit charge authorized eligible first).1 = true ∧
      ((state.reserve limit charge authorized eligible first).2.reserve
        limit charge authorized eligible second).1 = true) := by
  rintro ⟨firstAccepted, secondAccepted⟩
  obtain ⟨_, _, _, _, secondFits⟩ :=
    (reserve_succeeds_iff limit charge authorized eligible _ second).mp secondAccepted
  rw [reserve_state_of_success limit charge authorized eligible state first firstAccepted]
    at secondFits
  exact overloaded secondFits

end State

/-- Both planners can see a free slot and produce eligible proposals. Whichever
proposal reserves first gets the slot, and the second leaves that grant intact. -/
public theorem shared_last_slot_rechecked :
    let state : State Bool Unit := ⟨∅, ()⟩
    let first : Proposal Bool Unit := ⟨(), [false]⟩
    let second : Proposal Bool Unit := ⟨(), [true]⟩
    let limit (_ _ : Unit) : ℕ := 1
    let charge (_ : Unit) (_ : Bool) (_ : Unit) : ℕ := 1
    let allowed (_ : State Bool Unit) (_ : Proposal Bool Unit) := True
    let afterFirst := state.reserve limit charge allowed allowed first
    let afterSecond := state.reserve limit charge allowed allowed second
    afterFirst.1 = true ∧ afterSecond.1 = true ∧
      afterFirst.2.reserve limit charge allowed allowed second = (false, afterFirst.2) ∧
      afterSecond.2.reserve limit charge allowed allowed first = (false, afterSecond.2) := by
  intro state first second limit charge allowed afterFirst afterSecond
  obtain ⟨firstFits, secondFits, overloaded⟩ := Capacity.shared_last_slot_counterexample
  have firstAccepted : afterFirst.1 = true :=
    (State.reserve_succeeds_iff limit charge allowed allowed state first).mpr (by
      simpa [State.admissible, state, first, limit, charge, allowed] using firstFits)
  have secondAccepted : afterSecond.1 = true :=
    (State.reserve_succeeds_iff limit charge allowed allowed state second).mpr (by
      simpa [State.admissible, state, second, limit, charge, allowed] using secondFits)
  refine ⟨firstAccepted, secondAccepted, ?_, ?_⟩
  · have denied : (afterFirst.2.reserve limit charge allowed allowed second).1 = false := by
      apply Bool.eq_false_iff.mpr
      intro accepted
      apply State.reserve_cannot_both_succeed limit charge allowed allowed state first second
        _ ⟨firstAccepted, accepted⟩
      simpa [state, first, second, limit, charge] using overloaded
    exact Prod.ext denied
      (State.reserve_unchanged_of_rejection limit charge allowed allowed afterFirst.2 second denied)
  · have denied : (afterSecond.2.reserve limit charge allowed allowed first).1 = false := by
      apply Bool.eq_false_iff.mpr
      intro accepted
      apply State.reserve_cannot_both_succeed limit charge allowed allowed state second first
        _ ⟨secondAccepted, accepted⟩
      rw [Finset.union_comm _ first.allocations.toFinset]
      simpa [state, first, second, limit, charge] using overloaded
    exact Prod.ext denied
      (State.reserve_unchanged_of_rejection limit charge allowed allowed afterSecond.2 first denied)

end Hydra.Reservation
