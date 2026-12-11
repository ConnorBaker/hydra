module

public import Hydra.Denotation.GrantProposal
public import Hydra.Scheduler.Placement
import all Hydra.Denotation.AuthorizedCompletion
import all Hydra.Denotation.GrantProposal
import all Hydra.Denotation.GrantRecovery
import all Hydra.Denotation.Reservation
import all Hydra.Denotation.ReservedGrant

/-!
A placement checked against a snapshot is a proposal. The authority decides
whether it can install that placement and its assignment in the current state.
Two distinct operations can independently fit the same original snapshot even
when their allocations cannot be held together in their shared scope.
-/

namespace Hydra.PlacementAuthority

open Hydra.Completion Hydra.Scheduler
open Hydra.GrantProposal (Call)
open Hydra.ReservedGrant (State Placement)

private theorem records_other {Op Principal Work : Type*} [DecidableEq Op] [DecidableEq Principal]
    [DecidableEq Work] (state : GrantRecovery.State Op Principal Work) (key : Key) (operation : Op)
    (request : GrantRecovery.Request Principal Work) (other : Key × Op)
    (distinct : other ≠ (key, operation)) :
    (state.grant key operation request).2.records other = state.records other := by
  cases recorded : state.records (key, operation) with
  | none => simp [GrantRecovery.State.grant, recorded, GrantRecovery.State.remember,
      Function.update_of_ne distinct]
  | some _ => simp [GrantRecovery.State.grant, recorded]

section Authority

variable {Allocation Context OperationId Claimant Claim Descriptor Resource Quantity : Type*}
variable [DecidableEq Allocation] [DecidableEq OperationId] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Descriptor]
variable [AddCommMonoid Quantity] [LE Quantity] [Fintype Resource] [DecidableLE Quantity]
variable (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
variable (authorized eligible :
  Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
variable [DecidableRel authorized] [DecidableRel eligible]

/-- A validated singleton choice supplies the reservation premise of a fresh
grant when validation uses the authority's current reservation state and the
assignment comparison succeeds there. -/
public theorem fresh_grant_of_validated_choice
    (state : State Allocation Context OperationId Claimant Claim Descriptor)
    (call : Call OperationId Claimant (Placement Allocation Claim Descriptor))
    (offers : List (Scheduler.Placement.WorkItem Key Allocation (Key × Claimant × Claim)))
    (simulated : Reservation.State Allocation Context)
    (assignment : Authorized.Assignment)
    (validated : Scheduler.Placement.validate limit charge authorized eligible state.reservation offers
      [(call.key, State.reservationProposal call.key call.request)] = some simulated)
    (fresh : state.completion.records (call.key, call.operation) = none)
    (assigned : (state.completion.authority.assign call.key call.request.expected).1 = some assignment) :
    (state.reserveGrant limit charge authorized eligible call.key call.operation call.request).1 =
      .grant (.recorded (.granted assignment)) := by
  have valid := (Scheduler.Placement.validate_iff limit charge authorized eligible _ _ _ _).mp validated
  have admissible := valid.feasible
  cases admissible with
  | cons allowed _ =>
    exact (state.fresh_grant_iff limit charge authorized eligible call.key call.operation
      call.request assignment fresh).mpr ⟨allowed, assigned⟩

/-- Once a fresh grant installs its allocations, an independent fresh call
whose combined load would exceed capacity is refused by reservation. The
refusal preserves the winner's dispatch and creates no receipt for the other
call, which remains available for a later attempt. -/
public theorem competing_grant_refused_of_overload
    (state : State Allocation Context OperationId Claimant Claim Descriptor)
    (first second : Call OperationId Claimant (Placement Allocation Claim Descriptor))
    (assignment : Authorized.Assignment)
    (distinct : (second.key, second.operation) ≠ (first.key, first.operation))
    (firstFresh : state.completion.records (first.key, first.operation) = none)
    (secondFresh : state.completion.records (second.key, second.operation) = none)
    (committed : (state.reserveGrant limit charge authorized eligible first.key first.operation first.request).1 =
      .grant (.recorded (.granted assignment)))
    (overloaded : ¬ Capacity.withinCapacity (limit state.reservation.context) (charge state.reservation.context)
      (state.reservation.held ∪ first.request.descriptor.allocations.toFinset ∪
        second.request.descriptor.allocations.toFinset)) :
    let next := (state.reserveGrant limit charge authorized eligible first.key first.operation first.request).2
    next.reserveGrant limit charge authorized eligible second.key second.operation second.request =
      (.reservationRefused, next) ∧
    next.completion.pendingDispatch first.key =
      some ⟨first.operation, first.request.claimant, assignment, first.request.descriptor⟩ ∧
    next.completion.lookupGrantReceipt second.key second.operation second.request = none := by
  intro next
  obtain ⟨allowed, assigned⟩ := (state.fresh_grant_iff limit charge authorized eligible
    first.key first.operation first.request assignment firstFresh).mp committed
  have retained := (state.reservation.reserve_succeeds_iff limit charge authorized eligible _).mpr allowed
  have compared : (state.completion.grant first.key first.operation first.request).1 =
      .recorded (.granted assignment) := by
    simpa [assigned] using congrArg Prod.fst
      (state.completion.fresh_grant_refines first.key first.operation first.request firstFresh)
  have completion : next.completion = (state.completion.grant first.key first.operation first.request).2 := by
    simp [next, State.reserveGrant, firstFresh, retained, compared]
  have unrecorded : next.completion.records (second.key, second.operation) = none := by
    rw [completion, records_other _ _ _ _ _ distinct, secondFresh]
  obtain ⟨reservation, dispatch⟩ := state.fresh_grant_installs limit charge authorized eligible
    first.key first.operation first.request assignment firstFresh committed
  have refused : (next.reservation.reserve limit charge authorized eligible
      (State.reservationProposal second.key second.request)).1 = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    have added := state.reservation.reserve_state_of_success limit charge authorized eligible _ retained
    have sameReservation := reservation.trans added.symm
    have cannot := state.reservation.reserve_cannot_both_succeed limit charge authorized eligible
      (State.reservationProposal first.key first.request) (State.reservationProposal second.key second.request)
      overloaded
    exact cannot ⟨retained, sameReservation ▸ accepted⟩
  exact ⟨next.reservation_refusal_unchanged limit charge authorized eligible
    second.key second.operation second.request unrecorded refused, dispatch,
    (next.completion.lookupGrantReceipt_eq_none_iff second.key second.operation second.request).mpr unrecorded⟩

end Authority

/-- Two distinct prepared calls can independently pass executable validation
against the same empty unit pool. In either order, the first submission wins.
It can recover its receipt after a lost reply, and the other call stays
available for exact retry after its unrecorded refusal. -/
public theorem independent_last_slot_plans :
    let call (side : Bool) : Call Unit Unit (Placement Bool Unit Unit) :=
      ⟨if side then ⟨1, 0⟩ else ⟨0, 0⟩, (), ⟨(), none, ⟨(), [side], ()⟩⟩⟩
    let before : State Bool Unit Unit Unit Unit Unit :=
      ⟨⟨∅, ()⟩, (GrantRecovery.State.empty.reserve (call false).key).reserve (call true).key⟩
    let limit (_ _ : Unit) : ℕ := 1
    let charge (_ : Unit) (_ : Bool) (_ : Unit) : ℕ := 1
    let allowed (_ : Reservation.State Bool Unit)
        (_ : Reservation.Proposal Bool (Key × Unit × Unit)) := True
    let proposal := fun side => State.reservationProposal (call side).key (call side).request
    let offers := fun side => [⟨(call side).key, [proposal side]⟩]
    let adjudicate := fun (state : State Bool Unit Unit Unit Unit Unit) submission =>
      state.reserveGrant limit charge allowed allowed submission.key submission.operation submission.request
    let prepare := fun side =>
      GrantProposal.State.unprepared.advance (.prepare (call side))
    (∀ side, Scheduler.Placement.validate limit charge allowed allowed before.reservation (offers side)
      [((call side).key, proposal side)] = some ⟨{side}, ()⟩) ∧
    ∀ winner : Bool,
      let first := call winner
      let second := call (!winner)
      let won := adjudicate before first
      let refused := adjudicate won.2 second
      won.1 = .grant (.recorded (.granted 0)) ∧
      refused = (.reservationRefused, won.2) ∧
      won.2.completion.lookupGrantReceipt second.key second.operation second.request = none ∧
      ((prepare winner).advance (.response first none)).retry.map (adjudicate won.2) = some won ∧
      ((prepare (!winner)).advance (.response second (some refused.1))).retry = some second := by
  intro call before limit charge allowed proposal offers adjudicate prepare
  obtain ⟨falseFits, trueFits, together⟩ := Capacity.shared_last_slot_counterexample
  have validates : ∀ side, Scheduler.Placement.validate limit charge allowed allowed before.reservation
      (offers side) [((call side).key, proposal side)] = some ⟨{side}, ()⟩ := by
    intro side
    apply (Scheduler.Placement.validate_iff limit charge allowed allowed _ _ _ _).mpr
    have permitted : before.reservation.admissible limit charge allowed allowed (proposal side) := by
      cases side
      · simpa [Reservation.State.admissible, before, proposal, call, State.reservationProposal,
          limit, charge, allowed] using falseFits
      · simpa [Reservation.State.admissible, before, proposal, call, State.reservationProposal,
          limit, charge, allowed] using trueFits
    refine ⟨.cons permitted (.nil _), by simp, ?_⟩
    intro choice member
    have only : choice = ((call side).key, proposal side) := List.mem_singleton.mp member
    cases only
    exact ⟨⟨(call side).key, [proposal side]⟩, List.mem_cons_self, rfl, List.mem_cons_self⟩
  refine ⟨validates, ?_⟩
  intro winner first second won refused
  have fresh (side : Bool) : before.completion.records ((call side).key, (call side).operation) = none := rfl
  have assignment : (before.completion.authority.assign first.key first.request.expected).1 = some 0 := by
    cases winner <;>
      simp [first, call, before, GrantRecovery.State.reserve, GrantRecovery.State.empty,
        Authorized.State.reserve, Authorized.State.empty, Authorized.State.assign, Function.update]
  have committed : won.1 = .grant (.recorded (.granted 0)) :=
    fresh_grant_of_validated_choice limit charge allowed allowed before first (offers winner) _ 0
      (validates winner) (fresh winner) assignment
  have distinct : (second.key, second.operation) ≠ (first.key, first.operation) := by
    cases winner <;> decide
  have overloaded : ¬ Capacity.withinCapacity (limit before.reservation.context)
      (charge before.reservation.context)
      (before.reservation.held ∪ first.request.descriptor.allocations.toFinset ∪
        second.request.descriptor.allocations.toFinset) := by
    cases winner
    · simpa [before, first, second, call, limit, charge] using together
    · simpa [before, first, second, call, limit, charge, Finset.union_comm] using together
  obtain ⟨denied, _, noReceipt⟩ := competing_grant_refused_of_overload limit charge allowed allowed before
    first second 0 distinct (fresh winner) (fresh (!winner)) committed overloaded
  have held := ((before.fresh_grant_iff limit charge allowed allowed first.key first.operation first.request
    0 (fresh winner)).mp committed).1
  have reserved := (before.reservation.reserve_succeeds_iff limit charge allowed allowed _).mpr held
  have replay := before.retry_after_comparison limit charge allowed allowed first.key first.operation
    first.request (fresh winner) reserved
  refine ⟨committed, denied, noReceipt, congrArg some replay, ?_⟩
  change ((GrantProposal.State.pending second).advance
    (.response second (some refused.1))).retry = some second
  change refused = (.reservationRefused, won.2) at denied
  rw [denied, GrantProposal.State.reservation_refusal_keeps_pending]
  rfl

end Hydra.PlacementAuthority
