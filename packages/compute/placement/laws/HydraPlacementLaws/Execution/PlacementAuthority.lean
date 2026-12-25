module

public import HydraAuthority.GrantProposal
public import HydraPlacement.Model
import all HydraCompletionApi.AuthorizedCompletion
import all HydraAuthority.GrantProposal
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.ReservedGrant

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
  | none => simp [GrantRecovery.StateOf.grant, recorded, GrantRecovery.StateOf.remember,
      Hydra.Semantics.WithReceipts.updateKey, distinct]
  | some _ => simp [GrantRecovery.StateOf.grant, recorded]

section Authority

variable {Allocation Context OperationId Claimant Claim Descriptor Resource Quantity : Type*}
variable [DecidableEq Allocation] [DecidableEq OperationId] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Descriptor]
variable [AddCommMonoid Quantity] [LE Quantity] [Fintype Resource] [DecidableLE Quantity]
variable (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
variable (authorized eligible :
  Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
variable [DecidableRel authorized] [DecidableRel eligible]

/-- A valid singleton choice supplies the reservation premise of a fresh
grant when feasibility uses the authority's current reservation state and the
assignment comparison succeeds there. -/
public theorem fresh_grant_of_valid_choice
    (state : State Allocation Context OperationId Claimant Claim Descriptor)
    (call : Call OperationId Claimant (Placement Allocation Claim Descriptor))
    (offers : List (Scheduler.Placement.WorkItem Key Allocation (Key × Claimant × Claim)))
    (simulated : Reservation.State Allocation Context)
    (assignment : Authorized.Assignment)
    (valid : Scheduler.Placement.Valid limit charge authorized eligible offers state.reservation
      ⟨[(call.key, State.reservationProposal call.key call.request)], simulated⟩)
    (fresh : state.completion.records (call.key, call.operation) = none)
    (assigned : (state.completion.authority.assign call.key call.request.expected).1 = some assignment) :
    (state.reserveGrant limit charge authorized eligible call.key call.operation call.request).1 =
      .grant (.recorded (.granted assignment)) := by
  cases valid.feasible with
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
    exact state.reservation.reserve_cannot_both_succeed limit charge authorized eligible _ _ overloaded
      ⟨retained, (reservation.trans added.symm) ▸ accepted⟩
  exact ⟨next.reservation_refusal_unchanged limit charge authorized eligible
    second.key second.operation second.request unrecorded refused, dispatch,
    (next.completion.lookupGrantReceipt_eq_none_iff second.key second.operation second.request).mpr unrecorded⟩

end Authority

end Hydra.PlacementAuthority
