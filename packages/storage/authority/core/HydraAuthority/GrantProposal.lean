module

public import HydraCompletionApi.ReservedGrant
public import HydraCompletionApi.DispatchHandle
import HydraCompletionApi.AuthorizedCompletion
import HydraCompletionApi.GrantRecovery

/-!
A caller pursuing exact grant recovery must be able to recover the original
submission before it can send it. The candidate choice may change during
planning. Once this operation is prepared, later plans and uncertain replies
leave its submission intact. This is a model of the information recoverable by
one caller for one operation. A durable store or a deterministic reconstruction
can supply that information.

The protocol must authenticate grant responses and associate them with their
calls. Operation identity allocation, abandoning an uncertain operation,
deciding whether to retry a reservation refusal, and current assignment
authority are separate concerns.
-/

namespace Hydra.GrantProposal

open Hydra.Completion

/-- The complete submission whose exact replay can recover an original grant
receipt. The request includes the claimant, expectation, and descriptor. -/
public structure Call (OperationId Claimant Descriptor : Type*) where
  /-- The request generation in which the operation is scoped. -/
  key : Key
  /-- The identity of this operation within the generation. -/
  operation : OperationId
  /-- The original grant request, including any placement in its descriptor. -/
  request : GrantRecovery.Request Claimant Descriptor
  deriving DecidableEq

/-- The receipt contributes the assigned slot; all other coordinates come
from the immutable call. The expectation belongs to replay, not dispatch. -/
@[expose] public def Call.handle (call : Call OperationId Claimant Descriptor)
    (assignment : Authorized.Assignment) : Agent.ExecutionAuthority.Handle OperationId Claimant Descriptor :=
  ⟨call.key, call.operation, call.request.claimant, assignment, call.request.descriptor⟩

/-- A recorded grant call paired with the assignment returned by the
original comparison. Backend-neutral across storage and transport layers. -/
public structure Recorded (OperationId Claimant Descriptor : Type*) where
  /-- The exact request, operation, and inputs of the original comparison. -/
  call : Call OperationId Claimant Descriptor
  /-- The assignment recorded at the comparison. -/
  assignment : Authorized.Assignment
  deriving DecidableEq

/-- The caller's recoverable observation for one operation. -/
public inductive State (OperationId Claimant Descriptor : Type*) where
  /-- No proposal has been prepared for this operation. -/
  | unprepared
  /-- The prepared call is available for submission or exact retry. -/
  | pending (call : Call OperationId Claimant Descriptor)
  /-- A matching durable receipt is known, including a refused comparison. -/
  | settled (call : Call OperationId Claimant Descriptor) (receipt : GrantRecovery.Receipt)

/-- A candidate may be chosen before preparation. An observed reply includes
its associated submission. A missing response leaves the remote effect uncertain. -/
public inductive Event (OperationId Claimant Descriptor : Type*) where
  | prepare (candidate : Call OperationId Claimant Descriptor)
  | response (submitted : Call OperationId Claimant Descriptor)
      (reply : Option ReservedGrant.Result)

namespace State

variable {OperationId Claimant Descriptor : Type*}

/-- Preparation binds the exact call until a matching recorded receipt is
known. A reservation refusal does not record an authority comparison. Conflict
and claimant mismatch do not provide the original receipt. -/
public def advance [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] :
    State OperationId Claimant Descriptor → Event OperationId Claimant Descriptor →
      State OperationId Claimant Descriptor
  | .unprepared, .prepare candidate => .pending candidate
  | .pending current, .response submitted (some (.grant (.recorded receipt))) =>
    if submitted = current then .settled current receipt else .pending current
  | state, _ => state

/-- The prepared submission stays bound even after its report is known. -/
public def prepared : State OperationId Claimant Descriptor →
    Option (Call OperationId Claimant Descriptor)
  | .unprepared => none
  | .pending original | .settled original _ => some original

/-- Recover the exact call if its original receipt is still unknown. -/
public def retry : State OperationId Claimant Descriptor →
    Option (Call OperationId Claimant Descriptor)
  | .pending original => some original
  | _ => none

/-- The receipt of an operation whose original authority comparison is known. -/
public def receipt : State OperationId Claimant Descriptor → Option GrantRecovery.Receipt
  | .settled _ receipt => some receipt
  | _ => none

variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

/-- A reservation refusal leaves the operation available for an exact retry. -/
public theorem reservation_refusal_keeps_pending (call : Call OperationId Claimant Descriptor) :
    (pending call).advance (.response call (some .reservationRefused)) = pending call := by
  simp [advance]

/-- A recorded authority comparison settles the matching call. This applies to
both a successful grant and a permanently recorded comparison refusal. -/
public theorem recorded_response_settles (call : Call OperationId Claimant Descriptor)
    (result : GrantRecovery.Receipt) :
    (pending call).advance (.response call (some (.grant (.recorded result)))) =
      settled call result := by
  simp [advance]

/-- Even a recorded response for a different call leaves this call pending. -/
public theorem other_response_keeps_pending (call submitted : Call OperationId Claimant Descriptor)
    (result : GrantRecovery.Receipt) (different : submitted ≠ call) :
    (pending call).advance (.response submitted (some (.grant (.recorded result)))) =
      pending call := by
  simp [advance, different]

private theorem advance_preserves_prepared (state : State OperationId Claimant Descriptor)
    (event : Event OperationId Claimant Descriptor) (call : Call OperationId Claimant Descriptor)
    (known : state.prepared = some call) : (state.advance event).prepared = some call := by
  cases state with
  | unprepared => contradiction
  | settled => cases event <;> exact known
  | pending current =>
    cases event with
    | prepare => exact known
    | response submitted reply =>
      cases reply with
      | none => exact known
      | some result =>
        cases result with
        | reservationRefused => exact known
        | grant result =>
          cases result with
          | conflict | claimantMismatch => exact known
          | recorded receipt =>
            simp only [advance]
            split <;> exact known

/-- Every later sequence retains the exact prepared submission. -/
public theorem prepared_through_events (state : State OperationId Claimant Descriptor)
    (events : List (Event OperationId Claimant Descriptor))
    (call : Call OperationId Claimant Descriptor)
    (known : state.prepared = some call) :
    (events.foldl advance state).prepared = some call := by
  induction events generalizing state with
  | nil => exact known
  | cons event events ih => exact ih _ (advance_preserves_prepared state event call known)

/-- After any observations that still leave the receipt unknown, recovery can
make the original submission despite changes in planning inputs. -/
public theorem retry_after_unsettled_history (call : Call OperationId Claimant Descriptor)
    (events : List (Event OperationId Claimant Descriptor))
    (unsettled : (events.foldl advance (pending call)).receipt = none) :
    (events.foldl advance (pending call)).retry = some call := by
  have retained := prepared_through_events (pending call) events call rfl
  cases final : events.foldl advance (pending call) with
  | unprepared => simp [final, prepared] at retained
  | pending current => simpa [final, prepared, retry] using retained
  | settled => simp [final, receipt] at unsettled

/-- If authority recorded the original call, retrying the recovered submission
recovers that receipt without a new reservation or comparison. -/
public theorem retry_recovers_record {Allocation Context Claim Resource Quantity : Type*}
    [DecidableEq Allocation] [DecidableEq Claim] [Fintype Resource] [AddCommMonoid Quantity]
    [LE Quantity] [DecidableLE Quantity]
    (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
    (authorized eligible : Reservation.State Allocation Context →
      Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
    [DecidableRel authorized] [DecidableRel eligible]
    (state : State OperationId Claimant (ReservedGrant.Placement Allocation Claim Descriptor))
    (authority : ReservedGrant.State Allocation Context OperationId Claimant Claim Descriptor)
    (call : Call OperationId Claimant (ReservedGrant.Placement Allocation Claim Descriptor))
    (result : GrantRecovery.Receipt)
    (pending : state.retry = some call)
    (recorded : authority.completion.records (call.key, call.operation) =
      some ⟨call.request, result⟩) :
    state.retry.map (fun original => authority.reserveGrant limit charge authorized eligible
      original.key original.operation original.request) = some (.grant (.recorded result), authority) := by
  simp [pending, authority.replay limit charge authorized eligible
    call.key call.operation call.request result recorded]

end State

/-- A first grant advances the authority stamp even if its reply is lost. The
original request recovers the receipt. Refreshing its expectation from current
authority and keeping the same operation identity conflicts. -/
public theorem refreshing_expected_conflicts :
    let key : Key := ⟨0, 0⟩
    let operation := ()
    let original : GrantRecovery.Request Unit Unit := ⟨(), none, ()⟩
    let before := (GrantRecovery.State.empty : GrantRecovery.State Unit Unit Unit).reserve key
    let after := (before.grant key operation original).2
    let refreshed := { original with expected := (after.authority key).assignment }
    after.grant key operation original = (.recorded (.granted 0), after) ∧
      after.grant key operation refreshed = (.conflict, after) := by
  intro key operation original before after refreshed
  have fresh : before.records (key, operation) = none := rfl
  have assigned : (before.authority.assign key original.expected).1 = some 0 := by
    simp [before, original, GrantRecovery.State.reserve, GrantRecovery.State.empty,
      Authorized.State.reserve, Authorized.State.empty, Authorized.State.assign]
  have recorded : after.records (key, operation) = some ⟨original, .granted 0⟩ := by
    simpa [assigned] using before.fresh_grant_record key operation original fresh
  have current := after.pending_dispatch_authority key
    (before.fresh_grant_dispatch key operation original 0 fresh assigned)
  refine ⟨after.replay key operation original (.granted 0) recorded, ?_⟩
  apply after.conflict key operation (request := refreshed) recorded rfl
  intro same
  have sameExpectation := congrArg GrantRecovery.Request.expected same
  simp [refreshed, original, current, Authorized.Entry.assignment] at sameExpectation

end Hydra.GrantProposal
