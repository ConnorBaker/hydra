module

public import HydraCompletionApi.GrantRecovery
public import HydraCompletionApi.Reservation

/-!
A new dispatch and the additional allocations it requires take effect in one
authoritative transition. Admission uses the current held set and policy
context, and the grant checks the expected assignment. A granted operation
remembers the whole placement, so an exact replay recovers its receipt even
after another assignment has become current.

A reservation refusal leaves the operation available for a fresh attempt.
Once the grant comparison has run, its receipt is durable, including a
refused comparison. Allocation release and the policy for counting allocations
from replaced assignments belong to the owner of the capacity scope.
-/

namespace Hydra.ReservedGrant

open Hydra.Completion

/-- The immutable placement associated with a grant operation. -/
public structure Placement (Allocation Claim Descriptor : Type*) where
  /-- The supplied policy claim. -/
  claim : Claim
  /-- The additional allocation identities, in the exact order requested. -/
  allocations : List Allocation
  /-- The work supplied to the dispatch. -/
  work : Descriptor
  deriving DecidableEq

/-- The shared reservation and grant state of an authoritative scope. -/
public structure State (Allocation Context OperationId Claimant Claim Descriptor : Type*)
    (Decision : Type* := by exact Hydra.Completion.Outcome) where
  /-- Capacity and placement policy context. -/
  reservation : Reservation.State Allocation Context
  /-- Current assignment authority and immutable placement receipts. -/
  completion : GrantRecovery.State OperationId Claimant (Placement Allocation Claim Descriptor) Decision

/-- An authoritative result, with reservation refusal distinct from a grant receipt. -/
public inductive Result where
  /-- Capacity or the current reservation policy refused this attempt. -/
  | reservationRefused
  /-- The original grant comparison, or a conflict recovering a receipt. -/
  | grant (result : GrantRecovery.Result)
  deriving DecidableEq, Repr

namespace State

variable {Allocation Context OperationId Claimant Claim Descriptor Resource Quantity Decision : Type*}

/-- Check policy with the request generation and the claimant from the grant
request, as well as its additional allocations. -/
public def reservationProposal (key : Key)
    (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor)) :
    Reservation.Proposal Allocation (Key × Claimant × Claim) :=
  ⟨(key, request.claimant, request.descriptor.claim), request.descriptor.allocations⟩

variable [DecidableEq Allocation] [DecidableEq OperationId] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Descriptor]
variable [AddCommMonoid Quantity] [LE Quantity] [Fintype Resource] [DecidableLE Quantity]
variable (limit : Context → Resource → Quantity)
variable (charge : Context → Allocation → Resource → Quantity)
variable (authorized eligible :
  Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
variable [DecidableRel authorized] [DecidableRel eligible]

/-- Record new capacity and dispatch authority together. Recovering a recorded
operation consults its historical receipt and leaves the current state intact. -/
@[expose] public def reserveGrant (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (key : Key) (operation : OperationId)
    (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor)) : Result ×
      State Allocation Context OperationId Claimant Claim Descriptor Decision :=
  match state.completion.records (key, operation) with
  | some _ => (.grant (state.completion.grant key operation request).1, state)
  | none =>
    let reservation := state.reservation.reserve limit charge authorized eligible
      (reservationProposal key request)
    if reservation.1 then
      let grant := state.completion.grant key operation request
      match grant.1 with
      | .recorded (.granted _) => (.grant grant.1, ⟨reservation.2, grant.2⟩)
      | _ => (.grant grant.1, { state with completion := grant.2 })
    else
      (.reservationRefused, state)

/-- A fresh operation refused by the reservation leaves the entire state intact. -/
public theorem reservation_refusal_unchanged
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (key : Key) (operation : OperationId)
    (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor))
    (fresh : state.completion.records (key, operation) = none)
    (refused : (state.reservation.reserve limit charge authorized eligible
      (reservationProposal key request)).1 = false) :
    state.reserveGrant limit charge authorized eligible key operation request =
      (.reservationRefused, state) := by
  simp [reserveGrant, fresh, refused]

/-- An exact replay returns its original receipt without acquiring allocations
again or changing the current dispatch. -/
public theorem replay
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (key : Key) (operation : OperationId)
    (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor))
    (receipt : GrantRecovery.Receipt)
    (recorded : state.completion.records (key, operation) = some ⟨request, receipt⟩) :
    state.reserveGrant limit charge authorized eligible key operation request =
      (.grant (.recorded receipt), state) := by
  simp [reserveGrant, recorded, state.completion.replay key operation request receipt recorded]

/-- Reusing an operation with a changed placement conflicts even if both
proposals carry the original claimant. -/
public theorem operation_conflict
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (key : Key) (operation : OperationId)
    {original request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor)}
    (receipt : GrantRecovery.Receipt)
    (recorded : state.completion.records (key, operation) = some ⟨original, receipt⟩)
    (sameClaimant : request.claimant = original.claimant)
    (changed : request.descriptor ≠ original.descriptor) :
    state.reserveGrant limit charge authorized eligible key operation request =
      (.grant .conflict, state) := by
  have conflict := state.completion.conflict key operation recorded sameClaimant
    (fun equal => changed (congrArg GrantRecovery.Request.descriptor equal))
  simp [reserveGrant, recorded, conflict]

private theorem fresh_receipt
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (key : Key) (operation : OperationId)
    (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor))
    (fresh : state.completion.records (key, operation) = none) :
    (state.completion.grant key operation request).1 =
      .recorded ((state.completion.authority.assign key request.expected).1.elim
        .rejected .granted) :=
  congrArg Prod.fst (state.completion.fresh_grant_refines key operation request fresh)

/-- A fresh successful grant requires an admissible placement in the current
reservation state and a successful comparison against current assignment authority. -/
public theorem fresh_grant_iff
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (key : Key) (operation : OperationId)
    (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor))
    (assignment : Authorized.Assignment) (fresh : state.completion.records (key, operation) = none) :
    (state.reserveGrant limit charge authorized eligible key operation request).1 =
      .grant (.recorded (.granted assignment)) ↔
    state.reservation.admissible limit charge authorized eligible (reservationProposal key request) ∧
      (state.completion.authority.assign key request.expected).1 = some assignment := by
  rw [← state.reservation.reserve_succeeds_iff limit charge authorized eligible]
  cases retained : (state.reservation.reserve limit charge authorized eligible
    (reservationProposal key request)).1 <;>
    cases assigned : (state.completion.authority.assign key request.expected).1 <;>
    simp [reserveGrant, fresh, retained, fresh_receipt state key operation request fresh, assigned]

/-- If capacity and policy would accept but assignment authority refuses, keep
the durable grant decision and leave the held allocations intact. -/
public theorem fresh_grant_refusal
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (key : Key) (operation : OperationId)
    (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor))
    (fresh : state.completion.records (key, operation) = none)
    (retained : (state.reservation.reserve limit charge authorized eligible
      (reservationProposal key request)).1 = true)
    (refused : (state.completion.authority.assign key request.expected).1 = none) :
    state.reserveGrant limit charge authorized eligible key operation request =
      (.grant (.recorded .rejected),
        { state with completion := (state.completion.grant key operation request).2 }) := by
  simp [reserveGrant, fresh, retained, fresh_receipt state key operation request fresh, refused]

/-- Once a comparison is made, repeating the request after losing its reply
returns the original decision and changes neither part of the state. -/
public theorem retry_after_comparison
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (key : Key) (operation : OperationId)
    (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor))
    (fresh : state.completion.records (key, operation) = none)
    (retained : (state.reservation.reserve limit charge authorized eligible
      (reservationProposal key request)).1 = true) :
    let compared := state.reserveGrant limit charge authorized eligible key operation request
    compared.2.reserveGrant limit charge authorized eligible key operation request = compared := by
  have recorded := state.completion.fresh_grant_record key operation request fresh
  dsimp only
  cases assigned : (state.completion.authority.assign key request.expected).1 with
  | none =>
    rw [fresh_grant_refusal limit charge authorized eligible state key operation request fresh retained assigned]
    exact replay limit charge authorized eligible _ key operation request .rejected
      (by simpa [assigned] using recorded)
  | some assignment =>
    have granted := fresh_receipt state key operation request fresh
    simp only [assigned, Option.elim_some] at granted recorded
    rw [show state.reserveGrant limit charge authorized eligible key operation request =
      (.grant (.recorded (.granted assignment)),
        ⟨(state.reservation.reserve limit charge authorized eligible (reservationProposal key request)).2,
          (state.completion.grant key operation request).2⟩) by simp [reserveGrant, fresh, retained, granted]]
    exact replay limit charge authorized eligible _ key operation request (.granted assignment) recorded

/-- A fresh successful grant installs the same placement in the allocation
scope and the current dispatch, preserving the policy context. -/
public theorem fresh_grant_installs
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (key : Key) (operation : OperationId)
    (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor))
    (assignment : Authorized.Assignment) (fresh : state.completion.records (key, operation) = none)
    (committed : (state.reserveGrant limit charge authorized eligible key operation request).1 =
      .grant (.recorded (.granted assignment))) :
    let next := (state.reserveGrant limit charge authorized eligible key operation request).2
    next.reservation =
      { state.reservation with held := state.reservation.held ∪ request.descriptor.allocations.toFinset } ∧
    next.completion.pendingDispatch key = some ⟨operation, request.claimant, assignment, request.descriptor⟩ := by
  obtain ⟨admissible, assigned⟩ :=
    (fresh_grant_iff limit charge authorized eligible state key operation request assignment fresh).mp committed
  have retained := (state.reservation.reserve_succeeds_iff limit charge authorized eligible
    (reservationProposal key request)).mpr admissible
  have added := state.reservation.reserve_state_of_success limit charge authorized eligible
    (reservationProposal key request) retained
  change (state.reservation.reserve limit charge authorized eligible (reservationProposal key request)).2 =
    { state.reservation with held := state.reservation.held ∪ request.descriptor.allocations.toFinset } at added
  have dispatch := state.completion.fresh_grant_dispatch key operation request assignment fresh assigned
  simpa [reserveGrant, fresh, retained, fresh_receipt state key operation request fresh, assigned]
    using And.intro added dispatch

/-- The decision preserves all current capacity limits from a state that fits. -/
public theorem reserveGrant_preserves_capacity
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (key : Key) (operation : OperationId)
    (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor))
    (within : Capacity.withinCapacity (limit state.reservation.context)
      (charge state.reservation.context) state.reservation.held) :
    let next := (state.reserveGrant limit charge authorized eligible key operation request).2.reservation
    Capacity.withinCapacity (limit next.context) (charge next.context) next.held := by
  have reserved := state.reservation.reserve_preserves_capacity limit charge authorized eligible
    (reservationProposal key request) within
  cases recorded : state.completion.records (key, operation) with
  | some record => simpa only [reserveGrant, recorded] using within
  | none =>
    cases retained : (state.reservation.reserve limit charge authorized eligible
      (reservationProposal key request)).1 with
    | false => simpa [reserveGrant, recorded, retained] using within
    | true =>
      have receipt := fresh_receipt state key operation request recorded
      cases assigned : (state.completion.authority.assign key request.expected).1 with
      | none => simpa [reserveGrant, recorded, retained, assigned, receipt] using within
      | some assignment => simpa [reserveGrant, recorded, retained, assigned, receipt] using reserved

/-- A crash between separate writes can leave either a newly held allocation
without its dispatch, or a new dispatch without its required allocation. -/
public theorem split_write_counterexample
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (key : Key) (operation : OperationId)
    (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor))
    (assignment : Authorized.Assignment) (allocation : Allocation)
    (fresh : state.completion.records (key, operation) = none)
    (before : state.completion.pendingDispatch key = none)
    (additional : allocation ∈ request.descriptor.allocations)
    (unheld : allocation ∉ state.reservation.held)
    (committed : (state.reserveGrant limit charge authorized eligible key operation request).1 =
      .grant (.recorded (.granted assignment))) :
    let next := (state.reserveGrant limit charge authorized eligible key operation request).2
    let reservationOnly := { state with reservation := next.reservation }
    let dispatchOnly := { state with completion := next.completion }
    (allocation ∈ reservationOnly.reservation.held ∧
      reservationOnly.completion.pendingDispatch key = none) ∧
    (allocation ∉ dispatchOnly.reservation.held ∧
      dispatchOnly.completion.pendingDispatch key =
        some ⟨operation, request.claimant, assignment, request.descriptor⟩) := by
  obtain ⟨allocationState, dispatch⟩ :=
    fresh_grant_installs limit charge authorized eligible state key operation request assignment fresh committed
  dsimp only
  rw [allocationState]
  exact ⟨⟨Finset.mem_union_right _ (List.mem_toFinset.mpr additional), before⟩, unheld, dispatch⟩

end State

end Hydra.ReservedGrant
