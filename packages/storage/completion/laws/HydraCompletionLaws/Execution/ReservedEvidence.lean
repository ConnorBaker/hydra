module

public import HydraCompletionApi.EvidencedCompletion
public import HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.AuthorizedCompletion
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.ReservedGrant

/-! A guarded terminal decision and physical settlement affect independent
observations of the same reservation and completion authority. -/

namespace Hydra.ReservedGrant

open Hydra.Completion

namespace State

variable {Allocation Context OperationId Claimant Claim Descriptor Reference Decision : Type*}

/-- A positive receipt lookup determines the whole result of replay after any
legal completion suffix. No relation between the two capacity views is needed:
replay preserves the *later* view even on a mismatch or a recorded rejection.
This does not authorize a writer or say that a previously granted dispatch is current. -/
public theorem replay_of_lookup {Resource Quantity : Type*}
    [DecidableEq Allocation] [DecidableEq OperationId] [DecidableEq Claimant]
    [DecidableEq Claim] [DecidableEq Descriptor] [DecidableEq Decision]
    [AddCommMonoid Quantity] [LE Quantity] [Fintype Resource] [DecidableLE Quantity]
    {before after : State Allocation Context OperationId Claimant Claim Descriptor Decision}
    (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
    (authorized eligible : Reservation.State Allocation Context →
      Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
    [DecidableRel authorized] [DecidableRel eligible]
    (steps : Relation.ReflTransGen GrantRecovery.State.Step before.completion after.completion)
    (key : Key) (op : OperationId) (request : GrantRecovery.Request Claimant (Placement Allocation Claim Descriptor))
    {result : GrantRecovery.Result} (hit : before.completion.lookupGrantReceipt key op request = some result) :
    after.reserveGrant limit charge authorized eligible key op request = (.grant result, after) := by
  have kept := GrantRecovery.State.lookupGrantReceipt_survives_steps steps key op request hit
  obtain ⟨row, stored, _⟩ := Option.map_eq_some_iff.mp kept
  simp [reserveGrant, stored, after.completion.lookupGrantReceipt_agrees_with_replay key op request kept]

/-- Forget the evidence while keeping the same allocation inventory and exact grants. -/
public def forget (state : State Allocation Context OperationId Claimant Claim Descriptor (Evidenced.Decision Reference)) :
    ReservedGrant.State Allocation Context OperationId Claimant Claim Descriptor := ⟨state.reservation, state.completion.map Evidenced.Decision.status⟩

/-- Record a terminal decision under the current grant. All holds still count after resolution. -/
public def resolve [DecidableEq Claimant] [DecidableEq Decision]
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision) (key : Key)
    (claimant : Claimant) (assignment : Authorized.Assignment) (decision : Decision) :
    Authorized.ResolveResult × State Allocation Context OperationId Claimant Claim Descriptor Decision :=
  let result := state.completion.resolve key claimant assignment decision; (result.1, { state with completion := result.2 })

/-- An authorized physical settlement erases exactly its allocation identity.
The caller establishes that the exact occurrence is quiescent. -/
public def settle [DecidableEq Allocation] (state : State Allocation Context OperationId Claimant Claim Descriptor Decision)
    (allocation : Allocation) : Bool × State Allocation Context OperationId Claimant Claim Descriptor Decision :=
  (decide (allocation ∈ state.reservation.held), { state with reservation := { state.reservation with held := state.reservation.held.erase allocation } })

/-- Settling an allocation and presenting a decision commute in state and in
each command's receipt. This concerns interpretation after settlement has
been justified, regardless of which of the two replies is lost. -/
public theorem settle_resolve_commute [DecidableEq Allocation] [DecidableEq Claimant] [DecidableEq Decision]
    (state : State Allocation Context OperationId Claimant Claim Descriptor Decision) (allocation : Allocation)
    (key : Key) (claimant : Claimant) (assignment : Authorized.Assignment) (decision : Decision) :
    let finished := state.resolve key claimant assignment decision
    let settled := state.settle allocation
    let settleAfter := finished.2.settle allocation
    let finishAfter := settled.2.resolve key claimant assignment decision
    settleAfter.2 = finishAfter.2 ∧ settleAfter.1 = settled.1 ∧ finishAfter.1 = finished.1 := ⟨rfl, rfl, rfl⟩

end State
end Hydra.ReservedGrant
