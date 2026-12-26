module

public import HydraCompletionApi.EvidencedCompletion
public import HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.AuthorizedCompletion
import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.ReservedGrant

/-! A guarded terminal decision and physical settlement affect independent
observations of the same reservation and completion authority. -/

namespace Hydra.ReservedEvidence

open Hydra.Completion

/-- Reservation, immutable placement grants, and evidenced completion share one authority. -/
public structure State (Allocation Context OperationId Claimant Claim Descriptor Reference : Type*) where
  /-- Capacity and placement policy for this scope. -/
  reservation : Reservation.State Allocation Context
  /-- The authority whose grants govern the evidenced decisions. -/
  completion : Evidenced.State OperationId Claimant (ReservedGrant.Placement Allocation Claim Descriptor) Reference

namespace State

variable {Allocation Context OperationId Claimant Claim Descriptor Reference : Type*}

/-- Forget the evidence while keeping the same allocation inventory and exact grants. -/
public def forget (state : State Allocation Context OperationId Claimant Claim Descriptor Reference) :
    ReservedGrant.State Allocation Context OperationId Claimant Claim Descriptor := ⟨state.reservation, state.completion.authority⟩

/-- Record terminal evidence under the current grant. All holds still count after resolution. -/
public def resolve [DecidableEq Claimant] [DecidableEq Reference]
    (state : State Allocation Context OperationId Claimant Claim Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Authorized.Assignment) (decision : Evidenced.Decision Reference) :
    Authorized.ResolveResult × State Allocation Context OperationId Claimant Claim Descriptor Reference :=
  let result := state.completion.resolve key claimant assignment decision; (result.1, { state with completion := result.2 })

/-- An authorized physical settlement erases exactly its allocation identity.
The caller establishes that the exact occurrence is quiescent. -/
public def settle [DecidableEq Allocation] (state : State Allocation Context OperationId Claimant Claim Descriptor Reference)
    (allocation : Allocation) : Bool × State Allocation Context OperationId Claimant Claim Descriptor Reference :=
  (decide (allocation ∈ state.reservation.held), { state with reservation := { state.reservation with held := state.reservation.held.erase allocation } })

/-- Settling an allocation and presenting a decision commute in state and in
each command's receipt. This concerns interpretation after settlement has
been justified, regardless of which of the two replies is lost. -/
public theorem settle_resolve_commute [DecidableEq Allocation] [DecidableEq Claimant] [DecidableEq Reference]
    (state : State Allocation Context OperationId Claimant Claim Descriptor Reference) (allocation : Allocation)
    (key : Key) (claimant : Claimant) (assignment : Authorized.Assignment) (decision : Evidenced.Decision Reference) :
    let finished := state.resolve key claimant assignment decision
    let settled := state.settle allocation
    let settleAfter := finished.2.settle allocation
    let finishAfter := settled.2.resolve key claimant assignment decision
    settleAfter.2 = finishAfter.2 ∧ settleAfter.1 = settled.1 ∧ finishAfter.1 = finished.1 := ⟨rfl, rfl, rfl⟩

end State
end Hydra.ReservedEvidence
