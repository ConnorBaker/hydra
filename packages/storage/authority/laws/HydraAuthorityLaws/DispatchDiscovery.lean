module

public import HydraAuthority.DispatchDiscovery
public import HydraAuthorityLaws.Execution.GrantRecovery

/-! Step-invariant discovery and replay laws for `Hydra.Completion.DispatchDiscovery`. -/

namespace Hydra.Completion.DispatchDiscovery

open GrantRecovery (Receipt Request State)

variable {OperationId Claimant Descriptor : Type*}

/-- In any reachable state, every pending assignment can be discovered. An
unassigned reservation and a terminal generation have no pending assignment. -/
public theorem mem_eligibleKeys_iff_authority
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {state : State OperationId Claimant Descriptor}
    (history : Relation.ReflTransGen State.Step State.empty state) (key : Key) :
    key ∈ eligibleKeys state ↔ ∃ assignment, state.authority key = .pending (some assignment) := by
  rw [mem_eligibleKeys_iff]
  constructor
  · rintro ⟨dispatch, found⟩
    exact ⟨dispatch.assignment, state.pending_dispatch_authority key found⟩
  · rintro ⟨assignment, pending⟩
    obtain ⟨_, _, _, found⟩ := State.pending_dispatch_of_steps history key assignment pending
    exact ⟨_, found⟩

/-- Recovering a recorded receipt preserves the discovery observation, including
when a successful receipt belongs to an older assignment. -/
public theorem observes_replay_iff
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (scope : Set Key) (keys : List Key) (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) (receipt : Receipt)
    (recorded : state.records (key, operation) = some ⟨request, receipt⟩) :
    Observes scope (state.grant key operation request).2 keys ↔ Observes scope state keys := by
  rw [State.replay state key operation request receipt recorded]

end Hydra.Completion.DispatchDiscovery
