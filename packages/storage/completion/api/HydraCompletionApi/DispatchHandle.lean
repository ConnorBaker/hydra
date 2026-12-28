module

public import HydraCompletionApi.GrantRecovery

/-! A grant identifies an attempt within a ledger. The ledger, route and
execution occurrence remain separate inputs at their respective boundaries. -/

namespace Hydra.Agent

/-- The exact association of a logical generation with one immutable dispatch.
Keep the projections for key- and assignment-indexed storage operations. -/
public structure ExecutionAuthority.Handle (OperationId Claimant Descriptor : Type*) extends
    key : Completion.Key, dispatch : Completion.GrantRecovery.Dispatch OperationId Claimant Descriptor where
  deriving DecidableEq

/-- The native ledger uses UInt64 operation and claimant ids and a text descriptor. -/
public abbrev Control.DispatchHandle := ExecutionAuthority.Handle UInt64 UInt64 String

end Hydra.Agent
