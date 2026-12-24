module

public import HydraSystemLaws.Store.PublicationRefinement
public import HydraNixExecutionLaws.NixExecutionBoundary.JointFence

/-!
# End-to-end Nix realization refinement

Re-exports the realization modules whose component theorems are pinned directly
by Blueprint claim `nix-realization-refinement`:
- `Hydra.Agent.NixInvocation.realized`
- `Hydra.Store.Realization.Bundle.checkDemand_iff`
- `Hydra.Agent.NixExecutionBoundary.NamedDemand.completed`

(The former 4-way disjoint wrapper `nix_realization_refinement` was removed so
independent realization, demand-checking, generated-derivation audit, and
static named-demand claims are pinned directly without stapling unrelated
states.)
-/
