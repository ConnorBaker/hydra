module

public import HydraStoreApi.NamedReceipt.Handoff
public import HydraStore.NamedReceipt

namespace Hydra.Store.NamedReceipt.Handoff

/-- The saved report for the configured local registry. -/
public abbrev Saved (claim : Claim) (registry : Retention.Registry) (json : Lean.Json) :=
  Bound claim registry.directory.toString registry.destination json

/-- Validate a saved report against the receiving registry configuration. -/
public def checkSaved (claim : Claim) (registry : Retention.Registry) (json : Lean.Json) :
    Except String (Saved claim registry json) :=
  checkBound claim registry.directory.toString registry.destination json


/-- Check the saved reply, then require a live observation at its exact
reference. Never install or repair a binding on this path. -/
public def recheck (claim : Claim) (registry : Retention.Registry) (json : Lean.Json) :
    IO (Confirmed claim) :=
  match checkSaved claim registry json with
  | .error msg => throw (IO.userError msg)
  | .ok saved => observe claim registry saved.reference


end Hydra.Store.NamedReceipt.Handoff
