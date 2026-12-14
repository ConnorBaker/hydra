module

public import HydraCompletion.PromotionRoute.Spec

/-! Callers of the promotion route authority depend on committed observations
and exact operation receipts. Different callers may open independent clients
of this authority. A failed connection supplies no routing observation. -/

namespace Hydra.Completion.PromotionRoute

open Hydra.Completion.Promotion

/-- Result of binding the immutable initial route of a scope. -/
public inductive Provision where
  | created
  | existing
  | conflict
  | invalid
  deriving DecidableEq, Repr

/-- The callable route authority. Deployments authorize provisioning and
promotion separately from routing observations. A failed or pending observation
cannot select a writer. The data writer must still fence once-issued routes. -/
public structure Store where
  /-- Bind the initial route and watermark for this scope once. -/
  provision : String → Route → Position → IO Provision
  /-- Read one committed view, including any exact pending request. -/
  observe : String → IO View
  /-- Reserve, publish, and recover the first exact receipt. -/
  routes : Routes

end Hydra.Completion.PromotionRoute
