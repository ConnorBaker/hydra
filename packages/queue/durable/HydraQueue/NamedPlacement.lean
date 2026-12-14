module

public import HydraCompletionApi.ResourceReservation

namespace Hydra.Controller

open Hydra.Completion.ResourceReservation (Charge)

/-- A configured alternative for a selected realization. -/
public structure NamedEvaluationMaterialization.Placement where
  /-- Stable identifier within this realization request. -/
  id : String
  /-- The eligible worker named to the planner. -/
  worker : String
  /-- The trusted operation identity for attaching this placement. -/
  operation : UInt64
  /-- The authorized claimant. -/
  claimant : UInt64
  /-- The worker profile that interprets this exact realization. -/
  profile : String
  /-- The target store configured for this placement. -/
  targetStore : String
  /-- The placement's exact named demand. -/
  demand : Array Charge

/-- Direct and evaluator-backed requests share the original placement type. -/
public abbrev NamedPlacement := NamedEvaluationMaterialization.Placement

end Hydra.Controller
