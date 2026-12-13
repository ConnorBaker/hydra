module

public import HydraCompletionApi.ResourceReservation
public import HydraNixReportApi.Report

/-! An evaluator's configured rules determine which positive answers
justify realization requests. The caller restricts the rules to the
attributed producer before applying them. -/

namespace Hydra.Controller.NamedEvaluationMaterialization

open Hydra.Completion.ResourceReservation (Charge)
open Hydra.Evaluator

/-- A configured alternative for a selected realization. -/
public structure Placement where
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

/-- Select one output at an exact segmented name in a provisioned stream. -/
public structure Rule where
  /-- The stable evaluator journal authority. -/
  authority : String
  /-- The attributed evaluator profile. -/
  profile : String
  /-- The segmented name selected in the evaluation. -/
  name : List String
  /-- The named output sought in its positive report. -/
  output : String
  /-- The provisioned artifact origin of this evaluator. -/
  originStore : String
  /-- The absolute logical store directory used by the reported derivation. -/
  storeDir : String := "/nix/store"
  /-- Immutable eligible workers, in order of preference. -/
  placements : Array Placement

/-- Select the configured outputs present in the first accepted positive
answer at this exact segmented name. An unresolved path still names an output. -/
public def selectedOutputs (rules : Array Rule) (name : List String) (job : Iets.Job) : Array String :=
  rules.filterMap fun rule =>
    if rule.name == name && job.outputs.any (·.1 == rule.output) then some rule.output else none

end Hydra.Controller.NamedEvaluationMaterialization
