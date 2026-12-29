module

public import HydraQueue.NamedPlacement
public import HydraNixApi.Report
import HydraFoundation.Distinct

/-! An evaluator's configured rules determine which positive answers
justify realization requests. The caller restricts the rules to the
attributed producer before applying them. -/

namespace Hydra.Controller.NamedEvaluationMaterialization

open Hydra.Evaluator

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
  let requested := (rules.filter (·.name == name)).map Rule.output
  let available := job.outputs.lookupByKey Prod.fst requested.size
  requested.filter fun output => (available.get output).isSome

end Hydra.Controller.NamedEvaluationMaterialization
