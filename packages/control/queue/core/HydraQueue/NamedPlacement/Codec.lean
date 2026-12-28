module

public import HydraQueue.NamedPlacement
public import HydraNixApi.Report
public import Lean.Data.Json.FromToJson.Basic
import HydraCompletionApi.ResourceReservation.Json

namespace Hydra.Controller.NamedEvaluationMaterialization

open Lean (FromJson ToJson)

public section

deriving instance FromJson, ToJson for Placement

/-- A prepared renderer shares its configured resource lookup across offers. -/
structure Render where
  offer : String → String → String → Hydra.Evaluator.Iets.Job → Placement → Except String Lean.Json
  validate : String → String → String → Array Placement → Except String Unit

end

end Hydra.Controller.NamedEvaluationMaterialization
