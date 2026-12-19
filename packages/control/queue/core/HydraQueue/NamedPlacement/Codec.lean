module

public import HydraQueue.NamedPlacement
public import Lean.Data.Json.FromToJson.Basic
import HydraCompletionApi.ResourceReservation.Json

namespace Hydra.Controller.NamedEvaluationMaterialization

open Lean (FromJson ToJson)

public section

deriving instance FromJson, ToJson for Placement

end

end Hydra.Controller.NamedEvaluationMaterialization
