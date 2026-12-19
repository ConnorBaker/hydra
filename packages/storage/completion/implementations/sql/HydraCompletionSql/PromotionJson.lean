module

public import HydraCompletionPromotion.Coordinator
public import Lean.Data.Json.FromToJson.Basic

/-! The route ledgers and PostgreSQL gate compare compact JSON bytes on
replay. Keep their persisted format in sync with the promotion command. -/

namespace Hydra.Completion.Promotion

open Lean (FromJson ToJson)

public section

deriving instance FromJson, ToJson for Position, Route, Request, Fence, Role, Observation, Receipt

end

end Hydra.Completion.Promotion
