module

public import HydraFoundation.Config.Derive
public import HydraNixActivityApi.Activity.Types
public import Lean.Data.Json

/-! JSON codecs for realization activities and logs. -/

namespace Hydra.Store.Realization

open Lean

public section

deriving instance Hydra.Config.JsonEnumCamel for ActivityKind, ActivityOutcome

deriving instance ToJson for Activity

deriving instance ToJson for Log

end

end Hydra.Store.Realization
