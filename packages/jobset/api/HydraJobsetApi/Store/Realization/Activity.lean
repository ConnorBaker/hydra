module

public import HydraJobsetApi.Store.Realization.Activity.Types
public import Lean.Data.Json

/-! JSON codecs for realization activities and logs. -/

namespace Hydra.Store.Realization

open Lean

public section

instance : ToJson ActivityKind := ⟨fun kind => toJson (match kind with
  | .build => "build"
  | .substitute => "substitute"
  | .copy => "copy")⟩

instance : ToJson ActivityOutcome := ⟨fun status => toJson (match status with
  | .succeeded => "succeeded"
  | .failed => "failed")⟩

deriving instance ToJson for Activity

deriving instance ToJson for Log

end

end Hydra.Store.Realization
