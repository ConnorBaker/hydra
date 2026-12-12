module

public import Hydra.Controller.Planning.Baseline

/-! The same pair format is used by local collectors and remote relays. -/

namespace Hydra.Controller.Planning.Baseline

open Hydra.Usage Lean

deriving instance ToJson for PhaseSampler.Reading, Scheduler.HeldLoad.Meter, Pair

/-- Preserve both elapsed endpoints and the provider's UTC calibration. -/
public def Pair.encode (pair : Pair) : Json := toJson pair

end Hydra.Controller.Planning.Baseline
