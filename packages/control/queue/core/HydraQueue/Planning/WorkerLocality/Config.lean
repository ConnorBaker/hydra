module

public import Lean.Data.Json

namespace Hydra.Controller.Planning.WorkerLocality

/-- Bounds for one optional comparison, including its observations. -/
public structure Config where
  /-- Exclusive age limit from the start of the comparison. -/
  timeoutMs : Nat
  /-- Maximum number of alternatives across all selected requests. -/
  maxOffers : Nat
  deriving Lean.FromJson

end Hydra.Controller.Planning.WorkerLocality
