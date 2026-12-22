module

public import HydraCompletionApi.ResourceReservation
public import HydraCompletionApi.BlockingReason
import HydraFoundation.Distinct
public import Lean.Data.Json

/-! Canonical JSON descriptors for named resource grants and journal replay. -/

namespace Hydra.Completion.ResourceReservation

open Lean (Json FromJson ToJson fromJson? toJson)

public section

deriving instance FromJson, ToJson for Limit, Charge, Binding, NamedBlockingReason

/-- Encode a deterministic proposal descriptor for the existing exact
grant and caller-journal ports. Names are unique within one demand. -/
def Binding.encode (binding : Binding) : Except String String := do
  unless binding.demand.all (fun charge => !charge.name.trimAscii.isEmpty) &&
      binding.demand.allDistinctBy (·.name) do
    throw "resource demand requires distinct nonblank names"
  let ordered := binding.demand.qsort (fun left right => left.name < right.name)
  return (toJson { binding with demand := ordered }).compress

/-- Recover work and demand from an exact recorded proposal descriptor. -/
def Binding.decode (encoded : String) : Except String Binding := do
  let binding : Binding ← Json.parse encoded >>= fromJson?
  unless (← binding.encode) == encoded do throw "noncanonical resource reservation binding"
  return binding

end

end Hydra.Completion.ResourceReservation
