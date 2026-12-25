module

public import HydraCompletionApi.ResourceReservation
public import HydraCompletionApi.BlockingReason
import HydraFoundation.Config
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
def Binding.decode (encoded : String) : Except String Binding :=
  Hydra.Config.decodeCanonical
    (fun raw => do
      let binding : Binding ← Json.parse raw >>= fromJson?
      let _ ← binding.encode
      return binding)
    (fun binding => binding.encode.toOption.getD "")
    encoded "noncanonical resource reservation binding"

end

end Hydra.Completion.ResourceReservation
