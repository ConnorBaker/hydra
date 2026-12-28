module

public import HydraCompletionApi.ResourceReservation
public import HydraCompletionApi.BlockingReason
import HydraFoundation.Config
public import Lean.Data.Json

/-! Canonical JSON descriptors for named resource grants and journal replay. -/

namespace Hydra.Completion.ResourceReservation

open Lean (Json FromJson ToJson fromJson? toJson)

public section

deriving instance FromJson, ToJson for Limit, Charge, Binding, NamedBlockingReason

instance [Dimension α] [ToJson α] : ToJson (Canonical α) where
  toJson v := toJson v.entries

instance [d : Dimension α] [DecidableEq α] [FromJson α] : FromJson (Canonical α) where
  fromJson? json := do
    let raw : Array α ← fromJson? json
    let canonical ← Canonical.ofArray raw
    unless canonical.entries == raw do
      throw s!"noncanonical {d.description}"
    return canonical

private def canonicalBinding (work : String) (charges : Canonical Charge) : Binding :=
  ⟨work, charges.entries⟩

/-- Encode a deterministic proposal descriptor for the existing exact
grant and caller-journal ports. Names are unique within one demand. -/
def Binding.encode (binding : Binding) : Except String String := do
  return (toJson (canonicalBinding binding.work (← Canonical.ofArray binding.demand))).compress

/-- Keep the validated name index alongside the exact canonical descriptor.
Re-encoding is checked once; no second parse or independent demand scan. -/
def Binding.indexed (encoded : String) : Except String (Binding × Canonical Charge) :=
  Hydra.Config.decodeCanonical (fun raw => do
    let binding : Binding ← Json.parse raw >>= fromJson?
    let charges ← Canonical.ofArray binding.demand
    return (canonicalBinding binding.work charges, charges))
    (fun pair => (toJson pair.1).compress) encoded "noncanonical resource reservation binding"

/-- Recover work and demand from an exact recorded proposal descriptor. -/
def Binding.decode (encoded : String) : Except String Binding := (indexed encoded).map Prod.fst

end

end Hydra.Completion.ResourceReservation
