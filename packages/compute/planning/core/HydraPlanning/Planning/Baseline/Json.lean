module

public import HydraPlanning.Planning.Baseline

/-! The same pair format is used by local collectors and remote relays. -/

namespace Hydra.Controller.Planning.Baseline

open Hydra.Usage Lean

deriving instance FromJson for PhaseSampler.Reading, Scheduler.HeldLoad.Meter, Scheduler.HeldLoad.Budget, Pair
deriving instance ToJson for PhaseSampler.Reading, Scheduler.HeldLoad.Meter, Pair

/-- Operator configuration for a protected sample file. Retain the original flat JSON fields. -/
public structure FilePolicy where
  /-- The configured meter identity and measurement basis. -/
  expected : Scheduler.HeldLoad.Meter
  /-- Maximum age of the first reading at the decision cut, in microseconds. -/
  maxAgeUsec : Nat
  /-- Maximum interval from the final reading to the end of a predicted slot, in microseconds. -/
  persistUsec : Nat
  /-- The protected file containing the pair supplied to the binding policy. -/
  sample : System.FilePath
  deriving FromJson

/-- The expected meter comes from configuration, independently of the pair read. -/
public def FilePolicy.toPolicy (file : FilePolicy) : Policy :=
  ⟨file.expected, file.maxAgeUsec, file.persistUsec⟩

/-- Relocating a file preserves the time and identity check on the same measurement. -/
public theorem FilePolicy.bindAt_set_sample (file : FilePolicy) (path : System.FilePath)
    (cut : Nat) (pair : Pair) :
    bindAt cut { file with sample := path }.toPolicy pair = bindAt cut file.toPolicy pair := by
  simp [FilePolicy.toPolicy]

/-- Preserve both elapsed endpoints and the provider's UTC calibration. -/
public def Pair.encode (pair : Pair) : Json := toJson pair

end Hydra.Controller.Planning.Baseline
