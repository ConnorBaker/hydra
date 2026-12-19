module

public import HydraStore.RealizationObservations
import all HydraStore.RealizationObservations

/-! Laws for named-store realization observations. -/

namespace Hydra.Store.Realization

/-- A bundle supplies a named output exactly through its own derivation. -/
public theorem Bundle.interpretation_output_iff (bundle : Bundle) (derivation name path : String) :
    bundle.interpretation.output derivation name = some path ↔
      derivation = bundle.derivationPath ∧ bundle.output? name = some path := by
  simp only [Hydra.Realization.Interpretation.output_eq, Bundle.interpretation]
  by_cases same : derivation = bundle.derivationPath <;> simp [same]
