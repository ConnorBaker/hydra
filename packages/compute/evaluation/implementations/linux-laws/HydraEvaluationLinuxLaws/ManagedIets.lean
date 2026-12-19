module

public import HydraEvaluationLinux.ManagedIets
import all HydraEvaluationLinux.ManagedIets

/-! Pure command argument laws for managed local evaluation helpers. -/

namespace Hydra.Evaluator.ManagedIets

/-- With the provider fixed by the receipt, equal command arguments recover
the original configured options and input, including their order. -/
public theorem Provider.argv_injective {provider : Provider} {a b : Array String} {x y : String}
    (same : provider.argv a x = provider.argv b y) : a = b ∧ x = y := by
  unfold argv at same
  have len := congrArg Array.size same
  simp only [Array.size_append] at len
  obtain ⟨eq, source⟩ := Array.append_inj same
    (by simpa only [Array.size_append] using Nat.add_right_cancel len)
  exact ⟨(Array.append_right_inj _).mp eq, by simpa using source⟩

end Hydra.Evaluator.ManagedIets
