module

public import HydraFoundation.Demand
public import Mathlib.Data.Set.Functor
import all HydraFoundation.Demand

/-! Algebraic and monadic laws for evidence demands. -/

namespace Hydra.Demand

variable {Fact A B : Type*}

universe u

public instance instMonadDemand (Fact : Type u) : Monad (Demand Fact) where
  pure a _ := {a}
  bind := Demand.bind

public instance instLawfulMonadDemand (Fact : Type u) : LawfulMonad (Demand Fact) := by
  refine LawfulMonad.mk' (Demand Fact) ?_ ?_ ?_
  · intro α x; funext facts; ext b
    simp [Functor.map, Demand.bind]
  · intro α β a f; funext facts; ext b
    simp [Bind.bind, Pure.pure, Demand.bind]
  · intro α β γ x f g; funext facts; ext c
    simp only [Bind.bind, Demand.bind, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, ⟨a, ha, hb⟩, hc⟩; exact ⟨a, ha, b, hb, hc⟩
    · rintro ⟨a, ha, b, hb, hc⟩; exact ⟨b, ⟨a, ha, hb⟩, hc⟩

end Hydra.Demand
