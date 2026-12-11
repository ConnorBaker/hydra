module

public import Mathlib.Data.Set.Basic

/-! Evidence demands and their operations at a fixed accepted context. -/

namespace Hydra

/-- The results justified by a given set of accepted facts. -/
public abbrev Demand (Fact Result : Type*) := Set Fact → Set Result

namespace Demand

variable {Fact A B : Type*}

/-- Use a justified result in a further demand in the same evidence context. -/
public def bind (demand : Demand Fact A) (next : A → Demand Fact B) : Demand Fact B :=
  fun facts => {result | ∃ value ∈ demand facts, result ∈ next value facts}

/-- Observe a composed demand by taking both results in the same context. -/
public theorem mem_bind (demand : Demand Fact A) (next : A → Demand Fact B)
    (facts : Set Fact) (result : B) :
    result ∈ bind demand next facts ↔ ∃ value ∈ demand facts, result ∈ next value facts := by
  simp only [bind, Set.mem_ofPred_eq]

/-- Interpret a demand with some accepted facts already supplied. -/
public def residual (demand : Demand Fact A) (accepted : Set Fact) : Demand Fact A :=
  fun later => demand (accepted ∪ later)

/-- Observe a residual demand with the already accepted facts included. -/
public theorem residual_apply (demand : Demand Fact A) (accepted later : Set Fact) :
    residual demand accepted later = demand (accepted ∪ later) := by
  simp only [residual]

/-- Supplying the same facts to both parts preserves dependent composition. -/
public theorem residual_bind (demand : Demand Fact A) (next : A → Demand Fact B)
    (accepted : Set Fact) :
    residual (bind demand next) accepted =
      bind (residual demand accepted) (fun value => residual (next value) accepted) := by
  funext facts
  ext result
  simp only [residual_apply, mem_bind]

end Demand
end Hydra
