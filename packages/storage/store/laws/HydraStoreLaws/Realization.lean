module

public import HydraStoreApi.Realization
public import Mathlib.Data.Set.Operations

/-! Joint-projection laws and counterexamples for realization witnesses. -/

namespace Hydra.Realization

variable {A B : Type*}

/-- Querying the outputs independently preserves the joint answer exactly
when every recombination of outputs from two admissible pairs is admissible. -/
public theorem independent_projections_exact_iff (joint : Set (A × B)) :
    (Prod.fst '' joint) ×ˢ (Prod.snd '' joint) = joint ↔
      ∀ x ∈ joint, ∀ y ∈ joint, (x.1, y.2) ∈ joint := by
  constructor
  · intro equal x hx y hy
    rw [← equal]
    exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
  · intro recombine
    apply Set.ext
    rintro ⟨a, b⟩
    constructor
    · rintro ⟨⟨x, hx, ha⟩, ⟨y, hy, hb⟩⟩
      simpa only [ha, hb] using recombine x hx y hy
    · intro hp
      exact ⟨⟨(a, b), hp, rfl⟩, ⟨(a, b), hp, rfl⟩⟩

/-- The two equal-coordinate Boolean pairs permit a mixed pair in the
product of their projections. No admissible pair witnesses that answer. -/
public theorem independent_projections_can_add_outcomes :
    ∃ joint : Set (Bool × Bool),
      (false, true) ∈ (Prod.fst '' joint) ×ˢ (Prod.snd '' joint) ∧
      (false, true) ∉ joint := by
  let joint : Set (Bool × Bool) := {pair | pair.1 = pair.2}
  refine ⟨joint, ⟨⟨(false, false), rfl, rfl⟩, ⟨(true, true), rfl, rfl⟩⟩, ?_⟩
  intro included
  change false = true at included
  exact Bool.noConfusion included

end Hydra.Realization
