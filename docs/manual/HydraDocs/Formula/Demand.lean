import Hydra.Denotation.JointExecution

/-! The demand and execution laws in the notation of the design chapter. -/

namespace HydraDocs.Formula

open Hydra Hydra.Joint

theorem demand (F A : Type*) : Demand F A = (Set F → Set A) := rfl

theorem bind {F A B : Type*} (D : Demand F A) (K : A → Demand F B) (E : Set F) (b : B) :
    b ∈ Demand.bind D K E ↔ ∃ a ∈ D E, b ∈ K a E :=
  Demand.mem_bind D K E b

theorem residual {F A : Type*} (D : Demand F A) (X E : Set F) :
    Demand.residual D X E = D (X ∪ E) :=
  Demand.residual_apply D X E

theorem frame (C B : Type*) : Frame C B = (C × List B) := rfl

theorem plans {C B : Type*} (p q : List (Effect C B)) (x z : Frame C B) :
    (x, z) ∈ run (p ++ q) ↔ ∃ y, (x, y) ∈ run p ∧ (y, z) ∈ run q := by
  rw [run_append, SetRel.mem_comp]

end HydraDocs.Formula
