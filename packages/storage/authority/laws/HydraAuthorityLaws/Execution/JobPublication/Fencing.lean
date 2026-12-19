module

public import HydraAuthority.Fencing
import all HydraAuthority.Fencing

/-! Release order at a mutable publication destination. -/

namespace Hydra.Fencing.State

variable {Value : Type*}

/-- An epoch lower bound is all the destination can infer about a later
state under the current guard. A writer at the final epoch may supply any
observation, including one from an earlier release. -/
public theorem steps_iff_epoch_le {before after : State Value} :
    Relation.ReflTransGen Step before after ↔ before.epoch ≤ after.epoch := by
  refine ⟨epoch_le_of_steps, fun le => ?_⟩
  have written : (before.install after.epoch).publish after.epoch after.observation = after := by
    simp [install, publish, Nat.max_eq_right le]
  exact written ▸ (Relation.ReflTransGen.single (Step.install before after.epoch)).tail
    (Step.publish _ after.epoch after.observation)

/-- At the write itself a publication preserves release order exactly when
its epoch differs from the installed one or its release is at least as new. -/
public theorem publish_preserves_iff (release : Value → Nat) (current : State Value)
    (epoch : Nat) (value : Value) :
    release current.observation ≤ release (current.publish epoch value).observation ↔
      epoch ≠ current.epoch ∨ release current.observation ≤ release value := by
  by_cases eq : epoch = current.epoch <;> simp [publish, eq]

/-- A request that passed the epoch check may be delayed across arbitrary
destination steps. It cannot roll back the release at any later cut exactly
when its value already has greatest release among all possible values. -/
public theorem delayed_preserves_iff (release : Value → Nat) (checked : State Value)
    (value : Value) :
    (∀ current, Relation.ReflTransGen Step checked current →
      release current.observation ≤ release (current.publish checked.epoch value).observation) ↔
      ∀ other, release other ≤ release value := by
  constructor
  · intro safe other
    have ok := safe ⟨checked.epoch, other⟩ (steps_iff_epoch_le.mpr (Nat.le_refl _))
    exact ((publish_preserves_iff ..).mp ok).resolve_left (fun h => h rfl)
  · intro greatest current _
    exact (publish_preserves_iff ..).mpr (.inr (greatest _))

end Hydra.Fencing.State
