module

public import HydraAuthority.Fencing
import all HydraAuthority.Fencing

/-! Precheck counterexample for epoch-based fencing. -/

namespace Hydra.Fencing

/-- The old assignment passes a precheck, then a newer assignment publishes.
A delayed unconditional write changes that new observation. The same delayed
write through the destination guard leaves the state unchanged. -/
public theorem precheck_does_not_fence {Value : Type*} (before : State Value) (checked next : Nat)
    (precheck : checked = before.epoch) (advance : before.epoch < next)
    (oldValue newValue : Value) (distinct : oldValue ≠ newValue) :
    let current := (before.install next).publish next newValue
    let delayed := { current with observation := oldValue }
    current.observation = newValue ∧ delayed.observation ≠ current.observation ∧
      current.publish checked oldValue = current := by
  dsimp only
  have atNext : (before.install next).epoch = next :=
    Nat.max_eq_right (Nat.le_of_lt advance)
  have committed :
      (before.install next).publish next newValue = { before.install next with observation := newValue } := by
    simp [State.publish, atNext]
  rw [committed]
  refine ⟨rfl, distinct, State.publish_stale _ ?_ oldValue⟩
  change checked < (before.install next).epoch
  rw [precheck, atNext]
  exact advance

end Hydra.Fencing
