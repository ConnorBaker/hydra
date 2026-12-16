module

public import Mathlib.Logic.Relation

/-!
# Publication authority

A mutable resource has an observed value and a current assignment epoch.
An authority update installs its epoch at the destination that commits the
publication. Each successor assignment uses a greater epoch for that resource.
Authorization and publication use one state transition. This state tracks the
published value, while the request protocol determines terminal outcomes.
-/

namespace Hydra.Fencing

/-- The state of one publication destination, with authority scoped to this resource. -/
public structure State (Value : Type*) where
  /-- The currently authorized assignment epoch. -/
  epoch : Nat
  /-- The value visible to readers. -/
  observation : Value

namespace State

variable {Value : Type*}

/-- Install an authorized epoch. An older or repeated install leaves authority unchanged. -/
public def install (state : State Value) (epoch : Nat) : State Value :=
  { state with epoch := max state.epoch epoch }
/-- Installation keeps the visible value and never lowers the authorized epoch. -/
public theorem install_eq (state : State Value) (epoch : Nat) :
    state.install epoch = ⟨max state.epoch epoch, state.observation⟩ := by rfl


/-- Commit a value from the currently authorized epoch. -/
public def publish (state : State Value) (epoch : Nat) (value : Value) : State Value :=
  if epoch = state.epoch then { state with observation := value } else state

/-- A publication from an older assignment leaves the entire destination unchanged. -/
public theorem publish_stale (state : State Value) {epoch : Nat} (stale : epoch < state.epoch)
    (value : Value) : state.publish epoch value = state := by
  simp [publish, Nat.ne_of_lt stale]

/-- A destination transition is an authority install or an atomic guarded publication. -/
public inductive Step : State Value → State Value → Prop where
  | install (state : State Value) (epoch : Nat) : Step state (state.install epoch)
  | publish (state : State Value) (epoch : Nat) (value : Value) :
      Step state (state.publish epoch value)

private theorem Step.epoch_le {before after : State Value} (step : Step before after) :
    before.epoch ≤ after.epoch := by
  cases step with
  | install epoch => exact Nat.le_max_left before.epoch epoch
  | publish epoch value =>
    by_cases authorized : epoch = before.epoch <;> simp [State.publish, authorized]

/-- Each finite destination history preserves or advances the current authority. -/
public theorem epoch_le_of_steps {before after : State Value}
    (steps : Relation.ReflTransGen Step before after) : before.epoch ≤ after.epoch := by
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step ih => exact Nat.le_trans ih step.epoch_le

/-- An installed epoch fences every older publication through subsequent destination steps. -/
public theorem stale_after_install {before after : State Value} {stale installed : Nat}
    (older : stale < installed) (steps : Relation.ReflTransGen Step (before.install installed) after)
    (value : Value) : after.publish stale value = after :=
  after.publish_stale
    (Nat.lt_of_lt_of_le older (Nat.le_trans (Nat.le_max_right before.epoch installed) (epoch_le_of_steps steps)))
    value

end State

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
