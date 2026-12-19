module

public import HydraElasticity.WarmPool.Lifecycle
public import HydraAuthority.Fencing
import all HydraElasticity.WarmPool.Lifecycle

/-! An actuator history for one installation. A written intent and its
acknowledgment are separate transitions. The manager can act during the
pending interval, when the record permits neither a handoff nor another
write. The model assumes the provider presents the retained state at each
comparison. -/

namespace Hydra.Controller.WarmPool.Lifecycle

open Hydra.Agent (WorkerInstance)

/-- A successful transition of the retained actuator state. -/
public inductive Step : State → State → Prop where
  /-- Compare the current stable version and install its successor owner. -/
  | handoff (accepted : replace before expected = some after) : Step before after
  /-- Record the requested effect against its exact retained version. -/
  | reserve (accepted : beginWrite before request = some after) : Step before after
  /-- Validate a completion observation against the pending request. -/
  | acknowledge (accepted : Lifecycle.acknowledge request actor = some after) :
      Step (.pending request) after

private def owner : State → Nat
  | .stable version _ => version.owner
  | .pending request => request.before.owner

private def authority (state : State) : Fencing.State Unit := ⟨owner state, ()⟩

private theorem replacement {before after : State} {version : Version}
    (accepted : replace before version = some after) :
    owner before = version.owner ∧ owner after = version.owner + 1 := by
  cases before <;> simp [replace] at accepted
  obtain ⟨rfl, rfl⟩ := accepted
  exact ⟨rfl, rfl⟩

-- Recording or acknowledging an effect preserves authority. Only handoff
-- installs a new owner, even when the worker remains the same.
private theorem Step.projects {before after : State} (step : Step before after) :
    Relation.ReflTransGen Fencing.State.Step (authority before) (authority after) := by
  cases step with
  | handoff accepted =>
    obtain ⟨prior, next⟩ := replacement accepted
    have installed : (authority before).install (owner after) = authority after := by
      rw [Fencing.State.install_eq]
      simp [authority, prior, next, Nat.max_eq_right (Nat.le_succ _)]
    rw [← installed]
    exact .single (.install _ _)
  | reserve accepted =>
    obtain ⟨⟨_, rfl⟩, rfl⟩ := Lifecycle.accepted accepted
    exact .refl
  | acknowledge accepted =>
    unfold Lifecycle.acknowledge at accepted
    split at accepted <;> simp at accepted
    subst after
    exact .refl

private theorem authority_history {before after : State}
    (history : Relation.ReflTransGen Step before after) :
    Relation.ReflTransGen Fencing.State.Step (authority before) (authority after) := by
  induction history with
  | refl => exact .refl
  | tail _ step earlier => exact earlier.trans step.projects

/-- After ownership changes, `beginWrite` rejects an earlier owner's requests
through any finite sequence of reservations, acknowledgments and further
handoffs. -/
public theorem stale_after_handoff {before successor after : State} {expected : Version}
    (handoff : replace before expected = some successor)
    (history : Relation.ReflTransGen Step successor after)
    (request : Request) (old : request.before.owner ≤ expected.owner) :
    beginWrite after request = none := by
  have later := Fencing.State.epoch_le_of_steps (authority_history history)
  change owner successor ≤ owner after at later
  rw [(replacement handoff).2] at later
  have newer : request.before.owner < owner after := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le old) later
  cases tried : beginWrite after request with
  | none => rfl
  | some result =>
    obtain ⟨⟨_, rfl⟩, _⟩ := accepted tried
    exact (Nat.lt_irrefl _ newer).elim

/-- A replacement's acknowledged write retains its exact receipt. The old
owner's request is refused both before and after that acknowledgment. -/
public theorem stale_after_successor_write
    {before successor after : State} {expected : Version} {current prior : Request}
    {observed : Option WorkerInstance}
    (handoff : replace before expected = some successor)
    (reserved : beginWrite successor current = some (.pending current))
    (written : acknowledge current observed = some after)
    (old : prior.before.owner ≤ expected.owner) :
    beginWrite (.pending current) prior = none ∧ beginWrite after prior = none ∧
      receipt after current =
        some {current.before with revision := current.before.revision + 1, actor := observed} := by
  exact ⟨(blocked current prior expected).2.1, stale_after_handoff handoff
    (.tail (.single (.reserve reserved)) (.acknowledge written)) prior old, (consumed written).2⟩

end Hydra.Controller.WarmPool.Lifecycle
