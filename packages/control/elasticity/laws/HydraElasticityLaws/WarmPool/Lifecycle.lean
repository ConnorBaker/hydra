module

public import HydraElasticity.WarmPool.Lifecycle
public import HydraAuthority.Fencing
import HydraSemantics.FencedCell
import all HydraElasticity.WarmPool.Lifecycle

/-! An actuator history for one installation. A written intent and its
acknowledgment are separate transitions. The manager can act during the
pending interval, when the record permits neither a handoff nor another
write. The model assumes the provider presents the retained state at each
comparison. -/

namespace Hydra.Controller.WarmPool.Lifecycle

open Hydra.Agent (WorkerInstance)
open Hydra.Semantics.FencedCell

/-- A successful transition of the retained actuator state. -/
public inductive Step : State → State → Prop where
  /-- Compare the current stable version and install its successor owner. -/
  | handoff (accepted : replace before expected = some after) : Step before after
  /-- Record the requested effect against its exact retained version. -/
  | reserve (accepted : beginWrite before request = some after) : Step before after
  /-- Validate a completion observation against the pending request. -/
  | acknowledge (accepted : Lifecycle.acknowledge request actor = some after) :
      Step (.pending request) after

private abbrev CASValue := String × UInt64 × Option WorkerInstance

private def toCASVersion (v : Version) : TwoPhaseCAS.Version CASValue :=
  ⟨v.owner, v.revision, (v.installation, v.claimant, v.actor)⟩

private theorem toCASVersion_inj {a b : Version} (h : toCASVersion a = toCASVersion b) :
    a = b := by
  cases a; cases b
  simp only [toCASVersion, TwoPhaseCAS.Version.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨ho, hr, hi, hc, ha⟩ := h
  simp [ho, hr, hi, hc, ha]

private def toCASPhase : State → TwoPhaseCAS.Phase CASValue Request
  | .stable v r => .stable (toCASVersion v) r
  | .pending req => .pending (toCASVersion req.before) req

private theorem toCAS_replace (s t : State) (v : Version)
    (h : replace s v = some t) :
    TwoPhaseCAS.replace (toCASPhase s) (toCASVersion v) = some (toCASPhase t) := by
  cases s with
  | pending => simp [replace] at h
  | stable cur rec =>
    simp only [replace] at h
    split at h
    · rename_i eq
      subst eq
      cases h
      simp [toCASPhase, TwoPhaseCAS.replace, toCASVersion]
    · contradiction

private theorem toCAS_beginWrite (s : State) (req : Request) :
    (beginWrite s req).map toCASPhase =
      TwoPhaseCAS.beginWrite (toCASPhase s) (toCASVersion req.before) req := by
  cases s with
  | pending => rfl
  | stable cur rec =>
    by_cases eq : cur = req.before
    · subst eq
      simp [beginWrite, TwoPhaseCAS.beginWrite, toCASPhase]
    · have neq : toCASVersion cur ≠ toCASVersion req.before := fun h => eq (toCASVersion_inj h)
      simp [beginWrite, TwoPhaseCAS.beginWrite, toCASPhase, eq, neq]

private theorem toCAS_acknowledge {req : Request} {actor : Option WorkerInstance} {after : State}
    (h : Lifecycle.acknowledge req actor = some after) :
    toCASPhase after =
      TwoPhaseCAS.commit (toCASVersion req.before) req
        (req.before.installation, req.before.claimant, actor) := by
  unfold Lifecycle.acknowledge at h
  split at h <;> simp at h
  subst after
  rfl

private theorem Step.toCAS {before after : State} (step : Step before after) :
    TwoPhaseCAS.Step (toCASPhase before) (toCASPhase after) := by
  cases step with
  | handoff h => exact .handoff (toCAS_replace _ _ _ h)
  | reserve h =>
    have := toCAS_beginWrite before ‹Request›
    rw [h] at this
    exact .reserve this.symm
  | acknowledge h =>
    rw [toCAS_acknowledge h]
    exact .commit _ _ _

private theorem history_toCAS {before after : State}
    (history : Relation.ReflTransGen Step before after) :
    Relation.ReflTransGen TwoPhaseCAS.Step (toCASPhase before) (toCASPhase after) := by
  induction history with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step.toCAS

/-- After ownership changes, `beginWrite` rejects an earlier owner's requests
through any finite sequence of reservations, acknowledgments and further
handoffs. -/
public theorem stale_after_handoff {before successor after : State} {expected : Version}
    (handoff : replace before expected = some successor)
    (history : Relation.ReflTransGen Step successor after)
    (request : Request) (old : request.before.owner ≤ expected.owner) :
    beginWrite after request = none := by
  have noneCAS := TwoPhaseCAS.stale_after_handoff (toCAS_replace before successor expected handoff)
    (history_toCAS history) (expected' := toCASVersion request.before) request
    (by simpa [toCASVersion] using old)
  have mapNone := toCAS_beginWrite after request
  rw [noneCAS] at mapNone
  exact Option.map_eq_none_iff.mp mapNone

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
