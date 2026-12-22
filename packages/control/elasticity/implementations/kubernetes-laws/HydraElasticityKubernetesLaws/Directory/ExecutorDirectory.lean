module

public import HydraElasticityKubernetes.Directory.ExecutorDirectory
public import HydraElasticityKubernetesLaws.WarmPool.Readiness
public import HydraQueue.Directory.ExecutorDirectory
public import HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraWorker.ReservationScope.Core
public import HydraFoundationProof.WP
public import HydraDirectoryLaws.ExecutorDirectory
public import HydraQueueLaws.Directory.ExecutorDirectory
import all HydraElasticityKubernetes.Directory.ExecutorDirectory
import all HydraElasticityKubernetes.WarmPool
import all HydraQueue.Directory.ExecutorDirectory
import all HydraDirectorySession.Protocol.ExecutorRegistration

/-! Directory refresh, drain continuity, and post-refresh admission laws
for Kubernetes executor directories. -/

namespace Hydra.Controller.ExecutorDirectory

open Hydra.Agent (WorkerInstance)
open Hydra.GrantProposal (Call)
open Hydra.Protocol.ExecutorRegistration (AtomicAt submit readback_iff submit_effect)
open Relation (ReflTransGen)
open Hydra.WP Std.WP

set_option experimental.vcgen true

namespace Kubernetes

open WarmPool.Kubernetes

variable {Route : Type}

/-- The directory either confirmed the original comparison by a second
read or acknowledged a conditional replacement of the serving UID. -/
@[expose] public def Confirmed (directory : Provider Route) (id : Identity) (role : Role)
    (revision : Nat) (entry : Entry Route) (worker : WorkerInstance) (s t : World) : Prop :=
  (entry.worker = worker ∧ ∃ current, directory.read s = .ok current t ∧
    current.identity = id ∧ current.revision role = revision) ∨
  (entry.worker ≠ worker ∧
    directory.update id role revision (.register worker entry.route) s = .ok true t)

private theorem confirmed {directory : Provider Route} {id : Identity} {role : Role}
    {revision : Nat} {entry : Entry Route} {worker : WorkerInstance} {s t : World}
    (ok : confirm directory id role revision entry worker s = .ok true t) :
    Confirmed directory id role revision entry worker s t := by
  unfold confirm at ok
  split at ok
  · rename_i eq
    obtain ⟨current, _, read, rest⟩ := EIO.bind_ok ok
    obtain ⟨truth, ⟨⟩⟩ := EIO.pure_ok rest
    exact .inl ⟨eq, current, read, of_decide_eq_true truth⟩
  · exact .inr ⟨by assumption, ok⟩

section Admission

variable {id : Identity} {role : Role} {worker : WorkerInstance}
  {initial seen : Snapshot Route} {directory : Provider Route} {entry : Entry Route}
  {s t : World}

/-- Apply to the confirmation returned by `refresh_ready`. Re-reading an
unchanged instance keeps the role revision. Replacing it consumes one
revision. A later observation must show this enabled instance and route
at that revision, or advance strictly beyond it. -/
public theorem Confirmed.readback
    (confirmed : Confirmed directory id role (initial.revision role) entry worker s t)
    (present : initial.lookup role = some entry) (active : entry.draining = false)
    (reread : entry.worker = worker → ∀ current, directory.read s = .ok current t →
      (initial.observation role).Advances (current.observation role) ∧
      (current.observation role).Advances (seen.observation role))
    (replace : entry.worker ≠ worker → ∃ before after,
      AtomicAt directory ⟨id, role, initial.revision role, .register worker entry.route⟩
        s t before after ∧ (after.observation role).Advances (seen.observation role)) :
    let revision := if entry.worker = worker then initial.revision role else initial.revision role + 1
    seen.identity = id ∧
      ((seen.revision role = revision ∧ seen.lookup role = some ⟨worker, entry.route, false⟩) ∨
        revision < seen.revision role) := by
  intro revision
  rcases confirmed with ⟨same, current, read, scope, _⟩ | ⟨different, applied⟩
  · obtain ⟨first, later⟩ := reread same current read
    obtain ⟨scope', h⟩ := first.trans later
    have value : entry = ⟨worker, entry.route, false⟩ := by rw [← same, ← active]
    exact ⟨scope'.symm.trans (first.1.trans scope),
      by simpa only [Snapshot.observation, revision, ite_eq_left same, present, ← value] using h⟩
  · obtain ⟨before, after, atomic, later⟩ := replace different
    have ack : submit (fun _ => true) directory
        ⟨id, role, initial.revision role, .register worker entry.route⟩ s = .ok true t := applied
    simpa only [revision, ite_eq_right different, Change.next, Option.some.injEq, eq_comm] using
      (readback_iff seen ack atomic).mp later

/-- Exactly the observations that every route policy treats as this
active entry. A single policy may fail to distinguish replacements. -/
public theorem routes_active_iff {call : Call UInt64 UInt64 String}
    (resolved : Role.ofCall call = some role) (route : Route) (worker : WorkerInstance)
    (seen : Snapshot Route) (id : Identity) :
    (∀ approve, seen.routes id approve call = approve role ⟨worker, route, false⟩) ↔
      seen.identity = id ∧ seen.lookup role = some ⟨worker, route, false⟩ := by
  constructor
  · classical
    intro policies
    have test := policies (fun _ e => decide (e = ⟨worker, route, false⟩))
    simp only [decide_true, decide_eq_true_eq, Snapshot.routes_iff, resolved,
      Option.some.injEq] at test
    obtain ⟨scope, _, _, rfl, found, _, rfl⟩ := test
    exact ⟨scope, found⟩
  · rintro ⟨scope, visible⟩ approve
    exact Bool.eq_iff_iff.mpr (by simp [Snapshot.routes_iff, scope, resolved, visible])

end Admission

end Kubernetes

section Drain

variable {Route : Type} {role : Role} {worker : WorkerInstance} {route : Route}
  {initial seen : Snapshot Route} {id : Identity} {s t : World}

/-- An advertised, non-draining entry, before caller policy checks. -/
public def Snapshot.Enabled (snapshot : Snapshot Route) (role : Role) : Prop :=
  ∃ w addr, snapshot.lookup role = some ⟨w, addr, false⟩

/-- Either operator action withholds admission, even if the old address remains visible. -/
public theorem Snapshot.disabled {change : Change Route} {revision : Nat}
    (applied : initial.apply role revision change = some seen)
    (stop : change = .drain ∨ change = .withdraw) : ¬ seen.Enabled role := by
  rintro ⟨w, addr, present⟩
  have row := (lookup_apply applied).2.1
  rcases stop with rfl | rfl <;> cases h : initial.lookup role <;>
    simp [Change.next, present, h] at row

variable {step : Snapshot Route → Snapshot Route → Prop}

/-- The exact comparison belongs to a possible serialization of the
interval. The step relation may restrict which changes occurred. -/
public def Snapshot.Registered (step : Snapshot Route → Snapshot Route → Prop)
    (initial seen : Snapshot Route) (role : Role) (before : Snapshot Route)
    (worker : WorkerInstance) (route : Route) : Prop :=
  ∃ after, ReflTransGen step initial before ∧ step before after ∧ ReflTransGen step after seen ∧
    before.apply role (before.revision role) (.register worker route) = some after

/-- In a serialized interval starting with a disabled role, seeing a
live entry requires two witnesses. Some registration enabled the role
from absence or drain. A registration installed the observed UID and
address at this role's last revision. They may be different changes. -/
private theorem Snapshot.enabled_origin
    (changes : ∀ {a b}, step a b → ∃ r n c, a.apply r n c = some b)
    (history : ReflTransGen step initial seen) (off : ¬ initial.Enabled role)
    (active : seen.lookup role = some ⟨worker, route, false⟩) :
    (∃ a w addr, Registered step initial seen role a w addr ∧ ¬ a.Enabled role) ∧
    (∃ a, Registered step initial seen role a worker route ∧ seen.revision role = a.revision role + 1) := by
  induction history generalizing worker route with
  | refl => exact (off ⟨_, _, active⟩).elim
  | @tail a b prior next ih =>
    have extend {x w addr} (h : Registered step initial a role x w addr) :
        Registered step initial b role x w addr := by
      obtain ⟨y, fromStart, changed, rest, applied⟩ := h
      exact ⟨y, fromStart, changed, rest.tail next, applied⟩
    obtain ⟨r, n, change, accepted⟩ := changes next
    obtain ⟨_, row, other⟩ := lookup_apply accepted
    by_cases same : r = role
    · subst r
      cases change with
      | drain | withdraw => exact (disabled accepted (by simp) ⟨_, _, active⟩).elim
      | register w addr =>
        obtain ⟨_, new⟩ := revision_apply accepted; subst n
        simp only [Change.next, active, Option.some.injEq, Entry.mk.injEq] at row
        obtain ⟨rfl, rfl, _⟩ := row
        refine ⟨?_, a, ⟨b, prior, next, .refl, accepted⟩, new⟩
        by_cases enabled : a.Enabled role
        · obtain ⟨_, _, live⟩ := enabled
          obtain ⟨x, _, _, h, inactive⟩ := (ih live).1
          exact ⟨x, _, _, extend h, inactive⟩
        · exact ⟨a, _, _, ⟨b, prior, next, .refl, accepted⟩, enabled⟩
    · obtain ⟨lookup, rev⟩ := other role same
      rw [rev]
      obtain ⟨⟨x, _, _, first, inactive⟩, ⟨y, last, eq⟩⟩ := ih (lookup.symm.trans active)
      exact ⟨⟨x, _, _, extend first, inactive⟩, y, extend last, eq⟩

/-- If registrations during this interval only replace enabled entries,
other changes cannot enable a role either. -/
public theorem Snapshot.stays_disabled
    (changes : ∀ {a b}, step a b → ∃ r n c, a.apply r n c = some b)
    (history : ReflTransGen step initial seen) (off : ¬ initial.Enabled role)
    (replace : ∀ {a w addr}, Registered step initial seen role a w addr → a.Enabled role) :
    ¬ seen.Enabled role := by
  rintro ⟨_, _, live⟩
  obtain ⟨_, _, _, registered, disabled⟩ := (enabled_origin changes history off live).1
  exact disabled (replace registered)

end Drain

end Hydra.Controller.ExecutorDirectory
