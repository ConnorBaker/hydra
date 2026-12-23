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

section Admission

variable {id : Identity} {role : Role} {worker : WorkerInstance}
  {initial seen : Snapshot Route} {directory : Provider Route} {entry : Entry Route}
  {s t : World}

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
private theorem Snapshot.disabled {change : Change Route} {revision : Nat}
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
