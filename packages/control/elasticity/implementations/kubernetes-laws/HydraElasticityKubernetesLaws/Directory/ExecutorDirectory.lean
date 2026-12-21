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

/-- Each returned candidate combines a prior enabled route, two
Kubernetes reads identifying a running ready Pod, and a directory
confirmation at the original role revision. -/
public theorem refresh_ready {config : Config} {id : Identity} {target : Target}
    {directory : Provider Route} {worker : WorkerInstance} {route : Route} {s t : World}
    (ok : refresh config id target directory s = .ok (.ready worker route) t) :
    let role := Role.realization target.claimant
    ∃ initial entry p view x y z deployment revision list,
      directory.read s = .ok initial x ∧ initial.identity = id ∧
      initial.lookup role = some entry ∧ entry.draining = false ∧ entry.route = route ∧
      provider config id.history id.scope target x = .ok p y ∧
      Reads config target deployment list revision y z ∧
      decode config id.history id.scope target deployment revision (some list) = .ok view ∧
      view.serving = some worker ∧ Eligible config target list worker ∧
      Confirmed directory id role (initial.revision role) entry worker z t := by
  unfold refresh at ok
  dsimp only at ok ⊢
  obtain ⟨initial, x, read, ok⟩ := EIO.bind_ok ok
  split at ok
  · rename_i same
    cases lookup : initial.lookup (.realization target.claimant) with
    | none => rw [lookup] at ok; cases (EIO.pure_ok ok).1
    | some entry =>
      rw [lookup] at ok; simp only at ok
      split at ok
      · cases (EIO.pure_ok ok).1
      · rename_i enabled
        obtain ⟨p, y, created, ok⟩ := EIO.bind_ok ok
        obtain ⟨view, z, seen, ok⟩ := EIO.bind_ok ok
        cases serving : view.serving with
        | none => rw [serving] at ok; cases (EIO.pure_ok ok).1
        | some i =>
          rw [serving] at ok; simp only at ok
          obtain ⟨_ | _, _, result, ok⟩ := EIO.bind_ok ok
          · cases (EIO.pure_ok ok).1
          · obtain ⟨eqRes, rfl⟩ := EIO.pure_ok ok; cases eqRes
            obtain ⟨_, deployment, revision, list, reads, decoded, eligible⟩ := observed created seen serving
            exact ⟨_, _, _, _, _, _, _, _, _, _, read, same.1, lookup, Bool.eq_false_iff.mpr enabled,
              rfl, created, reads, decoded, serving, eligible, confirmed result⟩
  · apply Triple.of_ok ok; vcgen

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

private theorem observe_ok {read : IO (Snapshot Route)} (observed : read s = .ok seen t)
    (id : Identity) (approve : Role → Entry Route → Bool) :
    observe read id approve s = .ok (seen.routes id approve) t := by
  unfold observe; erw [EIO.bind_of_ok _ observed]; apply Triple.ok_of; vcgen

/-- A successful directory read for this exact call passes control to
the original authorization precisely when local policy accepts the
advertised instance and route. Refusal defers at the read's final state. -/
public theorem guard_active {read : IO (Snapshot Route)} {route : Route}
    {call : Call UInt64 UInt64 String} (resolved : Role.ofCall call = some role)
    (observed : read s = .ok seen t)
    (scope : seen.identity = id) (visible : seen.lookup role = some ⟨worker, route, false⟩)
    (approve : Role → Entry Route → Bool)
    (authorize : AdmissionLoop.Authorize UInt64 UInt64 String)
    (submit : BaseIO (PreparedGrant.Result call)) :
    LiveAdmission.Routes.guard (observe read id approve) authorize call submit s =
      if approve role ⟨worker, route, false⟩ then authorize call submit t else .ok none t := by
  rw [LiveAdmission.Routes.guard_run, observe_ok observed]
  simp only [(routes_active_iff resolved route worker seen id).mpr ⟨scope, visible⟩ approve]

/-- The named roster checks the address. After any affirmative check,
a registration at the next revision can advertise an arbitrary worker
at the same address and still pass for the exact same call. -/
public theorem replacement_approved {snapshot : Snapshot Address}
    {fixed : Std.HashMap Role Address} {call : Call UInt64 UInt64 String}
    (approved : snapshot.routes id (Admission.approves fixed) call = true)
    (replacement : WorkerInstance) :
    ∃ role entry next, Role.ofCall call = some role ∧ snapshot.lookup role = some entry ∧
      snapshot.apply role (snapshot.revision role) (.register replacement entry.route) = some next ∧
      next.revision role = snapshot.revision role + 1 ∧
      next.lookup role = some ⟨replacement, entry.route, false⟩ ∧
      next.routes id (Admission.approves fixed) call = true := by
  obtain ⟨scope, r, e, resolved, found, _, approvedRoute⟩ := (Admission.approved_iff ..).mp approved
  obtain ⟨next, step⟩ := (snapshot.apply_some_iff r (snapshot.revision r)
    (.register replacement e.route)).mpr ⟨rfl, trivial⟩
  obtain ⟨same, row, _⟩ := Snapshot.lookup_apply step
  have installed : next.lookup r = some ⟨replacement, e.route, false⟩ := (Option.some.inj row).symm
  exact ⟨r, e, next, resolved, found, step, (Snapshot.revision_apply step).2, installed,
    (Admission.approved_iff ..).mpr ⟨same.trans scope, r, _, resolved, installed, rfl, approvedRoute⟩⟩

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
public theorem Snapshot.enabled_origin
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

/-- A successful refresh replacement cannot be the registration that
reopens a drained role. Compare the refresh's original read with the
immediate pre-state of this particular atomic update. -/
public theorem Kubernetes.Confirmed.enabled_before {directory : Provider Route}
    {entry : Entry Route} {before after : Snapshot Route}
    (confirmed : Kubernetes.Confirmed directory id role (initial.revision role) entry worker s t)
    (present : initial.lookup role = some entry) (active : entry.draining = false)
    (replacement : entry.worker ≠ worker)
    (atomic : AtomicAt directory ⟨id, role, initial.revision role, .register worker entry.route⟩
      s t before after)
    (continuous : (initial.observation role).Advances (before.observation role)) :
    before.Enabled role := by
  have ack : Hydra.Protocol.ExecutorRegistration.submit (fun _ => true) directory
      ⟨id, role, initial.revision role, .register worker entry.route⟩ s = .ok true t :=
    (confirmed.resolve_left (fun h => replacement h.1)).2
  obtain ⟨_, _, _, rev, _⟩ := submit_effect ack atomic
  have eq := (continuous.2.resolve_right (Nat.not_lt_of_ge (Nat.le_of_eq rev))).2
  have same : entry = ⟨entry.worker, entry.route, false⟩ := by rw [← active]
  exact ⟨_, _, (eq.trans present).trans (congrArg some same)⟩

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

/-- An actual guard read of a disabled role rejects the route and
defers at the read's final state, whatever the authorization callback.
A read predating the drain need not observe this state. -/
public theorem guard_disabled
    {read : IO (Snapshot Route)} {call : Call UInt64 UInt64 String}
    (resolved : Role.ofCall call = some role) (observed : read s = .ok seen t)
    (off : ¬ seen.Enabled role) (id : Identity) (approve : Role → Entry Route → Bool)
    (authorize : AdmissionLoop.Authorize UInt64 UInt64 String)
    (submit : BaseIO (PreparedGrant.Result call)) :
    seen.routes id approve call = false ∧
    LiveAdmission.Routes.guard (observe read id approve) authorize call submit s = .ok none t := by
  have withheld : seen.routes id approve call = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_, r, ⟨_, _, drain⟩, key, lookup, active, _⟩ := (Snapshot.routes_iff ..).mp yes
    cases Option.some.inj (key.symm.trans resolved)
    change drain = false at active; subst drain
    exact off ⟨_, _, lookup⟩
  refine ⟨withheld, ?_⟩
  rw [LiveAdmission.Routes.guard_run, Kubernetes.observe_ok observed]
  simp only [withheld, Bool.false_eq_true, ↓reduceIte]

/-- For a valid directory identity, refresh on a disabled realization
role finishes at the initial read. No Kubernetes reply is needed. -/
public theorem Kubernetes.refresh_disabled {directory : Provider Route}
    {target : WarmPool.Kubernetes.Target} (config : WarmPool.Kubernetes.Config)
    (read : directory.read s = .ok seen t)
    (scope : seen.identity = id ∧ Hydra.Agent.ReservationScope.valid id.history ∧
      Hydra.Agent.ReservationScope.valid id.scope)
    (off : ¬ seen.Enabled (.realization target.claimant)) :
    Kubernetes.refresh config id target directory s = .ok .disabled t := by
  unfold Kubernetes.refresh; dsimp only
  erw [EIO.bind_of_ok _ read]; simp only [scope]
  cases entry : seen.lookup (.realization target.claimant) with
  | none => apply Triple.ok_of; vcgen
  | some e =>
    rcases e with ⟨w, addr, _ | _⟩
    · exact (off ⟨w, addr, entry⟩).elim
    · apply Triple.ok_of; vcgen

end Drain

end Hydra.Controller.ExecutorDirectory
