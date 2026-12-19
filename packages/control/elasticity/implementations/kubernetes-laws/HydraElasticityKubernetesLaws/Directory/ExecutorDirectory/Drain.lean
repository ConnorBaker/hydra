module

public import HydraElasticityKubernetesLaws.Directory.ExecutorDirectory.Kubernetes.Admission
public import HydraWorker.ReservationScope.Core
import all HydraElasticityKubernetes.Directory.ExecutorDirectory
import all HydraQueue.Directory.ExecutorDirectory
import all HydraDirectorySession.Protocol.ExecutorRegistration
import HydraFoundationProof.WP
public import HydraDirectoryLaws.Protocol.ExecutorRegistration
public import HydraQueueLaws.Directory.ExecutorDirectory

/-! A drain constrains later observations of the same role. It does
not revoke earlier observations, acquired reservations or launch rights. -/

namespace Hydra.Controller.ExecutorDirectory

open Hydra.Agent (WorkerInstance)
open Hydra.GrantProposal (Call)
open Hydra.Protocol.ExecutorRegistration (AtomicAt submit_effect)
open Relation (ReflTransGen)
open Hydra.WP Std.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Route : Type} {role : Role} {worker : WorkerInstance} {route : Route}
  {initial seen : Snapshot Route} {id : Identity} {s t : Token}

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
      | drain | withdraw =>
        exact (disabled accepted (by simp) ⟨_, _, active⟩).elim
      | register w addr =>
        obtain ⟨old, new⟩ := revision_apply accepted
        subst n
        simp only [Change.next, active, Option.some.injEq, Entry.mk.injEq] at row
        obtain ⟨rfl, rfl, _⟩ := row
        refine ⟨?_, a, ⟨b, prior, next, .refl, accepted⟩, new⟩
        by_cases enabled : a.Enabled role
        · obtain ⟨w', addr', live⟩ := enabled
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
  have update := (confirmed.resolve_left (fun h => replacement h.1)).2
  have ack : Hydra.Protocol.ExecutorRegistration.submit (fun _ => true) directory
      ⟨id, role, initial.revision role, .register worker entry.route⟩ s = .ok true t := update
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
  rintro ⟨w, addr, live⟩
  obtain ⟨a, _, _, registered, disabled⟩ := (enabled_origin changes history off live).1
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
    obtain ⟨_, r, ⟨w, addr, drain⟩, key, lookup, active, _⟩ := (Snapshot.routes_iff ..).mp yes
    cases Option.some.inj (key.symm.trans resolved)
    change drain = false at active
    subst drain
    exact off ⟨_, _, lookup⟩
  have ok : observe read id approve s = .ok (seen.routes id approve) t := by
    unfold observe
    erw [EIO.bind_of_ok _ observed]
    apply Triple.ok_of
    vcgen
  refine ⟨withheld, ?_⟩
  rw [LiveAdmission.Routes.guard_run, ok]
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
  unfold Kubernetes.refresh
  dsimp only
  erw [EIO.bind_of_ok _ read]
  simp only [scope]
  cases entry : seen.lookup (.realization target.claimant) with
  | none => apply Triple.ok_of; vcgen
  | some e =>
    rcases e with ⟨w, addr, drain⟩
    cases drain
    · exact (off ⟨w, addr, entry⟩).elim
    · apply Triple.ok_of; vcgen

end Hydra.Controller.ExecutorDirectory
