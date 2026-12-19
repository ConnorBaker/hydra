module

public import HydraQueue.Directory.ExecutorDirectory
public import HydraElasticityKubernetes.Directory.ExecutorDirectory
public import HydraElasticityKubernetesLaws.Directory.ExecutorDirectory
public import HydraDirectorySession.Protocol.ExecutorRegistration
import all HydraElasticityKubernetes.Directory.ExecutorDirectory
import all HydraQueue.Directory.ExecutorDirectory
import all HydraDirectorySession.Protocol.ExecutorRegistration
import HydraFoundationProof.WP
public import HydraDirectoryLaws.Protocol.ExecutorRegistration
public import HydraQueueLaws.Directory.ExecutorDirectory

/-! Admission after a readiness refresh. The provider must support role-local
read continuity and an atomic comparison on the branch that changes the UID. -/

namespace Hydra.Controller.ExecutorDirectory.Kubernetes

open Hydra.Agent (WorkerInstance)
open Hydra.Protocol.ExecutorRegistration (AtomicAt submit readback_iff)
open Hydra.GrantProposal (Call)
open Hydra.WP Std.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {Route : Type} {id : Identity} {role : Role} {worker : WorkerInstance}
  {initial seen : Snapshot Route} {directory : Provider Route} {entry : Entry Route}
  {s t : Token}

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
    refine ⟨scope'.symm.trans (first.1.trans scope), ?_⟩
    have value : entry = ⟨worker, entry.route, false⟩ := by rw [← same, ← active]
    simpa only [Snapshot.observation, revision, ite_eq_left same, present, ← value] using h
  · obtain ⟨before, after, atomic, later⟩ := replace different
    have ack : submit (fun _ => true) directory
        ⟨id, role, initial.revision role, .register worker entry.route⟩ s = .ok true t := applied
    have receipt := readback_iff seen ack atomic
    simpa only [revision, ite_eq_right different, Change.next, Option.some.injEq, eq_comm] using
      receipt.mp later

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
    apply Bool.eq_iff_iff.mpr
    simp [Snapshot.routes_iff, scope, resolved, visible]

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
  have routed := (routes_active_iff resolved route worker seen id).mpr ⟨scope, visible⟩ approve
  have ok : observe read id approve s = .ok (seen.routes id approve) t := by
    unfold observe
    erw [EIO.bind_of_ok _ observed]
    apply Triple.ok_of
    vcgen
  rw [LiveAdmission.Routes.guard_run, ok]
  simp only [routed]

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
  have installed : next.lookup r = some ⟨replacement, e.route, false⟩ :=
    (Option.some.inj row).symm
  refine ⟨r, e, next, resolved, found, step, (Snapshot.revision_apply step).2, installed, ?_⟩
  exact (Admission.approved_iff ..).mpr
    ⟨same.trans scope, r, _, resolved, installed, rfl, approvedRoute⟩

end Hydra.Controller.ExecutorDirectory.Kubernetes
