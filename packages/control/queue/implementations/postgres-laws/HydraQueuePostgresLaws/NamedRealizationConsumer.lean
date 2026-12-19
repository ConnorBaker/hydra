module

public import HydraQueuePostgres.NamedRealizationConsumer
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraCompletionPostgres.Evidence.Activation
public import HydraQueue.NamedRealizationConsumer
import all HydraCompletionPostgres.Evidence.Activation
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedRealizationConsumer
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.Identity
public import HydraCompletionPostgresLaws.ResourceReserved.Decision
public import HydraWorkerLaws.WorkerDispatch.Grant

namespace Hydra.Controller.NamedRealizationConsumer.Postgres

open Hydra.Completion Hydra.Agent DurableQueue ResourceReservedPostgres Hydra.WP Std.WP

open Hydra.Completion.Postgres.Evidence (Activation ManagedPool)

local notation "Config" => PostgresAdmission.Identity.Config

local notation "Scope" => PostgresRegistration.Cursor.Scope

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

variable {source writer : Tx} {c : Config} {t : Target} {pool : ManagedPool}
  {call dst : Call} {item : PostgresAdmission.Expected}
  {a b : ST.Internal.Void IO.RealWorld}

/-- Translation changes the claimant and removes the charge wrapper.
It preserves the complete inner launch, key and comparison operation. -/
public theorem projected (ok : project t call = .ok dst) :
    firstRealization ≤ call.key.request ∧ call.key.generation = 0 ∧
    call.request.expected = none ∧ call.request.claimant = t.claimant ∧
    ∃ inner work, LaunchDescriptor.NamedCapacity.interpret call.request.descriptor = .ok (inner, work) ∧
      dst = ⟨call.key, call.operation, ⟨0, none, inner⟩⟩ ∧ work.storeDir = some "/nix/store" ∧
      work.originStore = some "local" ∧ work.targetStore = some "local" := by
  unfold project at ok
  split at ok
  case isFalse => contradiction
  rename_i h
  cases parsed : LaunchDescriptor.NamedCapacity.interpret call.request.descriptor with
  | error _ => rw [parsed] at ok; contradiction
  | ok pair =>
    obtain ⟨inner, work⟩ := pair
    rw [parsed] at ok
    simp only [bind, Except.bind] at ok
    split at ok
    · cases ok
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, inner, work, rfl, rfl, by assumption⟩
    · contradiction

section
set_option experimental.vcgen true

/-- The pending original comparison owns the charge at the guarded
read. Registration agreement is checked separately before this cut. -/
public theorem checked (ok : check source writer c t call item a = .ok () b) :
    let s := PostgresAdmission.Identity.scope source writer c
    ∃ intent u v view, item.entry = .realization intent ∧ item.worker = t.worker ∧
      PostgresAdmission.Identity.recover source writer c call a = .ok (some item) u ∧
      PostgresEnrollment.check (PostgresAdmission.atKey (PostgresAdmission.Identity.read source c) call)
        s.binding c.limits item.entry item.id t.worker call none u = .ok true v ∧
      decision source writer c t call v = .ok view b ∧
      view.entry = .pending (some 0) ∧ view.receipt = some (.recorded (.granted 0)) ∧
      view.charged = some true := by
  apply Triple.of_ok ok
  unfold check enrollment
  vcgen
  · cases h : item.entry <;> grind

/-- The returned worker handle comes from an exact first-slot receipt,
after retention and two successful checks on the named authority. -/
public theorem reserved {grant}
    (ok : reserve source writer c t pool call item a = .ok grant b) :
    let s := PostgresAdmission.Identity.scope source writer c
    ∃ dst u bound v w x answer y z,
      project t call = .ok dst ∧ check source writer c t call item a = .ok () u ∧
      (t.activation s).retain pool dst (input s call item) u = .ok bound v ∧
      bound.reserve v = .ok () w ∧ check source writer c t call item w = .ok () x ∧
      bound.grant x = .ok answer y ∧
      bound.receipt y =
        .ok (some (.recorded (.granted 0))) z ∧
      grant.handle = ⟨dst.key, ⟨dst.operation, dst.request.claimant, 0, dst.request.descriptor⟩⟩ ∧
      bound.dispatch z = .ok (some grant.handle.dispatch) b := by
  apply Triple.of_ok ok
  unfold reserve
  vcgen
  subst_vars
  obtain ⟨assignment, receipt, handle⟩ :=
    (WorkerDispatch.recover_iff _ _ _).mp (by assumption)
  have h0 : assignment = 0 := by grind
  subst h0
  exact ⟨_, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, receipt, handle, by grind⟩

/-- A successful observation is paired with this exact Bind and Observe,
followed by another check of the two authorities. -/
public theorem bound {transport : WorkerDispatch.ScopedTransport} {snapshot}
    (ok : bindWorker source writer c t pool transport call item a = .ok snapshot b) :
    ∃ grant u v w x, reserve source writer c t pool call item a = .ok grant u ∧
      check source writer c t call item u = .ok () v ∧
      (transport.send t.token grant.handle .bind).toIO v = .ok (.ok (.binding .bound)) w ∧
      (transport.send t.token grant.handle .observe).toIO w =
        .ok (.ok (.observation (some snapshot))) x ∧ snapshot.replyFitsPhase ∧
      recheck source writer c t pool call item grant x = .ok () b := by
  apply Triple.of_ok ok
  unfold bindWorker
  vcgen
  subst_vars
  exact ⟨_, _, _, _, _, by assumption, by assumption,
    BaseIO.toIO_eq_ok.mpr (by assumption), BaseIO.toIO_eq_ok.mpr (by assumption),
    by assumption, by assumption⟩

/-- The final slot observation reuses the exact input without creating
another reservation or advancing the worker. -/
public theorem rechecked {grant}
    (ok : recheck source writer c t pool call item grant a = .ok () b) :
    let s := PostgresAdmission.Identity.scope source writer c
    ∃ dst u bound v, project t call = .ok dst ∧
      check source writer c t call item a = .ok () u ∧
      (t.activation s).reopen pool dst (input s call item) u = .ok bound v ∧
      grant.handle.key = dst.key ∧ bound.dispatch v = .ok (some grant.handle.dispatch) b := by
  apply Triple.of_ok ok
  unfold recheck
  vcgen
  exact ⟨_, _, _, _, by assumption, by assumption, by assumption, by grind, by grind⟩

end

end Hydra.Controller.NamedRealizationConsumer.Postgres
