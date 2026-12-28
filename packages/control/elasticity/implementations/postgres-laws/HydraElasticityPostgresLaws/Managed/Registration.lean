module

public import HydraElasticityPostgres.Managed
public import HydraElasticityPostgres.Managed.Intake
public import HydraDirectoryPostgres.ExecutorDirectory.Refresh
public import HydraElasticityPostgres.WarmPool
public import HydraCompletionApi.Reserved
public import HydraCompletionApi.ResourceReservation
public import HydraElasticity.WarmPool.Host
public import HydraElasticityLaws.WarmPool.Host
public import HydraWorkerRecovery.WorkerInstance
public import HydraWorker.ReservationScope.Core
public import HydraSqlPostgres.Transaction
public import HydraSqlApi.Batch
public import HydraFoundationProof.WP
public import Lean.Data.Json
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool
import all HydraElasticityPostgres.Managed.Intake
import all HydraDirectoryPostgres.ExecutorDirectory.Refresh

/-! Registration, intake attachment, and lease-handoff laws for Postgres-backed
managed warm pools. -/

namespace Hydra.Controller.WarmPool.Postgres.Managed

open Hydra.Sql.Postgres (Transaction)
open Hydra.Agent (WorkerInstance)
open Hydra.WP Std.WP

set_option experimental.vcgen true

section Registration

private theorem refreshedWith {mode tx c claimant expected worker address authorize s t}
    (ok : refreshWith mode tx c claimant expected worker address authorize s = .ok true t) :
    ∃ guard sql u v,
      authorize s = .ok guard u ∧
      ExecutorDirectory.Postgres.refreshStatement ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        claimant expected worker address u = .ok sql v ∧
      tx (guard ++ mode ++ sql) false v = .ok "t" t := by
  unfold refreshWith at ok
  obtain ⟨guard, u, guarded, ok⟩ := EIO.bind_ok ok
  refine ⟨guard, ?_⟩
  apply Triple.of_ok ok; unfold ExecutorDirectory.Postgres.refresh; vcgen
  unfold Hydra.Sql.parseBoolIO Hydra.Sql.parseBool at *; simp_all; grind

/-- Success uses one writer invocation with the fleet and actor guard before
the directory comparison for the same claimant and instance. The writer
provides transaction isolation and faithful SQL execution. -/
public theorem refreshed {tx c claimant expected worker address s t}
    (ok : refresh tx c claimant expected worker address s = .ok true t) :
    ∃ guard sql u v,
      registrationGuard c claimant worker s = .ok guard u ∧
      ExecutorDirectory.Postgres.refreshStatement ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        claimant expected worker address u = .ok sql v ∧
      tx (guard ++ sql) false v = .ok "t" t := by
  simpa using refreshedWith ok

end Registration

section Start

open Hydra.Agent.Recovery
open Hydra.Agent.Control (DispatchHandle)

private theorem decode_receipt {uid actor s t} (ok : decodeInstance uid s = .ok (some actor) t) :
    s = t ∧ Hydra.Hex.decodeUtf8 uid = some actor.text := by
  apply Triple.of_ok ok; unfold decodeInstance Hydra.Sql.decodeTextBlobIO; vcgen
  all_goals grind [Hydra.Sql.decodeHexUtf8, WorkerInstance.parse]

private theorem acquired_receipt {tx : Transaction} {actor : WorkerInstance} {handle : DispatchHandle}
    {id : ExecutionIdentity} {s t : World} (ok : acquire tx actor handle id s = .ok .acquired t) :
    ∃ sql uid a, tx sql false a = .ok uid t ∧ uid ≠ "claimed" ∧ Hydra.Hex.decodeUtf8 uid = some actor.text := by
  apply Triple.of_ok ok; unfold acquire; vcgen
  all_goals simp only [Admission.acquired_iff, reduceCtorEq, Admission.inserted.injEq] at *
  subst_vars
  obtain ⟨found, u, read, next⟩ := EIO.bind_ok ‹EST.bind (decodeInstance _) _ _ = _›
  cases found with
  | none => exact (EIO.throw_ok_absurd next).elim
  | some a =>
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok next
    obtain ⟨rfl, decoded⟩ := decode_receipt read
    exact ⟨_, _, _, ‹tx _ _ _ = _›, ‹_›, decoded⟩

private theorem open_claim {i : Installation} {tx limits guardRead who pools s u route actor d id a b}
    (opened : i.openPools tx limits guardRead who s = .ok pools u)
    (ok : (pools none).claimAt route actor d id a = .ok .acquired b) :
    ∃ sql uid m, route = i.config.route who ∧ d.claimant = who ∧
      tx (i.guard ++ sql) false m = .ok uid b ∧ uid ≠ "claimed" ∧ Hydra.Hex.decodeUtf8 uid = some actor.text := by
  apply Triple.of_ok opened; unfold Installation.openPools; vcgen
  subst pools
  dsimp only at ok
  obtain ⟨_, _, guard, done⟩ := EIO.bind_ok ok
  dsimp only [checkRoute] at guard
  split at guard
  · rename_i h
    obtain ⟨r, h⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using h
    obtain ⟨sql, uid, m, raw, decoded⟩ := acquired_receipt done
    exact ⟨_, _, _, r, h, raw, decoded⟩
  · exact (EIO.throw_ok_absurd guard).elim

/-- A fresh Start permission on a reopened port identifies the exact listener and
claimant. The writer returned this caller's encoded instance under the bound
fleet guard. Interpreting those bytes as a fresh insertion still requires
faithful execution and a committed transaction, not merely a query result. -/
public theorem claimAt_receipt {tx c who pool s t route actor d id a b}
    (opened : reopen tx c who s = .ok pool t)
    (ok : pool.claimAt route actor d id a = .ok .acquired b) :
    ∃ binding m n sql uid v, route = c.route who ∧ d.claimant = who ∧
      bind c .managedWarm m = .ok binding n ∧
      tx (guardFleet binding none ++ sql) false v = .ok uid b ∧
      uid ≠ "claimed" ∧ Hydra.Hex.decodeUtf8 uid = some actor.text := by
  apply Triple.of_ok opened; unfold reopen listeners Listeners.reopen; vcgen
  subst pool
  obtain ⟨sql, uid, v, r, h, raw, decoded⟩ := open_claim ‹Installation.openPools _ _ _ _ _ _ = _› ok
  have inst := ‹installation c _ = _›
  unfold installation at inst
  obtain ⟨binding, n, pinned, made⟩ := EIO.bind_ok inst
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok made
  simp only [Installation.config, Installation.guard, Equiv.symm_apply_apply] at r raw
  exact ⟨_, _, _, _, _, _, r, h, pinned, raw, decoded⟩

open Hydra.Agent.ExecutionAuthority (ManagedExecution openManagedWorkerAt)

/-- The opened supervisor installs the exact boundary and worker-side claim
capability used under `withLaunchCheck`. The launch laws can therefore use
this journal without exporting private worker or pool fields. -/
public theorem opened_managed_claim {route : Hydra.Agent.NamedAuthority.Route} {Output : Type}
    {pool : ScopedPool route} {actor : WorkerInstance} {boundary : ManagedExecution UInt64 UInt64 String Output}
    {s supervisor t} (opened : pool.openWorker actor boundary s = .ok supervisor t) :
    ∃ lineage execution release journal claims u,
      openManagedWorkerAt lineage execution release journal boundary u = .ok supervisor.worker t ∧
      journal.managed = some claims ∧
      ∀ (d : DispatchHandle) id, claims.claim d id =
        if h : d.claimant = route.claimant then pool.admission.claim actor ⟨d, h⟩ id else pure .refused := by
  apply Triple.of_ok opened; unfold ScopedPool.openWorker; vcgen
  subst_vars
  exact ⟨_, _, _, _, _, _, ‹openManagedWorkerAt _ _ _ _ _ _ = _›, rfl, fun _ _ => rfl⟩

end Start

namespace Intake

open Hydra.Completion

namespace Lease

variable {tx : Transaction} {c : Config} {t : Term} {holder : String} {s u : World}

/-- Authorization for the exact original term at the input state. -/
public def Authorized (tx : Transaction) (c : Config) (t : Term) (s u : World) : Prop :=
  ∃ a b v, validate c t s = .ok () a ∧ bind c .managedWarm a = .ok b v ∧
    tx (authorizationSQL b t) false v = .ok "authorized" u

private theorem originalTerm {writer} (ok : authorized tx c t s = .ok writer u) :
    Authorized tx c t s u ∧ writer = stamped tx t := by
  apply Triple.of_ok ok; unfold authorized; vcgen
  all_goals simp only [beq_iff_eq] at *; subst_vars
  · exact ⟨_, _, _, ‹_›, ‹_›, ‹_›⟩
  · rfl

/-- Acquisition passes the independently supplied term to the epoch writer. -/
public def Enrollment (tx : Transaction) (c : Config) (t : Term)
    (owner : Owner) (s u : World) : Prop :=
  ∃ a, Authorized tx c t s a ∧ Intake.acquire (stamped tx t) c a = .ok owner u

/-- A scaler cannot switch the term between checking and enrolling. -/
public theorem acquired {owner} (ok : acquire tx c t s = .ok owner u) :
    Enrollment tx c t owner s u := by
  unfold acquire at ok
  obtain ⟨_, a, auth, enrolled⟩ := EIO.bind_ok ok
  obtain ⟨issued, rfl⟩ := originalTerm auth
  exact ⟨a, issued, enrolled⟩

end Lease

end Intake

end Hydra.Controller.WarmPool.Postgres.Managed
