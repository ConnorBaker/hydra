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
  obtain ⟨rfl, decoded⟩ := decode_receipt ‹decodeInstance _ _ = .ok (some _) _›
  exact ⟨_, _, _, ‹tx _ _ _ = _›, ‹_›, decoded⟩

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
  apply Triple.of_ok opened; unfold reopen listeners Listeners.reopen Installation.openPools; vcgen
  subst pool
  have inst := ‹installation c _ = _›
  unfold installation at inst
  obtain ⟨binding, n, pinned, made⟩ := EIO.bind_ok inst
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok made
  apply Triple.of_ok ok; dsimp only [checkRoute]; vcgen
  subst_vars
  have h := ‹(route == _ && d.claimant == who) = true›
  obtain ⟨r, same⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq, Installation.config, Equiv.symm_apply_apply] using h
  obtain ⟨sql, uid, v, raw, decoded⟩ := acquired_receipt ‹acquire _ _ _ _ _ = .ok .acquired _›
  simp only [execute, lockedExecute, Bool.false_eq_true, ↓reduceIte, Installation.guard, Equiv.symm_apply_apply] at raw
  exact ⟨_, _, _, _, _, _, r, same, pinned, raw, decoded⟩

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

/-- The actor-guarded projection, not the general maintenance port of a
possibly different controller or pool. -/
public def ScopedPool.Supervises {route} (opened : ScopedPool route) (actor : WorkerInstance) (pool : Pool) : Prop :=
  pool = opened.supervisorPool actor

private theorem checked_original {pool log actor h decision p view s t}
    (ok : checkOriginal pool log actor h decision s = .ok (p, view) t) :
    ∃ u v, log.read h s = .ok (some p) u ∧ pool.readInstance h p.identity u = .ok (some actor) v ∧
      decision v = .ok view t ∧ view.receipt = some (.recorded (.granted h.assignment)) := by
  apply Triple.of_ok ok; unfold checkOriginal; vcgen
  grind

/-- A successful abandonment or its replay goes through the exact prevention
port on this claim. Its final read confirms the actor, original comparison,
retained closure and absent charge. Not an assertion that this caller paid
the debit, that the generation completed, or that the provider is faithful. -/
public theorem unentered_confirmed {tx c actor h prevent journal s t}
    (ok : retireUnentered tx c actor h prevent s = .ok journal t) :
    ∃ (opened : ScopedPool (c.route h.claimant)) (pool : Pool) (log : ManagedJournal UInt64 UInt64 String)
      (claim : ManagedPermission) (first observed start u a b : World) (receipt : Hydra.Agent.ExecutionAuthority.BoundQuiet h claim.identity)
      (z : World) (confirmed : ManagedPermission) (v w : World) (ledger : Hydra.Completion.LedgerLineage),
    ∃ before after,
      reopenScoped tx c h.claimant s = .ok opened first ∧ opened.Supervises actor pool ∧
      journal = pool.journal ∧ journal.managed = some log ∧ pool.store.lineage = some ledger ∧
      log.read h first = .ok (some claim) observed ∧
      pool.readInstance h claim.identity observed = .ok (some actor) start ∧
      Hydra.Completion.ResourceReservedPostgres.Decision.read tx ledger c.pool c.limits
        ⟨h.key, h.operation, h.claimant, (match h.assignment with | 0 => none | n + 1 => some n), h.descriptor⟩
        .managedWarm start = .ok before u ∧
      before.receipt = some (.recorded (.granted h.assignment)) ∧
      (claim.quiescence.isSome || (before.charged == some true && before.entry == .pending (some h.assignment))) ∧
      admitted tx c h.claimant u = .ok (some actor) a ∧ prevent h claim a = .ok receipt b ∧
      receipt.val.2.evidence = "prevented-before-launch" ∧
      log.read h z = .ok (some confirmed) v ∧ confirmed.identity = claim.identity ∧
      pool.readInstance h confirmed.identity v = .ok (some actor) w ∧
      confirmed.quiescence = some receipt.val.2.evidence ∧
      Hydra.Completion.ResourceReservedPostgres.Decision.read tx ledger c.pool c.limits
        ⟨h.key, h.operation, h.claimant, (match h.assignment with | 0 => none | n + 1 => some n), h.descriptor⟩
        .managedWarm w = .ok after t ∧
      after.receipt = some (.recorded (.granted h.assignment)) ∧ after.charged = some false := by
  apply Triple.of_ok ok; unfold retireUnentered; vcgen
  all_goals
    subst_vars
    obtain ⟨observed, start, prior, original, inquiry, answer⟩ := checked_original
      ‹checkOriginal pool _ actor h _ _ = .ok (claim, view) _›
    obtain ⟨v, w, read, who, point, granted⟩ := checked_original
      ‹checkOriginal pool _ actor h _ _ = .ok (confirmed, after) _›
    obtain ⟨identity, evidence, charge⟩ := ‹confirmed.identity = claim.identity ∧ _›
    exact ⟨_, pool, _, claim, _, observed, start, _, _, _, receipt, _, confirmed, v, w, _, view, after,
      ‹_›, rfl, rfl, ‹_›, ‹_›, prior, original, inquiry, answer, ‹_›,
      ‹_›, ‹_›, ‹_›, read, identity, who, evidence, point, granted, charge⟩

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
