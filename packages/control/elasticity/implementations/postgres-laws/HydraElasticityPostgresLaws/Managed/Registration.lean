module

public import HydraElasticityPostgres.Managed
public import HydraElasticityPostgres.Managed.Intake
public import HydraDirectoryPostgres.ExecutorDirectory.Refresh
public import HydraElasticityPostgres.WarmPool
public import HydraCompletionApi.ReservedEvidence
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

private theorem refreshedWith {mode tx c claimant expected worker address s t}
    (ok : refreshWith mode tx c claimant expected worker address s = .ok true t) :
    ∃ guard sql u v,
      registrationGuard c claimant worker s = .ok guard u ∧
      ExecutorDirectory.Postgres.refreshStatement ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        claimant expected worker address u = .ok sql v ∧
      tx (guard ++ mode ++ sql) false v = .ok "t" t := by
  unfold refreshWith at ok
  obtain ⟨guard, u, guarded, ok⟩ := EIO.bind_ok ok
  have okDir : ∃ sql v,
      ExecutorDirectory.Postgres.refreshStatement ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        claimant expected worker address u = .ok sql v ∧
      tx (guard ++ mode ++ sql) false v = .ok "t" t := by
    apply Triple.of_ok ok; unfold ExecutorDirectory.Postgres.refresh; vcgen
    unfold Hydra.Sql.parseBoolIO Hydra.Sql.parseBool at *; simp_all; grind
  obtain ⟨sql, v, formed, sent⟩ := okDir
  exact ⟨guard, sql, u, v, guarded, formed, sent⟩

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
