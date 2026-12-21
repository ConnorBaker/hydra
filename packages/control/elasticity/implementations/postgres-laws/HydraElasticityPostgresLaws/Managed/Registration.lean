module

public import HydraElasticityPostgres.Managed.Registration
public import HydraElasticityPostgres.Managed.Intake
public import HydraElasticityPostgres.Managed.Intake.Lease
public import HydraDirectoryPostgres.ExecutorDirectory.Refresh
public import HydraElasticityPostgres.Managed
public import HydraElasticityPostgres.WarmPool
public import HydraCompletionApi.ReservedEvidence
public import HydraCompletionApi.ResourceReservation
public import HydraElasticity.WarmPool.Host
public import HydraElasticityLaws.WarmPool.Host
public import HydraWorkerRecovery.WorkerInstance
public import HydraWorker.ReservationScope.Core
public import HydraSqlPostgres.Transaction
public import HydraSqlApi.Batch
public import HydraDirectoryPostgresLaws.ExecutorDirectory.Registration
public import HydraFoundationProof.WP
public import Lean.Data.Json
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool
import all HydraElasticityPostgres.Managed.Registration
import all HydraElasticityPostgres.Managed.Intake
import all HydraElasticityPostgres.Managed.Intake.Lease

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
  obtain ⟨sql, v, formed, sent⟩ := ExecutorDirectory.Postgres.refreshed ok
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

/-- Plain observer success also submitted the installation check before
touching the directory, on the writer that locked the fleet and instance. -/
public theorem refreshedPlain {tx c claimant expected worker address s t}
    (ok : refreshPlain tx c claimant expected worker address s = .ok true t) :
    ∃ guard sql u v,
      registrationGuard c claimant worker s = .ok guard u ∧
      ExecutorDirectory.Postgres.refreshStatement ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        claimant expected worker address u = .ok sql v ∧
      tx (guard ++ plainGuard ++ sql) false v = .ok "t" t :=
  refreshedWith ok

/-- Every advertised actor came from the admission read, passed the
instance check and reached a confirmed locked comparison without changing
the observed revision argument. -/
public theorem advertised {tx c claimant address check actor s t}
    (ok : advertise tx c claimant address check s = .ok (some actor) t) :
    ∃ directory snapshot a b u v,
      ExecutorDirectory.Postgres.openWith tx ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        s = .ok directory a ∧
      directory.read a = .ok snapshot b ∧
      admitted tx c claimant b = .ok (some actor) u ∧
      check actor u = .ok true v ∧
      refreshPlain tx c claimant (snapshot.revision (.realization claimant)) actor address v = .ok true t := by
  unfold advertise at ok
  obtain ⟨directory, _, opened, ok⟩ := EIO.bind_ok ok
  obtain ⟨snapshot, _, observed, ok⟩ := EIO.bind_ok ok
  obtain ⟨_ | worker, _, gate, ok⟩ := EIO.bind_ok ok; · cases (EIO.pure_ok ok).1
  dsimp only at ok; split at ok; case isFalse => cases (EIO.pure_ok ok).1
  obtain ⟨_ | _, _, checked, ok⟩ := EIO.bind_ok ok; · apply Triple.of_ok ok; vcgen
  obtain ⟨_ | _, _, saved, ok⟩ := EIO.bind_ok ok; · apply Triple.of_ok ok; vcgen
  obtain ⟨eqActor, rfl⟩ := EIO.pure_ok ok; cases eqActor
  exact ⟨directory, snapshot, _, _, _, _, opened, observed, gate, checked, saved⟩

end Registration

namespace Intake

open Hydra.Completion

/-- Every successful scheduler attachment keeps the exact original receipt
reader, held inventory, settlement and capacity observation. Its grant is
from a second opening for the same configured fleet and claimant. -/
public theorem preserves {tx c who a b result}
    (ok : attach tx c who a = .ok result b) :
    ∃ original u stamped v bound,
      Managed.reopen tx c who a = .ok original u ∧
      Managed.reopen stamped c who v = .ok bound b ∧
      result.1 = {original.store with grant := bound.store.grant} ∧
      result.2 = original.capacity := by
  unfold attach at ok
  obtain ⟨original, u, first, rest⟩ := EIO.bind_ok ok
  obtain ⟨stamped, v, _, rest⟩ := EIO.bind_ok rest
  obtain ⟨bound, w, second, done⟩ := EIO.bind_ok rest
  obtain ⟨eqRes, rfl⟩ := EIO.pure_ok done; cases eqRes
  exact ⟨original, u, stamped, v, bound, first, second, rfl, rfl⟩

namespace Lease

/-- The checked predecessor and successor determine the exact transaction.
The confirmation branch is a guarded comparison of the last handoff. -/
public def Handoff (tx : Transaction) (c : Config) (t : Term) (holder : String)
    (confirmation : Bool) (s u : World) : Prop :=
  ∃ a d b v,
    validate c t s = .ok () a ∧ validate c (t.next holder) a = .ok () d ∧
    bind c .managedWarm d = .ok b v ∧
    if confirmation then tx (confirmationSQL b t holder) false v = .ok "t" u
    else stamped tx t (transferSQL b t holder) false v = .ok "transferred" u

variable {tx : Transaction} {c : Config} {t : Term} {holder : String} {s u : World}

/-- Success requires the exact issued transaction and reply. The returned
ordinal advances even if the holder did not change. -/
public theorem transferred {result} :
    transfer tx c t holder s = .ok result u ↔
      Handoff tx c t holder false s u ∧ result = t.next holder ∧ t.number < result.number := by
  constructor
  · intro ok; apply Triple.of_ok ok; unfold transfer; vcgen
    all_goals simp only [beq_iff_eq] at *; subst_vars
    · exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, by simp only [Bool.false_eq_true, ↓reduceIte]; exact ‹_›⟩
    · rfl
    · exact Nat.lt_succ_self _
  · rintro ⟨⟨a, d, b, v, first, second, bound, reply⟩, rfl, _⟩; unfold transfer
    rw [EIO.bind_of_ok _ first, EIO.bind_of_ok _ second, EIO.bind_of_ok _ bound,
      EIO.bind_of_ok _ reply]
    simp only [beq_self_eq_true, ↓reduceIte]; exact EIO.pure_eq _ _

/-- Only the positive comparison for this precise transfer counts. -/
public theorem positive :
    confirmed tx c t holder s = .ok true u ↔ Handoff tx c t holder true s u := by
  constructor
  · intro ok; apply Triple.of_ok ok; unfold confirmed; vcgen; subst_vars
    exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›⟩
  · rintro ⟨a, d, b, v, first, second, bound, reply⟩; unfold confirmed
    rw [EIO.bind_of_ok _ first, EIO.bind_of_ok _ second, EIO.bind_of_ok _ bound,
      EIO.bind_of_ok _ reply]
    exact EIO.pure_eq _ _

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

/-- Both comparisons travel on the same transaction. Capturing a newer
intake token cannot substitute the current holder for the supplied term. -/
public def Captured (tx : Transaction) (c : Config) (t : Term)
    (writer : Transaction) (s u : World) : Prop :=
  ∃ token : String, Intake.capture (stamped tx t) c t.claimant s = .ok writer u ∧
    ∀ sql ro, writer sql ro = stamped tx t (s!"SET LOCAL hydra.warm_intake = '{token}';" ++ sql) ro

private theorem captured {writer}
    (ok : Intake.capture (stamped tx t) c t.claimant s = .ok writer u) :
    Captured tx c t writer s u := by
  have proof := ok; apply Triple.of_ok proof; unfold Intake.capture; vcgen; subst_vars
  exact ⟨_, ok, fun _ _ => rfl⟩

/-- Open the original controller pool with only the supplied term. -/
public def Original (tx : Transaction) (c : Config) (t : Term)
    (pool : Managed.Pool) (s u : World) : Prop :=
  Managed.reopen (stamped tx t) c t.claimant s = .ok pool u

/-- The scheduler's grant comes from the doubly stamped opening. The
original term-stamped opening supplies all other fields and capacity. -/
public theorem attached {result} (ok : attach tx c t s = .ok result u) :
    ∃ a original b writer v bound,
      Authorized tx c t s a ∧
      Original tx c t original a b ∧
      Captured tx c t writer b v ∧
      Managed.reopen writer c t.claimant v = .ok bound u ∧
      result.1 = {original.store with grant := bound.store.grant} ∧ result.2 = original.capacity := by
  apply Triple.of_ok ok; unfold attach Intake.attach; vcgen; subst_vars
  obtain ⟨issued, rfl⟩ := originalTerm ‹authorized _ _ _ _ = _›
  exact ⟨_, _, _, _, _, _, issued, ‹_›, captured ‹_›, ‹_›, rfl, rfl⟩

end Lease

end Intake

end Hydra.Controller.WarmPool.Postgres.Managed
