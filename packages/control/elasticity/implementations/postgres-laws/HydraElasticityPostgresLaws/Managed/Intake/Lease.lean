module

public import HydraElasticityPostgres.Managed.Intake.Lease
public import Lean.Data.Json
public import HydraElasticityPostgres.Managed.Intake
import all HydraElasticityPostgres.Managed.Intake
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool
public import HydraWorker.ReservationScope.Core
public import HydraFoundationProof.WP
import all HydraElasticityPostgres.Managed.Intake.Lease
public import HydraElasticityPostgresLaws.Managed.Intake

namespace Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease

open Hydra.Sql.Postgres (Transaction)
open Hydra.WP Std.WP

set_option experimental.vcgen true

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
  case mpr =>
    rintro ⟨⟨a, d, b, v, first, second, bound, reply⟩, rfl, _⟩
    unfold transfer
    rw [EIO.bind_of_ok _ first, EIO.bind_of_ok _ second, EIO.bind_of_ok _ bound,
      EIO.bind_of_ok _ reply]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact EIO.pure_eq _ _
  intro ok
  apply Triple.of_ok ok
  unfold transfer
  vcgen
  all_goals simp only [beq_iff_eq] at *
  all_goals subst_vars
  · exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, by simp only [Bool.false_eq_true, ↓reduceIte]; exact ‹_›⟩
  · rfl
  · exact Nat.lt_succ_self _

/-- Only the positive comparison for this precise transfer counts. -/
public theorem positive :
    confirmed tx c t holder s = .ok true u ↔ Handoff tx c t holder true s u := by
  constructor
  case mpr =>
    rintro ⟨a, d, b, v, first, second, bound, reply⟩
    unfold confirmed
    rw [EIO.bind_of_ok _ first, EIO.bind_of_ok _ second, EIO.bind_of_ok _ bound,
      EIO.bind_of_ok _ reply]
    exact EIO.pure_eq _ _
  intro ok
  apply Triple.of_ok ok
  unfold confirmed
  vcgen
  subst_vars
  exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- Authorization for the exact original term at the input state. -/
public def Authorized (tx : Transaction) (c : Config) (t : Term) (s u : World) : Prop :=
  ∃ a b v, validate c t s = .ok () a ∧ bind c .managedWarm a = .ok b v ∧
    tx (authorizationSQL b t) false v = .ok "authorized" u

private theorem originalTerm {writer} (ok : authorized tx c t s = .ok writer u) :
    Authorized tx c t s u ∧ writer = stamped tx t := by
  apply Triple.of_ok ok
  unfold authorized
  vcgen
  all_goals simp only [beq_iff_eq] at *
  all_goals subst_vars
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
  have proof := ok
  apply Triple.of_ok proof
  unfold Intake.capture
  vcgen
  subst_vars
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
  apply Triple.of_ok ok
  unfold attach Intake.attach
  vcgen
  subst_vars
  obtain ⟨issued, rfl⟩ := originalTerm ‹authorized _ _ _ _ = _›
  exact ⟨_, _, _, _, _, _, issued, ‹_›, captured ‹_›, ‹_›, rfl, rfl⟩

end Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease
