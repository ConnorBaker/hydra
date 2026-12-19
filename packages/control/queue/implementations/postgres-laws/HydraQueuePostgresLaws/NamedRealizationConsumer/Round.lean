module

public import HydraQueuePostgres.NamedRealizationConsumer.Round
public import HydraQueuePostgres.NamedRealizationConsumer.Execution
public import HydraQueuePostgres.HeldRound.Cursor
import all HydraQueuePostgres.NamedRealizationConsumer
import all HydraQueuePostgres.NamedRealizationConsumer.Execution
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedRealizationConsumer.Round
public import HydraQueuePostgresLaws.HeldRound
public import HydraQueuePostgresLaws.HeldRound.Cursor
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.Execution

namespace Hydra.Controller.NamedRealizationConsumer.Postgres

open Hydra.Completion DurableQueue

open Hydra.Completion.Postgres.Evidence (ManagedPool)

open Std.Do Hydra.WP

set_option experimental.vcgen true

namespace Round

variable (r : Round)

local notation "Token" => ST.Internal.Void IO.RealWorld

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- The first slot was recovered from retained evidence, or an absent
comparison was followed by a successful exact reservation. -/
public def Prepared (j : Execution.Job) (dst : Call) (a b : Token) : Prop :=
  let s := PostgresAdmission.Identity.scope j.source j.writer j.config
  ∃ i u, (j.target.activation s).retain j.pool dst (input s j.call j.item) a = .ok i u ∧
    (i.receipt u = .ok (some (.recorded (.granted 0))) b ∨
      ∃ v grant, i.receipt u = .ok none v ∧
        reserve j.source j.writer j.config j.target j.pool j.call j.item v = .ok grant b)

private theorem ensured {j dst a b} (ok : ensure j dst a = .ok () b) : Prepared j dst a b := by
  apply Triple.of_ok ok
  unfold ensure
  vcgen
  · subst_vars
    exact ⟨_, _, by assumption, .inr ⟨_, _, by assumption, by assumption⟩⟩
  · subst_vars
    exact ⟨_, _, by assumption, .inl (by assumption)⟩

/-- The source and reverse binding were checked before reading the exact
activation on the configured slot history. These are separate observations. -/
public theorem verified {a b : Token} (ok : r.verify a = .ok () b) :
    ∃ u pin, (PostgresAdmission.Identity.scope r.source r.writer r.config).binding.verify a = .ok () u ∧
      r.pool.pool.store.lineage = some pin ∧ pin.identity = r.target.history ∧
      r.pool.readActivation u = .ok r.target.token b := by
  apply Triple.of_ok ok
  unfold verify
  cases hp : r.pool.pool.store.lineage with
  | none =>
    vcgen
  | some pin =>
    vcgen
    · simp only [hp] at *
      refine ⟨_, pin, by assumption, rfl, by grind, ?_⟩
      grind

private theorem original_decision {j view a b} (ok : Execution.original j a = .ok view b) :
    view.receipt = some (.recorded (.granted 0)) ∧
    (view.entry = .pending (some 0) ∨ view.entry = .terminal 0 .succeeded) := by
  apply Triple.of_ok ok
  unfold Execution.original
  vcgen
  all_goals grind

/-- An individual successful visit uses the retained owner, original
charge and exact projected work, even when the worker has released its slot. -/
public theorem visited {row : r.Wake} {a b : Token} (ok : r.visit row a = .ok () b) :
    row.assignment = 0 ∧ row.call.request.claimant = r.target.claimant ∧
    ∃ dst item u view v,
      project r.target row.call = .ok dst ∧
      PostgresAdmission.Identity.recover r.source r.writer r.config row.call a = .ok (some item) u ∧
      item.worker = r.target.worker ∧
      Execution.original (r.job row item) u = .ok view v ∧ view.charged = some true ∧
      view.receipt = some (.recorded (.granted 0)) ∧
      ((view.entry = .pending (some 0) ∧ ∃ w result, Prepared (r.job row item) dst v w ∧
        Execution.visit (r.job row item) r.policy r.transport w = .ok result b) ∨
       (view.entry = .terminal 0 .succeeded ∧ ∃ result,
        Execution.settle (r.job row item) r.policy v = .ok result b)) := by
  apply Triple.of_ok ok
  unfold visit
  vcgen
  · grind
  · exact (projected (by assumption)).2.2.2.1
  · subst_vars
    exact ⟨_, _, _, _, _, by assumption, by assumption, by grind, by assumption, by assumption,
      (original_decision (by assumption)).1, .inl ⟨by grind, _, _, ensured (by assumption), by assumption⟩⟩
  · grind
  · exact (projected (by assumption)).2.2.2.1
  · subst_vars
    refine ⟨_, _, _, _, _, by assumption, by assumption, by grind, by assumption, by assumption,
      (original_decision (by assumption)).1, .inr ⟨?_, _, by assumption⟩⟩
    exact (original_decision (by assumption)).2.resolve_left (by grind)

/-- The installed reader and common round use the same owner and verify
the same endpoints before opening and after joining all visits. -/
public theorem reopened {batch a b} (ok : r.runOnce batch a = .ok () b) :
    ∃ u held v tx, r.verify a = .ok () u ∧
      r.openSource batch u = .ok held v ∧
      HeldRound.Postgres.Cursor.openSource tx
        ⟨role r.target, r.config.pin, r.config.pool, r.config.limits, .ordinary⟩ batch u = .ok held v ∧
      HeldRound.run held r.visit r.verify true v = .ok () b := by
  apply Triple.of_ok ok
  unfold runOnce
  vcgen
  · subst_vars
    exact ⟨_, _, _, guarded r.writer r.scope r.target, by assumption, by assumption, by assumption,
      by assumption⟩

end Round

end Hydra.Controller.NamedRealizationConsumer.Postgres
