module

public import HydraQueueSQLite.NamedEvaluationMaterialization.Joint
public import HydraFoundationProof.WP
import HydraRegistrySQLite.JobsetRunRegistry
import all HydraQueueSQLite.NamedEvaluationMaterialization.Joint
import all HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueSQLite.DurableQueue.Selection
import all HydraQueueNix.NamedPlacement.Joint

namespace Hydra.Controller.NamedEvaluationMaterialization.Joint

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork
open Hydra.Completion.ResourceReservation (Limit)
open RealizationHandoff (SelectedIntent)
open Hydra.WP Std.WP

/-- Each cited row uniquely occurs in the original job. In particular a
literal for any requested name cannot be replaced by an unknown path. -/
public theorem rendered {rule assignment report bytes}
    (ok : render rule assignment report = .ok bytes) :
    ∃ p : Projection rule report.job, bytes = citation rule report assignment p ∧
      p.entries.map Prod.fst = rule.outputs ∧
      ∀ row ∈ p.entries, report.job.outputs.toList.filter (·.1 == row.1) = [row] := by
  unfold render at ok
  cases observed : project rule report.job with
  | error => rw [observed] at ok; cases ok
  | ok p =>
    simp only [observed, bind, Except.bind] at ok
    cases h : localJob report p <;> rw [h] at ok <;> cases ok
    exact ⟨p, rfl, p.names, p.unique⟩

/-- The pinned report and registry calls required for one child. These
observations do not assert a single transaction across databases. -/
public def Checked (sqlite registrations ledger : System.FilePath) (history scope : String)
    (limits : Array Limit) (policy : Policy) (attempt : Journal.Attempt) (rule : Rule)
    (item : SelectedIntent) (key : Key) (job : Iets.Job) (s t : World) : Prop :=
  rule ∈ policy.joint ∧
  ∃ lineage source trigger run grant work items checkpoint required a u b c d e f g,
    DurableQueue.SQLiteSelection.pins sqlite registrations ledger history scope limits s =
      .ok (lineage, source) a ∧
    SQLiteJobsetRunRegistry.byInvocationUsing (source.read sqlite) attempt.invocation a =
      .ok (some (trigger, run)) u ∧ run.attempt = attempt ∧
    DurableQueue.SQLiteSelection.evaluator sqlite ledger lineage limits attempt run.binding u = .ok grant b ∧
    NamedCapacity.interpret grant.call.request.descriptor = .ok work ∧
    check sqlite source limits policy.target grant (matching policy work) b = .ok () c ∧
    rule ∈ matching policy work ∧
    source.items sqlite grant c = .ok items d ∧
    (items.toList.filter fun (i, _) => i.origin.attempt == attempt && i.origin.name == rule.name &&
      i.origin.selection == rule.selection) = [(item, key)] ∧
    DurableQueue.SQLiteSelection.positive sqlite ledger ⟨lineage, policy.bytes⟩ grant rule.name
      item.ordinal d = .ok job e ∧
    (∃ p : Projection rule job, item.evidence = citation rule
      ⟨attempt, ⟨grant.call, work.source, work.authority⟩, item.ordinal, rule.name, job⟩ grant.assignment p) ∧
    SQLite.position sqlite ledger ⟨lineage, policy.bytes⟩ grant e = .ok checkpoint f ∧
    SQLite.saved sqlite ledger ⟨lineage, policy.bytes⟩ grant checkpoint f = .ok required g ∧
    receipt item key ∈ required ∧
    SQLite.checked (SQLite.covered required (items.map fun (i, k) => receipt i k)) g = .ok () t

/-- A positive read requires both an exact family citation and a saved
receipt naming that very registration and key. -/
public theorem readJob_checked {sqlite registrations ledger history scope limits policy attempt rule item key job s t}
    (ok : readJob sqlite registrations ledger history scope limits policy attempt rule s =
      .ok (item, key, job) t) :
    Checked sqlite registrations ledger history scope limits policy attempt rule item key job s t := by
  apply Triple.of_ok ok; unfold readJob; set_option experimental.vcgen true in vcgen; subst_vars
  have hsel := ‹selectedItem _ _ _ = Except.ok (_, _)›
  unfold selectedItem at hsel; split at hsel <;> simp_all
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hsel)
  obtain ⟨rfl, rfl, rfl⟩ := (by assumption : item = _ ∧ key = _ ∧ job = _)
  obtain ⟨p, ep, _⟩ := rendered ‹render _ _ _ = .ok _›
  exact ⟨‹rule ∈ policy.joint ∧ _›.1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    by assumption, by assumption, rfl, by assumption, by assumption,
    by assumption, by assumption, by assumption, by assumption, by assumption,
    ⟨p, ep⟩, by assumption, by assumption, by assumption, by assumption⟩

public theorem read_checked {sqlite registrations ledger history scope limits policy attempt rule item key s t}
    (ok : read sqlite registrations ledger history scope limits policy attempt rule s =
      .ok (item, key) t) :
    ∃ job, Checked sqlite registrations ledger history scope limits policy attempt rule item key job s t := by
  unfold read at ok; obtain ⟨⟨i, k, j⟩, _, found, ok⟩ := EIO.bind_ok ok
  cases (EIO.pure_ok ok).2; cases (EIO.pure_ok ok).1; exact ⟨j, readJob_checked found⟩

end Hydra.Controller.NamedEvaluationMaterialization.Joint
