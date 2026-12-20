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
  unfold readJob at ok
  obtain ⟨_, _, valid, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, rfl⟩ := IO.ofExcept_ok valid
  split at ok
  case isFalse => exact False.elim (by rw [EIO.bind_throw_eq] at ok; cases ok)
  rename_i allowed
  obtain ⟨⟨lineage, source⟩, _, pins, ok⟩ := EIO.bind_ok ok
  obtain ⟨_ | ⟨_, run⟩, _, lookup, ok⟩ := EIO.bind_ok ok
  · dsimp only at ok
    rw [EIO.throw_eq] at ok
    cases ok
  dsimp only at ok
  split at ok
  case isFalse => exact False.elim (by rw [EIO.bind_throw_eq] at ok; cases ok)
  rename_i attemptOK
  obtain ⟨grant, _, assigned, ok⟩ := EIO.bind_ok ok
  obtain ⟨work, _, decoded, ok⟩ := EIO.bind_ok ok
  obtain ⟨_ | _, _, mode, ok⟩ := EIO.bind_ok ok
  case some =>
    dsimp only at ok
    rw [EIO.throw_eq] at ok
    cases ok
  obtain ⟨workParsed, rfl⟩ := IO.ofExcept_ok decoded
  obtain ⟨_, rfl⟩ := IO.ofExcept_ok mode
  obtain ⟨_, _, confirmed, ok⟩ := EIO.bind_ok ok
  split at ok
  case isFalse => exact False.elim (by rw [EIO.bind_throw_eq] at ok; cases ok)
  rename_i member
  obtain ⟨items, _, observed, ok⟩ := EIO.bind_ok ok
  obtain ⟨⟨child, address⟩, _, registered, ok⟩ := EIO.bind_ok ok
  obtain ⟨hreg, rfl⟩ := IO.ofExcept_ok registered
  unfold selectedItem at hreg
  split at hreg
  case h_2 => cases hreg
  rename_i exact
  cases hreg
  dsimp only at ok
  split at ok
  case isFalse => exact False.elim (by rw [EIO.bind_throw_eq] at ok; cases ok)
  obtain ⟨job, _, positive, ok⟩ := EIO.bind_ok ok
  obtain ⟨expected, _, built, ok⟩ := EIO.bind_ok ok
  split at ok
  case isFalse => exact False.elim (by rw [EIO.bind_throw_eq] at ok; cases ok)
  rename_i same
  obtain ⟨checkpoint, _, position, ok⟩ := EIO.bind_ok ok
  obtain ⟨required, _, saved, ok⟩ := EIO.bind_ok ok
  split at ok
  case isFalse => exact False.elim (by rw [EIO.bind_throw_eq] at ok; cases ok)
  rename_i present
  obtain ⟨_, _, covered, ok⟩ := EIO.bind_ok ok
  rw [EIO.pure_eq] at ok
  cases ok
  obtain ⟨hr, rfl⟩ := IO.ofExcept_ok built
  obtain ⟨p, ep, _⟩ := rendered hr
  exact ⟨allowed.1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, pins, lookup, attemptOK, assigned, workParsed, confirmed, member, observed, exact, positive,
    ⟨p, (eq_of_beq same).symm.trans ep⟩, position, saved, present, covered⟩

public theorem read_checked {sqlite registrations ledger history scope limits policy attempt rule item key s t}
    (ok : read sqlite registrations ledger history scope limits policy attempt rule s =
      .ok (item, key) t) :
    ∃ job, Checked sqlite registrations ledger history scope limits policy attempt rule item key job s t := by
  unfold read at ok
  obtain ⟨⟨i,k,j⟩, _, found, ok⟩ := EIO.bind_ok ok
  dsimp only at ok
  rw [EIO.pure_eq] at ok
  cases ok
  exact ⟨j, readJob_checked found⟩

end Hydra.Controller.NamedEvaluationMaterialization.Joint
