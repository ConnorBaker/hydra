module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry
import all HydraCompletionPostgres.ResourceReserved
public import HydraEvaluation.IetsJournal.Reader
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationConsumer
public import HydraQueuePostgresLaws.NamedEvaluationConsumer.Retry
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Group
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork Checkpoint

open ManagedWarm (Transfer)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Registration, original-grant and reservation checks in order, ending
with the comparison read on the protected named ledger. -/
public def Qualified (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (r : Receipt) (s t : Token) : Prop :=
    let c := l.evaluator.config
    ∃ bound b d e f h work view winner,
      verified l s = .ok bound b ∧
      Reconcile.originalGrant l i.trigger i.original route.claimant b = .ok r.original d ∧
      candidate i r.original id = .ok (work, r.successor) ∧
      retainedPage l bound i r.original d = .ok r.retained e ∧
      ensure l bound i r work route e = .ok () f ∧ recorded l i r f = .ok true h ∧
      ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits r.successor .ordinary h = .ok view t ∧
      view.receipt = some (.recorded (.granted 1)) ∧ view.winner = some winner ∧
      ((winner.row.call = r.successor ∧ winner.row.assignment = 1) ∨
       (winner.row.call.operation ≠ r.successor.operation ∧ 1 < winner.row.assignment))

/-- A returned receipt is tied to the original trigger, the checked
replacement proposal and the retained range. After inspecting the transfer
record, the named comparison is either still the winner or strictly older.
The SQL writer must enforce the guards and preserve both histories. -/
public theorem reserved {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {r : Receipt} {s t : Token}
    (ok : reserve l i route s = .ok r t) :
    Qualified l i route r s t := by
  apply Triple.of_ok ok
  unfold reserve
  vcgen
  subst_vars
  obtain ⟨_, winner, _, state⟩ := ResourceReservedPostgres.Decision.granted
    (ResourceReservedPostgres.Decision.read_consistent (by assumption)) (by assumption)
  refine ⟨_, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption, by assumption, winner, ?_⟩
  exact state.imp (fun h => ⟨h.1, h.2.1.symm⟩) (fun h => ⟨h.1, h.2.1⟩)

/-- The conditional request moves to a distinct protected journal without
changing the generation, registered claimant, inputs or resource demand.
This check is local. Global freshness still requires exclusive allocation. -/
public theorem replacement {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {r : Receipt} {s t : Token}
    (ok : reserve l i route s = .ok r t) :
    ∃ old next binding, r.original.work = .ok old ∧
      ResourceReservation.Binding.decode r.original.call.request.descriptor = .ok binding ∧
      old.authority ≠ id.val ∧ NamedEvaluationConsumer.validReplacement old next
        r.original.call.operation i.operation id.val ∧
      next.attempt = ⟨old.attempt.invocation, i.attempt⟩ ∧ next.operation = i.token ∧
      r.successor.key = r.original.call.key ∧ r.successor.operation = i.operation ∧
      r.successor.request.claimant = route.claimant ∧ r.successor.request.expected = some 0 ∧
      ResourceReservation.Binding.encode {binding with work := next.encode} =
        .ok r.successor.request.descriptor := by
  obtain ⟨_, _, _, _, _, _, next, _, _, _, first, proposed, _⟩ := reserved ok
  obtain ⟨_, _, _, _, _, _, _, checked, _⟩ := Reconcile.original_granted first
  have claimant := (Scheduled.proposedAt checked).1.1
  unfold candidate at proposed
  cases h : r.original.work with
  | error => rw [h] at proposed; cases proposed
  | ok old =>
    rw [h] at proposed
    dsimp only [Bind.bind, Except.bind] at proposed
    split at proposed
    case h_1 => contradiction
    rename_i actual created
    split at proposed
    case isFalse => contradiction
    rename_i valid
    simp only [Bool.and_eq_true, bne_iff_ne] at valid
    split at proposed
    case h_1 => contradiction
    rename_i b decoded
    split at proposed
    case h_1 => contradiction
    rename_i encoded formed
    have facts := Descriptor.created created
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at proposed
    rw [← proposed.2]
    exact ⟨old, actual, b, rfl, decoded, valid.1, valid.2, facts.1, facts.2.2.2.2.1, rfl,
      rfl, claimant, rfl, formed⟩

/-- Every retained ordinal is from the original open range. The range
contains neither the selected name nor a gap, and preserves raw lines. -/
public theorem retained {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {r : Receipt} {s t : Token}
    (ok : reserve l i route s = .ok r t) :
    let e := l.evaluator
    ∃ old sql answer saved a b, r.original.work = .ok old ∧
      statement (checkpoint l) r.original 0 i.frontier = .ok sql ∧
      Early.ledger e.source e.writer e.config sql true a = .ok answer b ∧
      parse answer = .ok saved ∧
      r.retained.attempt = old.attempt ∧ r.retained.source = old.source ∧
      r.retained.start = 0 ∧ r.retained.terminal = none ∧
      r.retained.reports.size = i.frontier ∧
      r.retained.reports.toList.map (·.ordinal) = List.range' 0 i.frontier ∧
      (∀ row ∈ r.retained.reports, row.report.1.name ≠ l.rule.name) ∧
      (⟨⟨0, none⟩, r.retained⟩ : Range).rows = saved.rows := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, found, _⟩ := reserved ok
  rcases r with ⟨orig, ret, succ⟩
  apply Triple.of_ok found
  unfold retainedPage frozenPage
  vcgen invariants
  · fun _ _ _ _ => True
  subst_vars
  rename_i old hwork hsql answer b htx hparse _ _ hcond _ _ _ _ _ _ _ _ _
  have ⟨range, raw, count, unrelated⟩ := hcond
  refine ⟨old, _, answer, _, _, b, hwork, hsql, htx, hparse, rfl, rfl, rfl, rfl, count, ?_,
    unrelated, raw⟩
  simp only [Range.valid, Bool.and_eq_true, decide_eq_true_eq] at range
  rw [← count]
  exact range.1.2.2.2.1

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
