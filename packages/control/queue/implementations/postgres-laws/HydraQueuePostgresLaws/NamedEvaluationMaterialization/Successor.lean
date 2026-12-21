module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.AutoRoute
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueue.NamedEvaluationMaterialization.Successor.Selection
public import HydraEvaluationApi.Remote.RecoveryPrefix
public import HydraEvaluation.IetsJournal.Reader
public import HydraFoundationProof.WP
public import HydraQueueLaws.NamedEvaluationMaterialization.Successor.Reconciliation
public import HydraQueuePostgresLaws.NamedEvaluationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import all HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionApi.AuthorizedCompletion
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.AutoRoute
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
import all HydraQueuePostgresLaws.NamedEvaluationMaterialization

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork Std.Do Hydra.WP
open DurableQueue Checkpoint NamedRealizationConsumer.Postgres
open RealizationHandoff (SelectedIntent)
open ManagedWarm (Link GroupLink Transfer)

set_option experimental.vcgen true

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

section Base

/-- Registration, original-grant and reservation checks in order, ending
with the comparison read on the protected named ledger. -/
public def Qualified (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (r : Receipt) (s t : World) : Prop :=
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
    {route : Protected ε id} {r : Receipt} {s t : World}
    (ok : reserve l i route s = .ok r t) :
    Qualified l i route r s t := by
  apply Triple.of_ok ok; unfold reserve; vcgen; subst_vars
  obtain ⟨_, winner, _, state⟩ := ResourceReservedPostgres.Decision.granted
    (ResourceReservedPostgres.Decision.read_consistent (by assumption)) (by assumption)
  exact ⟨_, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption, by assumption, winner,
    state.imp (fun h => ⟨h.1, h.2.1.symm⟩) (fun h => ⟨h.1, h.2.1⟩)⟩

/-- The conditional request moves to a distinct protected journal without
changing the generation, registered claimant, inputs or resource demand.
This check is local. Global freshness still requires exclusive allocation. -/
public theorem replacement {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {r : Receipt} {s t : World}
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
    rw [h] at proposed; dsimp only [Bind.bind, Except.bind] at proposed
    split at proposed; case h_1 => contradiction
    rename_i actual created
    split at proposed; case isFalse => contradiction
    rename_i valid; simp only [Bool.and_eq_true, bne_iff_ne] at valid
    split at proposed; case h_1 => contradiction
    rename_i b decoded
    split at proposed; case h_1 => contradiction
    rename_i encoded formed
    have facts := Descriptor.created created
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at proposed
    rw [← proposed.2]
    exact ⟨old, actual, b, rfl, decoded, valid.1, valid.2, facts.1, facts.2.2.2.2.1, rfl, rfl, claimant, rfl, formed⟩

/-- Every retained ordinal is from the original open range. The range
contains neither the selected name nor a gap, and preserves raw lines. -/
public theorem retained {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {r : Receipt} {s t : World}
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
  apply Triple.of_ok found; unfold retainedPage frozenPage; vcgen invariants
  · fun _ _ _ _ => True
  subst_vars; rename_i old hwork hsql answer b htx hparse _ _ hcond _ _ _ _ _ _ _ _ _
  have ⟨range, raw, count, unrelated⟩ := hcond
  refine ⟨old, _, answer, _, _, b, hwork, hsql, htx, hparse, rfl, rfl, rfl, rfl, count, ?_, unrelated, raw⟩
  simp only [Range.valid, Bool.and_eq_true, decide_eq_true_eq] at range; rw [← count]; exact range.1.2.2.2.1

end Base

section Visit

/-- The port used for Start can return only the exact charged dispatch
and only after observing that dispatch on the actual reopened store. -/
public theorem dispatched {store : ResourceReservation.Store} {call key d} {s t : World}
    (seen : (restricted store call).authority.dispatch key s = .ok (some d) t) :
    key = call.key ∧ d = expected call ∧ store.authority.dispatch key s = .ok (some d) t := by
  apply Triple.of_ok seen; simp only [restricted]; split <;> vcgen <;> grind

/-- The same held inventory includes the predecessor. It cannot reach
a journal or a reservation operation through this visitor. -/
public theorem skipped_assignment {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} (other : row.assignment ≠ 1) (s : World) :
    visit l i route row s = .ok .skipped s := by
  have hnot : recover l i route row s = .ok none s := by
    unfold recover guard; rw [OptionT.run_bind]
    simp only [beq_false_of_ne other, Bool.false_eq_true, ↓reduceIte,
      Alternative.failure, OptionT.fail, Option.elimM, OptionT.run, OptionT.mk, pure_bind, Option.elim]
    apply Triple.ok_of; vcgen
  unfold visit; exact NamedEvaluationMaterialization.Successor.visitM_ok_skipped_of_recover_none hnot

/-- Point reads behind a successor visit. They neither allocate a
replacement nor use the historical receipt as a dispatch permission. -/
public def Recovered (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (r : Receipt) (work : Descriptor) (s t : World) : Prop :=
  ∃ bound b d e,
    verified l s = .ok bound b ∧
    Reconcile.originalGrant l i.trigger i.original route.claimant b = .ok r.original d ∧
    candidate i r.original id = .ok (work, r.successor) ∧
    retainedPage l bound i r.original d = .ok r.retained e ∧
    recorded l i r e = .ok true t ∧ NamedCapacity.interpret r.successor.request.descriptor = .ok work

private theorem recovered {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {r work} {s t : World}
    (ok : recover l i route row s = .ok (some (r, work)) t) :
    row.assignment = 1 ∧ row.call = r.successor ∧ Recovered l i route r work s t := by
  apply Triple.of_OptionT_some ok; unfold guard; vcgen
  all_goals try (exfalso; first
    | exact Hydra.WP.OptionT.fail_EIO_some_absurd (by assumption)
    | exact Hydra.WP.OptionT.lift_throw_EIO_some_absurd (by assumption))
  · grind
  · grind
  · rename_i hpair _; obtain ⟨hr, hw⟩ := Prod.mk.inj hpair; subst hr hw; subst_vars
    obtain ⟨_, hs1⟩ := Hydra.WP.OptionT.ofExcept_IO_some_ok (by assumption :
      OptionT.run (IO.ofExcept (do let a ← candidate i receipt.original id; pure (some a))) _ =
        .ok (some (decoded, receipt.successor)) _)
    obtain ⟨_, hs2⟩ := Hydra.WP.OptionT.ofExcept_IO_some_ok (by assumption :
      OptionT.run (IO.ofExcept (do let a ← NamedCapacity.interpret receipt.successor.request.descriptor; pure (some a))) _ =
        .ok (some decoded) _)
    subst hs1 hs2
    refine ⟨_, _, _, _, by assumption, by assumption, ?_, by assumption, by assumption, ?_⟩
    · cases h : candidate i receipt.original id <;> simp_all
    · cases h : NamedCapacity.interpret receipt.successor.request.descriptor <;> simp_all

/-- A match follows one recorded transfer, a successful protected Begin,
the comparison on that journal and a final exact dispatch observation.
Even this last read cannot authorize a later registration. -/
public theorem matched {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {result} {s t : World}
    (ok : visit l i route row s = .ok (.matched result) t) :
    let e := l.evaluator
    let c := e.config
    let r := result.receipt
    let work := result.work
    row.assignment = 1 ∧ row.call = r.successor ∧
    ∃ store a b d f, Recovered l i route r work s a ∧
      ResourceReservedPostgres.reopen (Early.ledger e.source e.writer c) c.pool c.limits c.pin.identity a =
        .ok store b ∧
      NamedCapacity.begin (restricted store r.successor) (.bound route) r.successor b =
        .ok (.ok result.admission) d ∧
      Remote.RecoveryPrefix.compare (fun report => report.2.toUTF8) (IetsJournal.reader route.reader.reader)
        work.attempt work.source r.retained.reports i.frontier d = .ok (.ok (some result.confirmed)) f ∧
      store.authority.dispatch r.successor.key f = .ok (some (expected r.successor)) t := by
  unfold visit at ok
  obtain ⟨⟨rec, work⟩, store, admission, confirmed, a, b, d, f, hrec, hreopen, hbegin, hcmp, hdisp, hfin⟩ :=
    NamedEvaluationMaterialization.Successor.visitM_ok_matched ok
  obtain ⟨hassign, hcall, checked⟩ := recovered hrec
  have hbeg' : NamedCapacity.begin (restricted store rec.successor) (.bound route) rec.successor b =
      .ok (.ok admission) d := by apply Triple.of_ok hbegin; vcgen <;> grind
  have hcur : store.authority.dispatch rec.successor.key f = .ok (some (expected rec.successor)) t := by
    apply Triple.of_ok hdisp; vcgen; simp_all
  subst hfin; exact ⟨hassign, hcall, store, a, b, d, f, checked, hreopen, hbeg', hcmp, hcur⟩

end Visit

section ScheduledVisit

/-- Observe the installed policy, original registration and placement at
the operator's exact jobset and token. -/
public def Registered (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (r : Request) (trigger : Scheduled.Trigger) (s t : World) : Prop :=
  checkedTrigger l scope r.trigger placement s = .ok trigger t

/-- The lookup uses the request token and scope, never a neighboring
invocation from the original roster. -/
public theorem Registered.exact {l : Transfer grouped} {scope placement r trigger s t}
    (ok : Registered l scope placement r trigger s t) :
    trigger.scope = scope ∧ trigger.token = r.trigger := by
  apply Triple.of_ok ok; unfold checkedTrigger
  cases grouped <;> simp only [Reconcile.checkedTrigger, Reconcile.groupTrigger, Reconcile.triggerAt] <;>
    vcgen <;> grind

/-- A matched visit came from the exact original grant and its observed
pending, held winner. The visitor's last dispatch check is a later read. -/
public theorem scheduled_matched {l : Transfer grouped} {scope placement original} {id : JournalAuthority.Id}
    {route : Protected ε id} {r result} {s t : World}
    (ok : visitScheduled l scope placement original route r s = .ok (.matched result) t) :
    let e := l.evaluator
    let c := e.config
    ∃ trigger call prior a b view d winner,
      Registered l scope placement r trigger s a ∧
      Scheduled.proposalAt l trigger original route.claimant a = .ok (call, prior) b ∧
      ResourceReservedPostgres.Decision.read (Early.ledger e.source e.writer c)
        c.pin c.pool c.limits call .ordinary b = .ok view d ∧
      view.winner = some winner ∧ Eligible r call view winner ∧
      visit l (r.intent trigger original) route ⟨winner.row.call, winner.row.assignment⟩ d =
        .ok (.matched result) t := by
  apply Triple.of_ok ok; unfold visitScheduled; vcgen; all_goals try (exfalso; grind)
  exact ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
    by assumption, by grind⟩

end ScheduledVisit

section ScheduledReserve

/-- The returned assignment-one receipt is qualified for the requested
trigger, original key and operation. The replacement carries the submitted
operation. The observations include the exact reservation call, so the
replacement and retained-prefix theorems apply even to a historical retry. -/
public theorem scheduled_reserved {l : Transfer grouped} {scope placement original} {id : JournalAuthority.Id}
    {route : Protected ε id} {r result} {s t : World}
    (ok : reserveScheduled l scope placement original route r s = .ok result t) :
    ∃ trigger prior a b,
      Registered l scope placement r trigger s a ∧ trigger.scope = scope ∧ trigger.token = r.trigger ∧
      Scheduled.proposalAt l trigger original route.claimant a = .ok (result.original.call, prior) b ∧
      result.original.call.key.request = r.request ∧ result.original.call.key.generation = r.generation ∧
      result.original.call.operation = r.operation ∧
      result.successor.key = result.original.call.key ∧ result.successor.operation = r.nextOperation ∧
      reserve l (r.intent trigger original) route b = .ok result t ∧
      Qualified l (r.intent trigger original) route result b t := by
  apply Triple.of_ok ok; unfold reserveScheduled; vcgen; subst_vars
  have exactTrigger := Registered.exact (by assumption)
  obtain ⟨_, _, _, _, _, _, _, _, _, key, operation, _⟩ := replacement (by assumption)
  dsimp only [Request.intent] at operation
  refine ⟨_, _, _, _, by assumption, exactTrigger.1, exactTrigger.2, by assumption, ?_, ?_, ?_,
    ?_, ?_, by assumption, reserved (by assumption)⟩ <;> grind

end ScheduledReserve

section Discovery

/-- Point discovery certifies the original registered parent, immutable
transfer and comparison. The retained page carries its own producer and
the observed replacement is the one from the stored grant descriptor. -/
public def Identified (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (original target : JournalAuthority.Id) (token : ByteArray) (d : Discovery) (s t : World) : Prop :=
  let i := d.intent
  let r := d.receipt
  let c := l.evaluator.config
  ∃ a b h u v w registered,
    Registered l scope placement d.request i.trigger s a ∧ i.trigger.scope = scope ∧
    i.trigger.token = token ∧ i.original = original ∧
    Scheduled.proposalAt l i.trigger original placement.claimant a = .ok (r.original.call, registered) b ∧
    hint l r.original.call b = .ok (some (i.frontier, i.operation, r.successor.request.descriptor)) h ∧
    NamedCapacity.interpret r.successor.request.descriptor = .ok d.producer ∧
    i.attempt = d.producer.attempt.number ∧ i.token = d.producer.operation ∧
    Reconcile.originalGrant l i.trigger original placement.claimant h = .ok r.original u ∧
    candidate i r.original target = .ok (d.producer, r.successor) ∧
    frozenPage l i r.original u = .ok r.retained v ∧ recorded l i r v = .ok true w ∧
    ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits r.successor .ordinary w =
      .ok d.decision t ∧ d.decision.receipt = some (.recorded (.granted 1))

/-- Every successful discovery of a transfer witnesses the ordered reads.
A hint alone cannot supply a new intent. -/
public theorem identified {l : Transfer grouped} {scope placement original target token d s t}
    (ok : discover l scope placement original target token s = .ok (some d) t) :
    Identified l scope placement original target token d s t := by
  unfold discover at ok; apply Triple.of_OptionT_some ok; vcgen
  all_goals simp only [OptionT.lift_some_iff, IO.ofExcept_ok_iff, EIO.throw_eq] at *
  all_goals try (exfalso; grind)
  obtain ⟨hwork, rfl⟩ := (by assumption : NamedCapacity.interpret _ = .ok _ ∧ _)
  obtain ⟨hcand, rfl⟩ := (by assumption : candidate _ _ _ = .ok _ ∧ _)
  subst_vars; dsimp only [OptionT.mk, OptionT.run] at *
  obtain ⟨hcall, hprod, hdesc⟩ := (by assumption : _ ∧ _ ∧ _)
  clear ok
  obtain ⟨scopeEq, tokenEq⟩ := Registered.exact (r := ⟨token, 0, 0, 0, 0, 0, 0, token⟩) (by assumption)
  refine ⟨_, _, _, _, _, _, _,
    (by unfold Registered; rw [Discovery.request, tokenEq]; exact by with_reducible assumption),
    scopeEq, tokenEq, rfl,
    (by rw [hcall]; exact by with_reducible assumption),
    (by rw [hcall, hdesc]; exact by with_reducible assumption),
    (by rw [hdesc, hprod]; exact by with_reducible assumption),
    by rw [hprod], by rw [hprod],
    by with_reducible assumption, by with_reducible assumption, by with_reducible assumption,
    by with_reducible assumption, by with_reducible assumption, by with_reducible assumption⟩

/-- The reconstructed visit request names the original registered key.
Rebinding that request to the same registration recovers the precise
intent, including the producer token allocated before the interruption. -/
public theorem requested {l : Transfer grouped} {scope placement original target token d s t}
    (ok : discover l scope placement original target token s = .ok (some d) t) :
    d.request.trigger = token ∧
    d.request.request = d.intent.trigger.run.attempt.invocation ∧
    d.request.generation = d.intent.trigger.run.attempt.number ∧
    d.request.intent d.intent.trigger original = d.intent ∧
    d.request.nextAttempt = d.producer.attempt.number ∧ d.request.nextToken = d.producer.operation := by
  obtain ⟨_, _, _, _, _, _, _, _, _, same, prior, proposed, _, _, attempt, operation, _⟩ := identified ok
  obtain ⟨_, _, _, _, _, _, key, _⟩ := Scheduled.proposedAt proposed
  exact ⟨same, by simp [Discovery.request, key], by simp [Discovery.request, key], by rw [← prior]; rfl, attempt, operation⟩

/-- An active discovery observed the exact pending, held assignment one.
This observation cannot exclude later cancellation or replacement. -/
public theorem active_winner {l : Transfer grouped} {scope placement original target token d s t}
    (ok : discover l scope placement original target token s = .ok (some d) t)
    (active : d.active) :
    d.decision.entry = .pending (some 1) ∧
    ∃ winner, d.decision.winner = some winner ∧ winner.row.call = d.receipt.successor ∧
      winner.row.assignment = 1 ∧ winner.held = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, read, receipt⟩ := identified ok
  obtain ⟨winner, seen, assignment, comparison⟩ :=
    ResourceReservedPostgres.Decision.granted (ResourceReservedPostgres.Decision.read_consistent read) receipt
  simp only [Discovery.active, Bool.and_eq_true, beq_iff_eq] at active
  rw [active.1] at assignment; change some 1 = some winner.row.assignment at assignment
  have one := Option.some.inj assignment
  rcases comparison with ⟨same, _, charge⟩ | ⟨_, later, _⟩
  · exact ⟨active.1, winner, seen, same, one.symm, Option.some.inj (charge.symm.trans active.2)⟩
  · exact False.elim ((Nat.ne_of_lt later) one)

/-- Only a discovered active assignment and a fresh scheduled visit can
confirm a replacement prefix for the exact group. -/
public theorem resumed_group {l : ManagedWarm.GroupLink} {scope placement original}
    {id : JournalAuthority.Id} {route : Protected ε id} {token result} {s t : World}
    (ok : resumeGroup l scope placement original route token s = .ok (some (.matched result)) t) :
    ∃ d a, Identified l scope placement original id token d s a ∧ d.active ∧
      visitScheduled l scope placement original route d.request a = .ok (.matched result) t := by
  unfold resumeGroup at ok; apply Triple.of_OptionT_some ok; vcgen
  all_goals try simp only [OptionT.lift_some_iff] at *
  all_goals try (exfalso; grind)
  subst_vars; dsimp only [OptionT.mk, OptionT.run] at *
  exact ⟨_, _, identified (by assumption), by assumption, by assumption⟩

end Discovery

namespace AutoRoute
section AutoRoute

/-- Every newly reserved automatic successor passes through `reserveScheduled`
and therefore establishes full `Successor.Qualified` provenance for the exact
original trigger, retained prefix frontier, and assignment-1 grant. -/
public theorem reserved_qualified {l : Transfer grouped} {scope placement original}
    {id : JournalAuthority.Id} {route : Protected ε id} {token receipt} {s t : World}
    (ok : reserveInFlight l scope placement original route token s = .ok (.reserved receipt) t) :
    ∃ req u trigger prior a b,
      req.trigger = token ∧
      reserveScheduled l scope placement original route req u = .ok receipt t ∧
      Registered l scope placement req trigger u a ∧
      trigger.scope = scope ∧ trigger.token = token ∧
      Scheduled.proposalAt l trigger original route.claimant a = .ok (receipt.original.call, prior) b ∧
      receipt.successor.key = receipt.original.call.key ∧
      receipt.successor.operation = req.nextOperation ∧
      reserve l (req.intent trigger original) route b = .ok receipt t ∧
      Qualified l (req.intent trigger original) route receipt b t := by
  apply Triple.of_ok ok; unfold reserveInFlight; vcgen; all_goals try (exfalso; grind)
  subst_vars
  obtain rfl := Outcome.reserved.inj (by assumption : Outcome.reserved _ = Outcome.reserved _)
  obtain ⟨trigger, prior, a, b, hreg, hscope, htok, hprop, _, _, _, hkey, hop, hrv, hqual⟩ :=
    scheduled_reserved (by assumption)
  exact ⟨_, _, trigger, prior, a, b, rfl, by assumption, hreg, hscope, htok, hprop, hkey, hop, hrv, hqual⟩

end AutoRoute
end AutoRoute

namespace Selection
open Lean (toJson fromJson? Json)

private def AcceptedUsing (l : Transfer grouped) (validate : SelectedIntent → IO α)
    (render : Render) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (row : Row l i route.claimant) (s t : World) : Prop :=
    row.assignment = 1 ∧
      ∃ m page item offer a b c d e,
        visit l i route row s = .ok (.matched m) a ∧ row.call = m.receipt.successor ∧
        Remote.pollFresh (IetsJournal.reader route.reader.reader) m.work.attempt m.work.source
          i.frontier m.confirmed.page.terminal 1 a = .ok (.ok page) b ∧
        propose l render m.receipt m.confirmed.page page = .ok item ∧
        item.registered.origin.attempt = SuccessorSelection.parent m.receipt.original ∧
        item.registered.evidence = item.producer.evidence ∧
        validate item.registered b = .ok offer c ∧
        ManagedWarm.inventory l m.work c = .ok #[] d ∧
        commit l i m.receipt (encode l i m.receipt m.confirmed.page page item.registered)
          d = .ok () e ∧ e = t

private theorem acceptedUsing {l : Transfer grouped} {validate : SelectedIntent → IO α} {render : Render} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {s t : World}
    (ok : acceptUsing l validate render i route row s = .ok true t) :
    AcceptedUsing l validate render i route row s t := by
  apply Triple.of_ok ok; unfold acceptUsing; vcgen; subst_vars
  obtain ⟨assignment, winner, _⟩ := matched (by assumption)
  obtain ⟨parent, _, _, _, citation⟩ := (SuccessorSelection.registered_iff (by assumption)).mp rfl
  refine ⟨assignment, _, _, _, _, _, _, _, _, _, by assumption, winner, by assumption,
    by assumption, parent, citation, by assumption, ?_, by assumption, rfl⟩
  grind

/-- Each accepted selection follows the recorded assignment-one Start and a
fresh successor suffix read. The protected writer receives that same proposal
with its unchanged citation under the original parent. -/
public def Accepted (l : Link) (render : Render) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (row : Row l i route.claimant) (s t : World) : Prop :=
  AcceptedUsing l (Early.validateOffer l.destination.config l.rule) render i route row s t

/-- A successful singleton acceptance witnesses those ordered checks. -/
public theorem accepted {l : Link} {render : Render} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {s t : World}
    (ok : accept l render i route row s = .ok true t) :
    Accepted l render i route row s t := acceptedUsing ok

/-- The same prefix, suffix, attribution and commit checks run against
the installed group with all ordered placements validated. -/
public def AcceptedGroup (l : GroupLink) (render : Render) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (row : Row l i route.claimant) (s t : World) : Prop :=
    ∃ link a, verifiedGroup l s = .ok link a ∧
      AcceptedUsing link (ManagedWarm.validateGroup link) render i route ⟨row.call, row.assignment⟩ a t

/-- The actual successful grouped acceptance has this trace. -/
public theorem acceptedGroup {l : GroupLink} {render : Render} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {s t : World}
    (ok : acceptGroup l render i route row s = .ok true t) :
    AcceptedGroup l render i route row s t := by
  apply Triple.of_ok ok; unfold acceptGroup; vcgen; subst_vars
  exact ⟨_, _, by assumption, acceptedUsing (by assumption)⟩

/-- Parsing a ticket recomputes the attribution and recovers the same
canonical bytes. The stored citation alone cannot authorize a different job. -/
public theorem decoded {l : Transfer grouped} {render trigger g bytes result}
    (ok : decode l render trigger g bytes = .ok result) :
    result.receipt.original = g ∧ result.intent.trigger = trigger ∧
    propose l render result.receipt result.compared result.suffix = .ok result.selection ∧
    result.selection.registered.origin.attempt = trigger.run.attempt ∧
    bytes = encode l result.intent result.receipt result.compared result.suffix
      result.selection.registered := by
  unfold decode at ok; dsimp only [Bind.bind, Except.bind] at ok
  repeat' first | split at ok | contradiction
  rename_i valid; cases ok; exact ⟨rfl, rfl, by assumption, valid.2.symm, valid.1⟩

/-- Ordered recovery of this exact accepted proposal. A completed delivery
has only an inventory read and the retained enrollment check after readback.
A pending delivery may issue the exact registration and enrollment again. -/
public def Repaired (l : Link) (render : Render) (i : Intent) (id : JournalAuthority.Id)
    (claimant : UInt64) (item : SelectedIntent) (child : Call) (s t : World) : Prop :=
  ∃ a b g c text bytes d offer h j completed k prior m n o,
    l.verify s = .ok () a ∧ ScheduledObservation.verifyTransfer l a = .ok () b ∧
    Reconcile.originalGrant l i.trigger i.original claimant b = .ok g c ∧
    l.tx s!"SELECT encode(ticket, 'hex') FROM hydra_resource_reserved.successor_selection
    WHERE request_id = {g.call.key.request} AND generation = {g.call.key.generation}" true c =
      .ok text h ∧ Sql.decodeBlob text = some bytes ∧
    decode l render i.trigger g bytes = .ok d ∧
    d.target = id ∧ d.intent.frontier = i.frontier ∧
    (∃ work, candidate i g id = .ok (work, d.receipt.successor)) ∧
    item = d.selection.registered ∧
    Early.validateOffer l.destination.config l.rule item h = .ok offer j ∧
    delivered l i d.receipt bytes none j = .ok completed k ∧
    inventory l d k = .ok prior m ∧
    child = ManagedWarm.proposal child.key offer ∧
    ManagedWarm.check l child (ManagedWarm.expected item offer) n =
      .ok () o ∧
    ((completed = some child.key.request ∧ prior = some child.key ∧ m = n ∧ o = t) ∨
      (completed = none ∧ delivered l i d.receipt bytes (some child.key.request) o =
        .ok (some child.key.request) t))

/-- Exact replay confirms the prior key without repeating enrollment. -/
public theorem repaired {l : Link} {render i id claimant item child s t}
    (ok : repair l render i id claimant s = .ok (item, child) t) :
    Repaired l render i id claimant item child s t := by
  apply Triple.of_ok ok; unfold repair repairUsing single Delivery.Repair.repairM; vcgen; all_goals try (exfalso; grind)
  all_goals
    subst_vars
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (_, _))
    obtain ⟨hsucc, hfront, htarget⟩ := (by assumption : _ ∧ _ ∧ _ = id)
    obtain ⟨work, hcand⟩ : ∃ w, candidate i g id = .ok (w, call) := ⟨_, by assumption⟩
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      (by with_reducible assumption), (by with_reducible assumption), (by with_reducible assumption),
      (by with_reducible assumption), (by with_reducible assumption), (by with_reducible assumption),
      htarget, hfront, ⟨work, by rw [hsucc]; exact hcand⟩, rfl,
      (by with_reducible assumption), (by with_reducible assumption), (by with_reducible assumption), rfl,
      (by with_reducible assumption), ?_⟩
  · exact .inr ⟨by grind, by dsimp only [child, ManagedWarm.proposal]; grind⟩
  · exact .inl ⟨by dsimp only [child, ManagedWarm.proposal]; grind, rfl, rfl, rfl⟩

/-- The ticket and both producer identities are checked before the first
child effect. Pending delivery confirms and enrolls the original logical
child. Completed delivery rechecks the entire protected enrollment. -/
public def RepairedGroup (l : GroupLink) (render : Render) (i : Intent) (id : JournalAuthority.Id)
    (claimant : UInt64) (item : SelectedIntent) (key : Key) (s t : World) : Prop :=
  ∃ link a g c text bytes d h j completed k prior m n o decision,
    verifiedGroup l s = .ok link a ∧
    Reconcile.originalGrant link i.trigger i.original claimant a = .ok g c ∧
    link.tx s!"SELECT encode(ticket, 'hex') FROM hydra_resource_reserved.successor_selection
    WHERE request_id = {g.call.key.request} AND generation = {g.call.key.generation}" true c =
      .ok text h ∧ Sql.decodeBlob text = some bytes ∧
    decode link render i.trigger g bytes = .ok d ∧
    d.target = id ∧ d.intent.frontier = i.frontier ∧
    (∃ work, candidate i g id = .ok (work, d.receipt.successor)) ∧
    item = d.selection.registered ∧
    ManagedWarm.validateGroup link item h = .ok () j ∧
    delivered link i d.receipt bytes none j = .ok completed k ∧
    inventory link d k = .ok prior m ∧
    NamedRealizationConsumer.Postgres.ManagedObservation.Observed (link.destination.writer · true)
      link.destination.config link.route.history link.route.scope link.rule item key decision n o ∧
    ((completed = some key.request ∧ prior = some key ∧ m = n ∧ o = t) ∨
      (completed = none ∧ ∃ u v rows,
        Early.confirm link.destination.source link.destination.config item m = .ok key u ∧
        inventory link d u = .ok (some key) v ∧
        PostgresAdmission.Enrollment.RetainedGroup link.destination.writer link.destination.config
          link.rule item key rows v n ∧
        delivered link i d.receipt bytes (some key.request) o = .ok (some key.request) t))

/-- Repair returns the key used by the full grouped observation. A recorded
delivery cannot stand in for absent registrations or missing alternatives. -/
public theorem repairedGroup {l : GroupLink} {render i id claimant item child s t}
    (ok : repairGroup l render i id claimant s = .ok (item, child) t) :
    RepairedGroup l render i id claimant item child s t := by
  apply Triple.of_ok ok; unfold repairGroup repairUsing group Delivery.Repair.repairM; vcgen
  all_goals try (exfalso; grind)
  all_goals
    subst_vars
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (_, _))
    obtain ⟨hsucc, hfront, htarget⟩ := (by assumption : _ ∧ _ ∧ _ = id)
    obtain ⟨work, hcand⟩ : ∃ w, candidate i g id = .ok (w, call) := ⟨_, by assumption⟩
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      (by with_reducible assumption), (by with_reducible assumption), (by with_reducible assumption),
      (by with_reducible assumption), (by with_reducible assumption),
      htarget, hfront, ⟨work, by rw [hsucc]; exact hcand⟩, rfl,
      (by with_reducible assumption), (by with_reducible assumption), (by with_reducible assumption),
      NamedRealizationConsumer.Postgres.ManagedObservation.observedGroup (by with_reducible assumption), ?_⟩
  · refine .inr ⟨by grind, _, _, _, by with_reducible assumption, ?_,
      PostgresAdmission.Enrollment.retainedGroup (by with_reducible assumption), ?_⟩ <;> grind
  · exact .inl ⟨by grind, rfl, rfl, rfl⟩

end Selection

namespace Observation
section Ordinary
open ScheduledObservation

/-- Evidence for the replacement branch, from the frozen selection through
the same destination key's checked enrollment. -/
public def Delivered (r : Reader) (trigger : Scheduled.Trigger) (g : Grant) (winner : Call)
    (p : Producer) (item : SelectedIntent) (call : Call) (s t : World) : Prop :=
  ∃ a bytes b d c e offer f view,
    r.verifyPolicy s = .ok () a ∧ ticket r g a = .ok (some bytes) b ∧
    Selection.decode r.link r.render trigger g bytes = .ok d ∧
    d.receipt.original = g ∧ d.receipt.successor = winner ∧
    p = ⟨d.target.val, winner.operation, 1, d.suffix.attempt, d.suffix.source⟩ ∧
    delivered r d bytes b = .ok (some call.key.request) c ∧
    Selection.inventory r.link d c = .ok (some call.key) e ∧
    item = d.selection.registered ∧ item.origin.attempt = trigger.run.attempt ∧
    Early.validateOffer r.destination.config r.rule item e = .ok offer f ∧
    call = ManagedWarm.proposal call.key offer ∧
    ManagedObservation.Confirmed r.results item call f view t

private theorem observeDelivered_checked {α : Type} {tx} {link : ManagedWarm.Transfer grouped}
    {render trigger g winner bytes expectedTarget} {finishChild : SelectedIntent → Key → IO α}
    {p item res s t}
    (ok : observeDelivered tx link render trigger g winner bytes expectedTarget finishChild s =
      .ok (p, some (item, res)) t) :
    ∃ d c key e,
      Selection.decode link render trigger g bytes = .ok d ∧
      d.receipt.original = g ∧ d.receipt.successor = winner ∧
      (∀ target, expectedTarget = some target → d.target = target) ∧
      p = ⟨d.target.val, winner.operation, 1, d.suffix.attempt, d.suffix.source⟩ ∧
      deliveredUsing tx link d bytes s = .ok (some key.request) c ∧
      Selection.inventory link d c = .ok (some key) e ∧
      item = d.selection.registered ∧ item.origin.attempt = trigger.run.attempt ∧
      finishChild item key e = .ok res t := by
  apply Triple.of_ok ok; unfold observeDelivered; vcgen; all_goals try (exfalso; grind)
  obtain ⟨rfl, h1⟩ := Prod.mk.inj (by assumption : (_, _) = (p, _))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1); subst_vars
  obtain ⟨original, _, _, logical, _⟩ := Selection.decoded (by assumption : Selection.decode _ _ _ _ _ = .ok _)
  simp only [Option.all_eq_true, decide_eq_true_eq] at *
  refine ⟨_, _, _, _, by assumption, original, by grind, ?_, rfl, by assumption, by assumption, rfl, logical, by assumption⟩
  intro target ht; subst ht; grind

private theorem fromTicket_checked {r trigger g winner p item call s t}
    (ok : fromTicket r trigger g winner s = .ok (some (p, some (item, call))) t) :
    Delivered r trigger g winner p item call s t := by
  unfold fromTicket at ok; apply Triple.of_OptionT_some ok; vcgen
  simp only [OptionT.lift_some_iff] at *; dsimp only [OptionT.mk, OptionT.run] at *; subst_vars
  obtain ⟨rfl, h1⟩ := Prod.mk.inj (by assumption : (_, _) = (_, some _))
  have hobs := (by assumption : observeDelivered _ _ _ _ _ _ _ _ _ _ = EST.Out.ok (_, _) _); rw [h1] at hobs
  obtain ⟨d, c, key, e, hdec, horig, hsucc, _, hp, hdel, hinv, hitem, hlog, hfin⟩ := observeDelivered_checked hobs
  apply Triple.of_ok hfin; vcgen; subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, by assumption, by assumption, hdec, rfl, rfl, rfl, hdel, hinv, rfl, hlog,
    by assumption, rfl, ManagedObservation.observed (by assumption)⟩

/-- The ordinary observer still needs its original comparison. A replacement
needs the original enrollment, the precise next winner and a delivered ticket. -/
public def Associated (r : Reader) (trigger : Scheduled.Trigger) (p : Producer)
    (item : SelectedIntent) (call : Call) (s t : World) : Prop :=
  let e := r.link.evaluator
  let c := e.config
  ∃ pending original u view v winner,
    Scheduled.proposalAt r.link trigger r.authority r.claimant s = .ok (pending, original) u ∧
    ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits pending .ordinary u = .ok view v ∧
    view.winner = some winner ∧
    ((winner.row.assignment = 0 ∧ ∃ grant work,
        ScheduledObservation.Associated r trigger grant item call v t ∧
        grant.work = .ok work ∧
        p = ⟨grant.authority, grant.call.operation, grant.assignment, work.attempt, work.source⟩) ∨
      (winner.row.assignment = 1 ∧ view.receipt = some (.recorded (.granted 0)) ∧
        ∃ w, PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary pending v =
          .ok (some original) w ∧
          Delivered r trigger ⟨pending, 0, r.authority.val⟩ winner.row.call p item call w t))

private theorem initial_checked {r trigger p item call s t}
    (ok : initial r trigger s = .ok (some (p, some (item, call))) t) :
    ∃ grant work,
      ScheduledObservation.Associated r trigger grant item call s t ∧
      grant.work = .ok work ∧
      p = ⟨grant.authority, grant.call.operation, grant.assignment, work.attempt, work.source⟩ := by
  unfold initial at ok; apply Triple.of_OptionT_some ok; vcgen
  simp only [OptionT.lift_some_iff, IO.ofExcept_ok_iff] at *
  obtain ⟨hwork, rfl⟩ := (by assumption : _ = Except.ok _ ∧ _); subst_vars; dsimp only [OptionT.mk, OptionT.run] at *
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (p, some _))
  exact ⟨_, _, ScheduledObservation.inspected (by assumption), hwork, rfl⟩

/-- A displayed or issued child comes from one of the two checked histories. -/
public theorem inspected {r trigger p item call s t}
    (ok : inspect r trigger s = .ok (some (p, some (item, call))) t) :
    Associated r trigger p item call s t := by
  unfold inspect at ok; apply Triple.of_OptionT_some ok; vcgen
  all_goals simp only [OptionT.lift_some_iff, OptionT.pure_some_iff, EIO.throw_eq] at *
  all_goals try (exfalso; grind)
  all_goals
    obtain ⟨hwin, rfl⟩ := (by assumption : _ = some _ ∧ _); subst_vars; dsimp only [OptionT.mk, OptionT.run] at *
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (p, some _))
  · obtain ⟨grant, work, hassoc, hwork, hp⟩ := initial_checked (by assumption)
    exact ⟨_, _, _, _, _, _, by assumption, by assumption, hwin, .inl ⟨by assumption, grant, work, hassoc, hwork, hp⟩⟩
  · refine ⟨_, _, _, _, _, _, by assumption, by assumption, hwin, .inr ⟨by grind, by grind, _, ?_, fromTicket_checked (by assumption)⟩⟩; grind

end Ordinary

section Group

private theorem preserved {l link : GroupLink} {s t : World}
    (ok : verifiedGroup l s = .ok link t) :
    link.rule = l.rule ∧ link.route = l.route ∧ link.destination.config = l.destination.config := by
  apply Triple.of_ok ok; unfold verifiedGroup ManagedWarm.boundGroup; vcgen <;> grind

private theorem exactTrigger {e scope token placement trigger} {s t : World}
    (ok : Reconcile.triggerAt e scope token placement s = .ok trigger t) :
    trigger.scope = scope ∧ trigger.token = token := by
  apply Triple.of_ok ok; unfold Reconcile.triggerAt; vcgen <;> grind

/-- The original enrollment, replacement winner and immutable delivery
refer to the same trigger. The physical producer comes from the successor.
The destination observation checks every index under the original rule. -/
public def GroupAssociated (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original target : JournalAuthority.Id)
    (p : Producer) (item : SelectedIntent) (key : Key) (s t : World) : Prop :=
  ∃ link a trigger b call expected c view u winner v bytes x d y z decision,
    let e := link.evaluator
    let g : Grant := ⟨call, 0, original.val⟩
    verifiedGroup l s = .ok link a ∧ link.rule = l.rule ∧ link.route = l.route ∧
    link.destination.config = l.destination.config ∧
    Reconcile.triggerAt e scope token placement a = .ok trigger b ∧
    trigger.scope = scope ∧ trigger.token = token ∧
    Scheduled.proposalAt link trigger original placement.claimant b = .ok (call, expected) c ∧
    ResourceReservedPostgres.Decision.read (reader link) e.config.pin e.config.pool e.config.limits
      call .ordinary c = .ok view u ∧
    view.winner = some winner ∧ winner.row.assignment = 1 ∧
    view.receipt = some (.recorded (.granted 0)) ∧
    PostgresAdmission.Identity.observeEnrollment e.source e.writer e.config .ordinary call u =
      .ok (some expected) v ∧
    groupTicket link trigger original target g winner.row.call v = .ok (some bytes) x ∧
    Selection.decode link render trigger g bytes = .ok d ∧
    d.receipt.original = g ∧ d.target = target ∧ d.receipt.successor = winner.row.call ∧
    p = ⟨target.val, winner.row.call.operation, 1, d.suffix.attempt, d.suffix.source⟩ ∧
    deliveredUsing (reader link) link d bytes x = .ok (some key.request) y ∧
    Selection.inventory link d y = .ok (some key) z ∧
    item = d.selection.registered ∧ item.origin.attempt = trigger.run.attempt ∧
    ManagedObservation.Observed (link.destination.writer · true) link.destination.config
      link.route.history link.route.scope link.rule item key decision z t

/-- A returned child cannot use a predecessor grant as its producer or
a singleton enrollment as evidence of the complete group. -/
public theorem inspectedGroup {l render scope token placement original target p item key s t}
    (ok : inspectGroup l render scope token placement original target s = .ok (some (p, some (item, key))) t) :
    GroupAssociated l render scope token placement original target p item key s t := by
  unfold inspectGroup at ok; apply Triple.of_OptionT_some ok; vcgen
  all_goals simp only [OptionT.lift_some_iff, EIO.throw_eq] at *
  all_goals try (exfalso; grind)
  dsimp only [OptionT.mk, OptionT.run] at *; subst_vars
  obtain ⟨rfl, h1⟩ := Prod.mk.inj (by assumption : (_, _) = (_, some _))
  have hobs := (by assumption : observeDelivered _ _ _ _ _ _ _ _ _ _ = EST.Out.ok (_, _) _); rw [h1] at hobs
  obtain ⟨d, c, key', e, hdec, horig, hsucc, htarget, _, hdel, hinv, _, hlog, hfin⟩ := observeDelivered_checked hobs
  obtain ⟨hw1, hrcp, rfl⟩ := (by assumption : _ ∧ _ ∧ _ = some _)
  obtain ⟨rule, fleet, config⟩ := preserved (by assumption); obtain ⟨_, _⟩ := exactTrigger (by assumption)
  apply Triple.of_ok hfin; vcgen; subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, by assumption, rule, fleet, config, by assumption, rfl, rfl,
    by assumption, by assumption, by assumption, hw1, hrcp, by assumption, by assumption, hdec, horig,
    htarget _ rfl, hsucc, by rw [htarget _ rfl], hdel, hinv, rfl, hlog, ManagedObservation.observedGroup (by assumption)⟩

/-- An unpinned grouped observation establishes either the assignment-zero
grouped selection or an assignment-one delivered successor association whose
replacement authority is pinned by the winning replacement grant descriptor. -/
public def AnyGroupAssociated (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id)
    (p : Producer) (item : SelectedIntent) (key : Key) (s t : World) : Prop :=
  ∃ link a trigger b call expected c view v winner,
    let e := link.evaluator
    verifiedGroup l s = .ok link a ∧
    Reconcile.triggerAt e scope token placement a = .ok trigger b ∧
    Scheduled.proposalAt link trigger original placement.claimant b = .ok (call, expected) c ∧
    ResourceReservedPostgres.Decision.read (reader link) e.config.pin e.config.pool e.config.limits
      call .ordinary c = .ok view v ∧
    view.winner = some winner ∧
    ((winner.row.assignment = 0 ∧ ∃ g work,
        ScheduledObservation.GroupSelection l render scope token placement original g item key v t ∧
        g.work = .ok work ∧
        p = ⟨g.authority, g.call.operation, g.assignment, work.attempt, work.source⟩) ∨
     (winner.row.assignment = 1 ∧ ∃ work target,
        NamedCapacity.interpret winner.row.call.request.descriptor = .ok work ∧
        JournalAuthority.parse work.authority = .ok target ∧
        GroupAssociated l render scope token placement original target p item key v t))

/-- Every unpinned grouped child authenticates either the original assignment-zero
group or a delivered assignment-one replacement under its granted authority. -/
public theorem inspectedAnyGroup {l render scope token placement original p item key s t}
    (ok : inspectAnyGroup l render scope token placement original s = .ok (some (p, some (item, key))) t) :
    AnyGroupAssociated l render scope token placement original p item key s t := by
  unfold inspectAnyGroup at ok; apply Triple.of_OptionT_some ok; vcgen
  all_goals simp only [OptionT.lift_some_iff, OptionT.pure_some_iff, IO.ofExcept_ok_iff, EIO.throw_eq] at *
  all_goals try (exfalso; grind)
  all_goals
    obtain ⟨hwin, rfl⟩ := (by assumption : _ = some _ ∧ _)
    obtain ⟨hwork, rfl⟩ := (by assumption : _ = Except.ok _ ∧ _)
  · subst_vars; dsimp only [OptionT.mk, OptionT.run] at *
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (p, some _))
    exact ⟨_, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, hwin,
      .inl ⟨by assumption, _, _, ScheduledObservation.inspectedGroup (by assumption), hwork, rfl⟩⟩
  · obtain ⟨htarg, rfl⟩ := (by assumption : JournalAuthority.parse _ = Except.ok _ ∧ _)
    subst_vars; dsimp only [OptionT.mk, OptionT.run] at *
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (p, some _))
    exact ⟨_, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, hwin,
      .inr ⟨by assumption, _, _, hwork, htarg, inspectedGroup (by assumption)⟩⟩

/-- Either authenticated grouped producer establishes the same complete
destination observation over the installed placement alternatives. -/
public theorem inspectedAnyGroup_observed {l render scope token placement original p item key s t}
    (ok : inspectAnyGroup l render scope token placement original s = .ok (some (p, some (item, key))) t) :
    ∃ link : GroupLink, ∃ z decision,
      link.destination.config = l.destination.config ∧
      link.route = l.route ∧ link.rule = l.rule ∧
      ManagedObservation.Observed (link.destination.writer · true) link.destination.config
        link.route.history link.route.scope link.rule item key decision z t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, branch⟩ := inspectedAnyGroup ok
  rcases branch with ⟨_, g, work, gs, _, _⟩ | ⟨_, work, target, _, _, ga⟩
  · rcases gs with ⟨_, _, link, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, config, route, rule, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, observed⟩
    exact ⟨link, _, _, config, route, rule, observed⟩
  · rcases ga with ⟨link, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rule, route, config, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, observed⟩
    exact ⟨link, _, _, config, route, rule, observed⟩

/-- A winning grant with assignment strictly beyond zero or one after
verifying the grouped link, trigger and enrolled proposal. -/
public def HigherAssignment (l : GroupLink) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id)
    (s t : World) : Prop :=
  ∃ link a trigger b call expected c view winner,
    verifiedGroup l s = .ok link a ∧
    Reconcile.triggerAt link.evaluator scope token placement a = .ok trigger b ∧
    Scheduled.proposalAt link trigger original placement.claimant b = .ok (call, expected) c ∧
    ResourceReservedPostgres.Decision.read (reader link) link.evaluator.config.pin
      link.evaluator.config.pool link.evaluator.config.limits call .ordinary c = .ok view t ∧
    view.winner = some winner ∧
    winner.row.assignment ≠ 0 ∧ winner.row.assignment ≠ 1

/-- Any assignment other than zero or one fails closed before inspecting
the replacement or original report history. -/
public theorem inspectAnyGroup_rejects_higher_assignment
    {l render scope token placement original s t}
    (higher : HigherAssignment l scope token placement original s t) :
    inspectAnyGroup l render scope token placement original s =
      .error (IO.userError "unconfirmed grouped evaluator grant") t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, verified, found, proposed, seen, win, ne0, ne1⟩ := higher
  unfold inspectAnyGroup
  simp only [OptionT.run_bind, OptionT.run_lift, OptionT.run_mk, Option.elimM, Option.elim, bind_assoc, pure_bind]
  rw [EIO.bind_of_ok _ verified, EIO.bind_of_ok _ found, EIO.bind_of_ok _ proposed, EIO.bind_of_ok _ seen, win]
  dsimp only; simp only [ne0, ne1, ↓reduceIte]; rw [OptionT.run_lift, EIO.bind_throw_eq]

end Group
end Observation

section Poll

/-- A positive grouped selection uses exactly the supplied call, with
a fresh comparison and the installed group checks at the original intent. -/
public theorem selectedGroup {l render} {id : JournalAuthority.Id} {route : Protected ε id}
    {d : Discovery} {s t : World} (ok : selectGroup l render route d s = .ok true t) :
    d.active ∧ Selection.AcceptedGroup l render d.intent route ⟨d.receipt.successor, 1⟩ s t := by
  apply Triple.of_ok ok; unfold selectGroup; vcgen <;> [assumption; exact Selection.acceptedGroup (by grind)]

/-- The outcome records exactly one branch after discovery. In particular,
a failed repair cannot select an ordinary or fresh dispatch fallback. -/
public def Routed (c : Roster.Config) (render : Render) (original : JournalAuthority.Id)
    {id : JournalAuthority.Id} (route : Protected ε id) (token : ByteArray)
    (result : Poll) (s t : World) : Prop :=
  ∃ repair, c.successor = some (id, repair) ∧ route.claimant = c.placement.claimant ∧
    match result with
    | .ordinary => discover c.link c.scope c.placement original id token s = .ok none t
    | other => ∃ d a b,
        discover c.link c.scope c.placement original id token s = .ok (some d) a ∧
        match other with
        | .repaired => repair = true ∧ ticket c.link repair d.receipt a = .ok true b ∧
            ∃ item, Selection.repair c.link render d.intent id route.claimant b = .ok item t
        | .inactive => ticket c.link repair d.receipt a = .ok false b ∧ d.active = false ∧ b = t
        | .visited v => ticket c.link repair d.receipt a = .ok false b ∧ d.active = true ∧
            visitScheduled c.link c.scope c.placement original route d.request b = .ok v t
        | .ordinary => False

/-- Successful polling witnesses the exact policy, discovery and action. -/
public theorem routed {c render original} {id : JournalAuthority.Id}
    {route : Protected ε id} {token result s t}
    (ok : poll c render original route token s = .ok result t) :
    Routed c render original route token result s t := by
  unfold poll at ok; cases enabled : c.successor <;> simp only [enabled] at ok
  · exact False.elim (EIO.throw_ok_absurd ok)
  rename_i pair; rcases pair with ⟨target, repair⟩
  by_cases hguard : target = id ∧ route.claimant = c.placement.claimant
  · simp only [hguard] at ok; rcases hguard with ⟨rfl, hclaim⟩
    have hres := NamedEvaluationMaterialization.Successor.pollM_ok ok
    cases result with
    | ordinary => exact ⟨repair, enabled, hclaim, hres⟩
    | repaired =>
      obtain ⟨d, a, b, hdisc, htick, hrep⟩ := hres; obtain ⟨item, hitem⟩ := EIO.discard_ok hrep
      have htrue : repair = true := by cases repair <;> [exact False.elim (by apply Triple.of_ok htick; unfold ticket; vcgen); rfl]
      rw [← hclaim] at hitem; exact ⟨repair, enabled, hclaim, d, a, b, hdisc, htrue, htick, item, hitem⟩
    | inactive => obtain ⟨d, a, hdisc, htick, hact⟩ := hres; exact ⟨repair, enabled, hclaim, d, a, t, hdisc, htick, hact, rfl⟩
    | visited v => obtain ⟨d, a, b, hdisc, htick, hact, hvis⟩ := hres; exact ⟨repair, enabled, hclaim, d, a, b, hdisc, htick, hact, hvis⟩
  · simp only [hguard, ↓reduceIte] at ok; exact False.elim (EIO.throw_bind_ok_absurd ok)

end Poll

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
