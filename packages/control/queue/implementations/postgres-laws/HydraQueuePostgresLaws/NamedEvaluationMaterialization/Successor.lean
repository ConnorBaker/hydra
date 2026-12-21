module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.AutoRoute
public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraEvaluationApi.Remote.RecoveryPrefix
public import HydraEvaluation.IetsJournal.Reader
public import HydraFoundationProof.WP
public import HydraQueueLaws.NamedEvaluationMaterialization.Successor.Reconciliation
public import HydraQueuePostgresLaws.NamedEvaluationConsumer
public import HydraQueuePostgresLaws.NamedEvaluationConsumer.Retry
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile
import all HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionApi.AuthorizedCompletion
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledVisit
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.AutoRoute

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork
open ManagedWarm (Transfer)
open Std.Do Hydra.WP

set_option experimental.vcgen true

section Base
open Checkpoint

local notation "Tx" => Hydra.Sql.Postgres.Transaction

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
    split at proposed
    case h_1 => contradiction
    rename_i actual created
    split at proposed
    case isFalse => contradiction
    rename_i valid; simp only [Bool.and_eq_true, bne_iff_ne] at valid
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


end Base

section Visit
open DurableQueue

/-- The port used for Start can return only the exact charged dispatch
and only after observing that dispatch on the actual reopened store. -/
public theorem dispatched {store : ResourceReservation.Store} {call key d} {s t : World}
    (seen : (restricted store call).authority.dispatch key s = .ok (some d) t) :
    key = call.key ∧ d = expected call ∧ store.authority.dispatch key s = .ok (some d) t := by
  apply Triple.of_ok seen
  simp only [restricted]
  split <;> vcgen <;> grind

-- Never call reserve here. A held row is a hint and cannot authorize
-- allocating an absent transfer or consuming a different journal.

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
    obtain ⟨hcand, hs1⟩ := Hydra.WP.OptionT.ofExcept_IO_some_ok (by assumption :
      OptionT.run (IO.ofExcept (do let a ← candidate i receipt.original id; pure (some a))) _ =
        .ok (some (decoded, receipt.successor)) _)
    obtain ⟨hdec, hs2⟩ := Hydra.WP.OptionT.ofExcept_IO_some_ok (by assumption :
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
  apply Triple.of_ok ok
  unfold checkedTrigger
  cases grouped <;>
    simp only [Reconcile.checkedTrigger, Reconcile.groupTrigger, Reconcile.triggerAt] <;>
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
  apply Triple.of_ok ok; unfold visitScheduled; vcgen
  all_goals try (exfalso; grind)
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
  unfold discover at ok
  apply Triple.of_OptionT_some ok
  vcgen
  all_goals simp only [OptionT.lift_some_iff, IO.ofExcept_ok_iff, EIO.throw_eq] at *
  all_goals try (exfalso; grind)
  obtain ⟨hwork, rfl⟩ := (by assumption : NamedCapacity.interpret _ = .ok _ ∧ _)
  obtain ⟨hcand, rfl⟩ := (by assumption : candidate _ _ _ = .ok _ ∧ _)
  subst_vars
  dsimp only [OptionT.mk, OptionT.run] at *
  obtain ⟨hcall, hprod, hdesc⟩ := (by assumption : _ ∧ _ ∧ _)
  clear ok
  obtain ⟨scopeEq, tokenEq⟩ :=
    Registered.exact (r := ⟨token, 0, 0, 0, 0, 0, 0, token⟩) (by assumption)
  refine ⟨_, _, _, _, _, _, _,
    (by unfold Registered; rw [Discovery.request, tokenEq]; dsimp only; with_reducible assumption),
    scopeEq, tokenEq, rfl,
    (by rw [hcall]; dsimp only; with_reducible assumption),
    (by rw [hcall, hdesc]; dsimp only; with_reducible assumption),
    (by rw [hdesc, hprod]; dsimp only; with_reducible assumption),
    (by rw [hprod]), (by rw [hprod]),
    (by dsimp only; with_reducible assumption), (by dsimp only; with_reducible assumption),
    (by dsimp only; with_reducible assumption), (by dsimp only; with_reducible assumption),
    (by dsimp only; with_reducible assumption), (by dsimp only; with_reducible assumption)⟩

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
  refine ⟨same, ?_, ?_, ?_, attempt, operation⟩
  · simp only [Discovery.request, key]
  · simp only [Discovery.request, key]
  · rw [← prior]
    rfl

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
  rw [active.1] at assignment
  change some 1 = some winner.row.assignment at assignment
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
  unfold resumeGroup at ok
  apply Triple.of_OptionT_some ok
  vcgen
  all_goals try simp only [OptionT.lift_some_iff] at *
  all_goals try (exfalso; grind)
  subst_vars
  dsimp only [OptionT.mk, OptionT.run] at *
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
  apply Triple.of_ok ok
  unfold reserveInFlight
  vcgen
  all_goals try (exfalso; grind)
  subst_vars
  obtain rfl := Outcome.reserved.inj (by assumption : Outcome.reserved _ = Outcome.reserved _)
  obtain ⟨trigger, prior, a, b, hreg, hscope, htok, hprop, _, _, _, hkey, hop, hrv, hqual⟩ :=
    scheduled_reserved (by assumption)
  refine ⟨_, _, trigger, prior, a, b, rfl, by assumption, hreg, hscope, htok, hprop, hkey, hop, hrv, hqual⟩


end AutoRoute
end AutoRoute

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
