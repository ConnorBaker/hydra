module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
public import HydraQueue.NamedEvaluationMaterialization.Successor.Selection
public import HydraEvaluation.IetsJournal.Reader
public import HydraFoundationProof.WP
public import HydraQueueLaws.NamedEvaluationMaterialization.Successor.Reconciliation
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
import all HydraCompletionPostgres.ResourceReserved
import all HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion
open Std.Do Hydra.WP

set_option experimental.vcgen true

namespace Selection
section Selection
open DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open ManagedWarm (Link GroupLink Transfer)
open Lean (toJson fromJson? Json)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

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

/-- A successful acceptance witnesses those ordered checks. -/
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
  apply Triple.of_ok ok; unfold repair repairUsing single Delivery.Repair.repairM; vcgen
  all_goals try (exfalso; grind)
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
end Selection

namespace Observation
section Ordinary
open DurableQueue Checkpoint ScheduledObservation
open RealizationHandoff (SelectedIntent)
open NamedRealizationConsumer.Postgres

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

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
  apply Triple.of_ok ok; unfold observeDelivered; vcgen
  all_goals try (exfalso; grind)
  obtain ⟨rfl, h1⟩ := Prod.mk.inj (by assumption : (_, _) = (p, _))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
  subst_vars
  obtain ⟨original, _, _, logical, _⟩ := Selection.decoded (by assumption : Selection.decode _ _ _ _ _ = .ok _)
  simp only [Option.all_eq_true, decide_eq_true_eq] at *
  refine ⟨_, _, _, _, by assumption, original, by grind, ?_, rfl, by assumption, by assumption, rfl, logical, by assumption⟩
  intro target ht; subst ht; grind

private theorem fromTicket_checked {r trigger g winner p item call s t}
    (ok : fromTicket r trigger g winner s = .ok (some (p, some (item, call))) t) :
    Delivered r trigger g winner p item call s t := by
  unfold fromTicket at ok
  apply Triple.of_OptionT_some ok
  vcgen
  simp only [OptionT.lift_some_iff] at *
  dsimp only [OptionT.mk, OptionT.run] at *
  subst_vars
  obtain ⟨rfl, h1⟩ := Prod.mk.inj (by assumption : (_, _) = (_, some _))
  have hobs := (by assumption : observeDelivered _ _ _ _ _ _ _ _ _ _ = EST.Out.ok (_, _) _)
  rw [h1] at hobs
  obtain ⟨d, c, key, e, hdec, horig, hsucc, _, hp, hdel, hinv, hitem, hlog, hfin⟩ :=
    observeDelivered_checked hobs
  apply Triple.of_ok hfin; vcgen; subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, by assumption, by assumption, hdec, rfl, rfl, rfl,
    hdel, hinv, rfl, hlog, by assumption, rfl, ManagedObservation.observed (by assumption)⟩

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
  unfold initial at ok
  apply Triple.of_OptionT_some ok
  vcgen
  simp only [OptionT.lift_some_iff, IO.ofExcept_ok_iff] at *
  obtain ⟨hwork, rfl⟩ := (by assumption : _ = Except.ok _ ∧ _)
  subst_vars
  dsimp only [OptionT.mk, OptionT.run] at *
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
    obtain ⟨hwin, rfl⟩ := (by assumption : _ = some _ ∧ _)
    subst_vars; dsimp only [OptionT.mk, OptionT.run] at *
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (p, some _))
  · obtain ⟨grant, work, hassoc, hwork, hp⟩ := initial_checked (by assumption)
    exact ⟨_, _, _, _, _, _, by assumption, by assumption, hwin, .inl ⟨by assumption, grant, work, hassoc, hwork, hp⟩⟩
  · refine ⟨_, _, _, _, _, _, by assumption, by assumption, hwin,
      .inr ⟨by grind, by grind, _, ?_, fromTicket_checked (by assumption)⟩⟩
    grind


end Ordinary

section Group
open DurableQueue Checkpoint
open RealizationHandoff (SelectedIntent)
open NamedRealizationConsumer.Postgres RemoteEvaluationWork
open ManagedWarm (GroupLink)

-- Early.ledger takes a roster lock for admissions, even for a query.
-- Use the same identity guard as the ordinary read-only observer.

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
  obtain ⟨d, c, key', e, hdec, horig, hsucc, htarget, hp, hdel, hinv, hitem, hlog, hfin⟩ := observeDelivered_checked hobs
  obtain ⟨hw1, hrcp, rfl⟩ := (by assumption : _ ∧ _ ∧ _ = some _)
  obtain ⟨rule, fleet, config⟩ := preserved (by assumption)
  obtain ⟨jobset, request⟩ := exactTrigger (by assumption)
  apply Triple.of_ok hfin; vcgen; subst_vars
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    by assumption, rule, fleet, config, by assumption, rfl, rfl, by assumption,
    by assumption, by assumption, hw1, hrcp, by assumption, by assumption, hdec,
    horig, htarget _ rfl, hsucc, by rw [htarget _ rfl], hdel, hinv, rfl, hlog,
    ManagedObservation.observedGroup (by assumption)⟩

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
    exact ⟨_, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
      by assumption, hwin, .inl ⟨by assumption, _, _, ScheduledObservation.inspectedGroup (by assumption), hwork, rfl⟩⟩
  · obtain ⟨htarg, rfl⟩ := (by assumption : JournalAuthority.parse _ = Except.ok _ ∧ _)
    subst_vars; dsimp only [OptionT.mk, OptionT.run] at *
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (p, some _))
    exact ⟨_, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
      by assumption, hwin, .inr ⟨by assumption, _, _, hwork, htarg, inspectedGroup (by assumption)⟩⟩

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
open RemoteEvaluationWork

/-- A positive grouped selection uses exactly the supplied call, with
a fresh comparison and the installed group checks at the original intent. -/
public theorem selectedGroup {l render} {id : JournalAuthority.Id} {route : Protected ε id}
    {d : Discovery} {s t : World} (ok : selectGroup l render route d s = .ok true t) :
    d.active ∧ Selection.AcceptedGroup l render d.intent route ⟨d.receipt.successor, 1⟩ s t := by
  apply Triple.of_ok ok
  unfold selectGroup
  vcgen
  · assumption
  · exact Selection.acceptedGroup (by grind)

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
      have htrue : repair = true := by
        cases repair <;> [exact False.elim (by apply Triple.of_ok htick; unfold ticket; vcgen); rfl]
      rw [← hclaim] at hitem; exact ⟨repair, enabled, hclaim, d, a, b, hdisc, htrue, htick, item, hitem⟩
    | inactive => obtain ⟨d, a, hdisc, htick, hact⟩ := hres; exact ⟨repair, enabled, hclaim, d, a, t, hdisc, htick, hact, rfl⟩
    | visited v => obtain ⟨d, a, b, hdisc, htick, hact, hvis⟩ := hres; exact ⟨repair, enabled, hclaim, d, a, b, hdisc, htick, hact, hvis⟩
  · simp only [hguard, ↓reduceIte] at ok; exact False.elim (EIO.throw_bind_ok_absurd ok)


end Poll

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
