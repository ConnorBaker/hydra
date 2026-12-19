module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
public import HydraQueue.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraCompletionPostgres.ResourceReserved
public import HydraEvaluation.IetsJournal.Reader
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Group
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Visit

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint

open RealizationHandoff (SelectedIntent)

open ManagedWarm (Link GroupLink Transfer)

open Lean (toJson fromJson? Json)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

local notation "Token" => ST.Internal.Void IO.RealWorld

private def AcceptedUsing (l : Transfer grouped) (validate : SelectedIntent → IO α)
    (render : Render) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (row : Row l i route.claimant) (s t : Token) : Prop :=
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
    {route : Protected ε id} {row : Row l i route.claimant} {s t : Token}
    (ok : acceptUsing l validate render i route row s = .ok true t) :
    AcceptedUsing l validate render i route row s t := by
  apply Triple.of_ok ok
  unfold acceptUsing
  vcgen
  subst_vars
  obtain ⟨assignment, winner, _⟩ := matched (by assumption)
  obtain ⟨parent, _, _, _, citation⟩ := (SuccessorSelection.registered_iff (by assumption)).mp rfl
  refine ⟨assignment, _, _, _, _, _, _, _, _, _, by assumption, winner, by assumption,
    by assumption, parent, citation, by assumption, ?_, by assumption, rfl⟩
  grind

/-- Each accepted selection follows the recorded assignment-one Start and a
fresh successor suffix read. The protected writer receives that same proposal
with its unchanged citation under the original parent. -/
public def Accepted (l : Link) (render : Render) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (row : Row l i route.claimant) (s t : Token) : Prop :=
  AcceptedUsing l (Early.validateOffer l.destination.config l.rule) render i route row s t

/-- A successful singleton acceptance witnesses those ordered checks. -/
public theorem accepted {l : Link} {render : Render} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {s t : Token}
    (ok : accept l render i route row s = .ok true t) :
    Accepted l render i route row s t := acceptedUsing ok

/-- The same prefix, suffix, attribution and commit checks run against
the installed group with all ordered placements validated. -/
public def AcceptedGroup (l : GroupLink) (render : Render) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (row : Row l i route.claimant) (s t : Token) : Prop :=
    ∃ link a, verifiedGroup l s = .ok link a ∧
      AcceptedUsing link (ManagedWarm.validateGroup link) render i route ⟨row.call, row.assignment⟩ a t

/-- The actual successful grouped acceptance has this trace. -/
public theorem acceptedGroup {l : GroupLink} {render : Render} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {s t : Token}
    (ok : acceptGroup l render i route row s = .ok true t) :
    AcceptedGroup l render i route row s t := by
  apply Triple.of_ok ok
  unfold acceptGroup
  vcgen
  subst_vars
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
  unfold decode at ok
  dsimp only [Bind.bind, Except.bind] at ok
  repeat' first | split at ok | contradiction
  rename_i valid
  cases ok
  exact ⟨rfl, rfl, by assumption, valid.2.symm, valid.1⟩

/-- Ordered recovery of this exact accepted proposal. A completed delivery
has only an inventory read and the retained enrollment check after readback.
A pending delivery may issue the exact registration and enrollment again. -/
public def Repaired (l : Link) (render : Render) (i : Intent) (id : JournalAuthority.Id)
    (claimant : UInt64) (item : SelectedIntent) (child : Call) (s t : Token) : Prop :=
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
  apply Triple.of_ok ok
  unfold repair repairUsing single Delivery.Repair.repairM
  vcgen
  all_goals try (exfalso; grind)
  all_goals subst_vars
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (_, _))
    obtain ⟨hsucc, hfront, htarget⟩ := (by assumption : _ ∧ _ ∧ _ = id)
    obtain ⟨work, hcand⟩ : ∃ w, candidate i g id = .ok (w, call) := ⟨_, by assumption⟩
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      by with_reducible assumption, by with_reducible assumption, by with_reducible assumption,
      by with_reducible assumption, by with_reducible assumption, by with_reducible assumption,
      htarget, hfront, ⟨work, by rw [hsucc]; exact hcand⟩, rfl,
      by with_reducible assumption, by with_reducible assumption, by with_reducible assumption, rfl,
      by with_reducible assumption, .inr ⟨by grind, ?_⟩⟩
    dsimp only [child, ManagedWarm.proposal]
    grind
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (_, _))
    obtain ⟨hsucc, hfront, htarget⟩ := (by assumption : _ ∧ _ ∧ _ = id)
    obtain ⟨work, hcand⟩ : ∃ w, candidate i g id = .ok (w, call) := ⟨_, by assumption⟩
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      by with_reducible assumption, by with_reducible assumption, by with_reducible assumption,
      by with_reducible assumption, by with_reducible assumption, by with_reducible assumption,
      htarget, hfront, ⟨work, by rw [hsucc]; exact hcand⟩, rfl,
      by with_reducible assumption, by with_reducible assumption, by with_reducible assumption, rfl,
      by with_reducible assumption, .inl ⟨?_, ?_, rfl, rfl⟩⟩
    · dsimp only [child, ManagedWarm.proposal]
      grind
    · exact rfl

/-- The ticket and both producer identities are checked before the first
child effect. Pending delivery confirms and enrolls the original logical
child. Completed delivery rechecks the entire protected enrollment. -/
public def RepairedGroup (l : GroupLink) (render : Render) (i : Intent) (id : JournalAuthority.Id)
    (claimant : UInt64) (item : SelectedIntent) (key : Key) (s t : Token) : Prop :=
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
  apply Triple.of_ok ok
  unfold repairGroup repairUsing group Delivery.Repair.repairM
  vcgen
  all_goals try (exfalso; grind)
  all_goals subst_vars
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (_, _))
    obtain ⟨hsucc, hfront, htarget⟩ := (by assumption : _ ∧ _ ∧ _ = id)
    obtain ⟨work, hcand⟩ : ∃ w, candidate i g id = .ok (w, call) := ⟨_, by assumption⟩
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      by with_reducible assumption, by with_reducible assumption, by with_reducible assumption,
      by with_reducible assumption, by with_reducible assumption,
      htarget, hfront, ⟨work, by rw [hsucc]; exact hcand⟩, rfl,
      by with_reducible assumption, by with_reducible assumption, by with_reducible assumption,
      NamedRealizationConsumer.Postgres.ManagedObservation.observedGroup (by with_reducible assumption),
      .inr ⟨by grind, _, _, _, by with_reducible assumption, ?_,
        PostgresAdmission.Enrollment.retainedGroup (by with_reducible assumption), ?_⟩⟩
    · grind
    · grind
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (_, _))
    obtain ⟨hsucc, hfront, htarget⟩ := (by assumption : _ ∧ _ ∧ _ = id)
    obtain ⟨work, hcand⟩ : ∃ w, candidate i g id = .ok (w, call) := ⟨_, by assumption⟩
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      by with_reducible assumption, by with_reducible assumption, by with_reducible assumption,
      by with_reducible assumption, by with_reducible assumption,
      htarget, hfront, ⟨work, by rw [hsucc]; exact hcand⟩, rfl,
      by with_reducible assumption, by with_reducible assumption, by with_reducible assumption,
      NamedRealizationConsumer.Postgres.ManagedObservation.observedGroup (by with_reducible assumption),
      .inl ⟨?_, rfl, rfl, rfl⟩⟩
    grind

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection
