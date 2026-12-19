module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Group
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueuePostgresLaws.Runtime.NamedEvaluationMaterialization.Group.Observation
import all HydraQueuePostgresLaws.Runtime.NamedEvaluationMaterialization.Group.Observation

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation

open Hydra.Evaluator Hydra.Completion DurableQueue Checkpoint

open RealizationHandoff (SelectedIntent)

open NamedRealizationConsumer.Postgres RemoteEvaluationWork

open ManagedWarm (GroupLink)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

-- Early.ledger takes a roster lock for admissions, even for a query.
-- Use the same identity guard as the ordinary read-only observer.

private theorem preserved {l link : GroupLink} {s t : Token}
    (ok : verifiedGroup l s = .ok link t) :
    link.rule = l.rule ∧ link.route = l.route ∧ link.destination.config = l.destination.config := by
  apply Triple.of_ok ok
  unfold verifiedGroup ManagedWarm.boundGroup
  vcgen <;> grind

private theorem exactTrigger {e scope token placement trigger} {s t : Token}
    (ok : Reconcile.triggerAt e scope token placement s = .ok trigger t) :
    trigger.scope = scope ∧ trigger.token = token := by
  apply Triple.of_ok ok
  unfold Reconcile.triggerAt
  vcgen <;> grind

/-- The original enrollment, replacement winner and immutable delivery
refer to the same trigger. The physical producer comes from the successor.
The destination observation checks every index under the original rule. -/
public def GroupAssociated (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original target : JournalAuthority.Id)
    (p : Producer) (item : SelectedIntent) (key : Key) (s t : Token) : Prop :=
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
  unfold inspectGroup at ok
  apply Triple.of_OptionT_some ok
  vcgen
  all_goals simp only [OptionT.lift_some_iff, IO.ofExcept_ok_iff, EIO.throw_eq] at *
  all_goals try (exfalso; grind)
  obtain ⟨hdec, rfl⟩ := (by assumption : Selection.decode _ _ _ _ _ = .ok _ ∧ _)
  subst_vars
  dsimp only [OptionT.mk, OptionT.run] at *
  obtain ⟨hp, hchild⟩ := Prod.mk.inj (by assumption : (p, some _) = (_, some _))
  obtain ⟨hitem, hkey⟩ := Prod.mk.inj (Option.some.inj hchild)
  rw [← hp, ← hitem, ← hkey]
  obtain ⟨hw1, hrcp, rfl⟩ := (by assumption : _ ∧ _ ∧ _ = some _)
  obtain ⟨htarget, hsucc⟩ := (by assumption : _ = target ∧ _ = _)
  obtain ⟨rule, fleet, config⟩ := preserved (by assumption)
  obtain ⟨jobset, request⟩ := exactTrigger (by assumption)
  obtain ⟨old, _, _, logical, _⟩ := Selection.decoded hdec
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    by assumption, rule, fleet, config, by assumption, jobset, request, by assumption,
    by assumption, by assumption, hw1, hrcp, by assumption, by assumption, hdec,
    old, htarget, hsucc, rfl, by assumption, by assumption, rfl, logical,
    ManagedObservation.observedGroup (by assumption)⟩

/-- An unpinned grouped observation establishes either the assignment-zero
grouped selection or an assignment-one delivered successor association whose
replacement authority is pinned by the winning replacement grant descriptor. -/
public def AnyGroupAssociated (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id)
    (p : Producer) (item : SelectedIntent) (key : Key) (s t : Token) : Prop :=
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
  unfold inspectAnyGroup at ok
  apply Triple.of_OptionT_some ok
  vcgen
  all_goals simp only [OptionT.lift_some_iff, OptionT.pure_some_iff, IO.ofExcept_ok_iff, EIO.throw_eq] at *
  all_goals try (exfalso; grind)
  · obtain ⟨hwin, rfl⟩ := (by assumption : _ = some _ ∧ _)
    obtain ⟨hwork, rfl⟩ := (by assumption : _ = Except.ok _ ∧ _)
    subst_vars
    dsimp only [OptionT.mk, OptionT.run] at *
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (p, some _))
    refine ⟨_, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
      by assumption, hwin,
      .inl ⟨by assumption, _, _, ScheduledObservation.inspectedGroup (by assumption),
        hwork, rfl⟩⟩
  · obtain ⟨hwin, rfl⟩ := (by assumption : _ = some _ ∧ _)
    obtain ⟨hwork, rfl⟩ := (by assumption : NamedCapacity.interpret _ = Except.ok _ ∧ _)
    obtain ⟨htarg, rfl⟩ := (by assumption : JournalAuthority.parse _ = Except.ok _ ∧ _)
    subst_vars
    dsimp only [OptionT.mk, OptionT.run] at *
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (p, some _))
    refine ⟨_, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
      by assumption, hwin,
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
  · unfold ScheduledObservation.GroupSelection at gs
    rcases gs with ⟨_, _, link, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      config, route, rule, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, observed⟩
    exact ⟨link, _, _, config, route, rule, observed⟩
  · unfold GroupAssociated at ga
    rcases ga with ⟨link, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      rule, route, config, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, observed⟩
    exact ⟨link, _, _, config, route, rule, observed⟩

/-- A winning grant with assignment strictly beyond zero or one after
verifying the grouped link, trigger and enrolled proposal. -/
public def HigherAssignment (l : GroupLink) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id)
    (s t : Token) : Prop :=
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
  obtain ⟨link, a, trigger, b, call, expected, c, view, winner,
    verified, found, proposed, seen, win, ne0, ne1⟩ := higher
  unfold inspectAnyGroup
  simp only [OptionT.run_bind, OptionT.run_lift, OptionT.run_mk, Option.elimM,
    Option.elim, bind_assoc, pure_bind]
  rw [EIO.bind_of_ok _ verified, EIO.bind_of_ok _ found,
    EIO.bind_of_ok _ proposed, EIO.bind_of_ok _ seen, win]
  dsimp only
  simp only [ne0, ne1, ↓reduceIte]
  rw [OptionT.run_lift, EIO.bind_throw_eq]

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation
