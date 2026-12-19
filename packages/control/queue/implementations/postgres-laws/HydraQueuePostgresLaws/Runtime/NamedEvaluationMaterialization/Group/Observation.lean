module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import all HydraQueue.ReportMaterialization.Core
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import HydraFoundationProof.WP
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Early
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Group
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Scheduled

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation

open Hydra.Completion Hydra.Evaluator DurableQueue Checkpoint
open RealizationHandoff (SelectedIntent)
open NamedRealizationConsumer.Postgres
open ManagedWarm (GroupLink)
local notation "Token" => ST.Internal.Void IO.RealWorld

open Std.Do Hydra.WP

set_option experimental.vcgen true

-- Reconstruct the citation through the actual selected row, independently
-- of any promise about which attempt the SQL inventory returned.
private theorem occurrence {l : GroupLink} {g : Grant} {work item page render}
    (valid : g.work = .ok work)
    (last : ManagedWarm.lastPage work snapshot = .ok page)
    (ok : ManagedWarm.classify l render g page = .ok item) :
    item.origin.attempt = work.attempt := by
  unfold ManagedWarm.classify at ok
  cases picked : Early.classifyAt page.start g l.rule render page <;> rw [picked] at ok
  case error => contradiction
  simp only [bind, Except.bind] at ok
  split at ok
  case h_2 => contradiction
  split at ok
  · contradiction
  cases ok
  unfold ManagedWarm.lastPage at last
  split at last
  case h_2 => contradiction
  split at last
  case isFalse => contradiction
  simp only [bind, Except.bind] at last
  split at last
  · contradiction
  cases last
  delta Early.classifyAt at picked
  rw [valid] at picked
  dsimp only [bind, Except.bind] at picked
  split at picked
  case isFalse => contradiction
  -- The checkpoint above gave exactly one row. Reduce the array match.
  conv at picked => lhs; whnf
  dsimp at picked
  split at picked
  case h_2 => contradiction
  rename_i _ report accepted
  have origin : report.attempt = work.attempt := by
    unfold ReportMaterialization.Core.selectRow at accepted
    repeat' split at accepted
    all_goals try contradiction
    all_goals simp only [reduceCtorEq, and_false, Except.ok.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at accepted
    obtain ⟨_, _, _, rfl⟩ := accepted
    rfl
  repeat' first | contradiction | split at picked
  cases picked
  exact origin

private theorem pinned {l link : GroupLink} {s t : Token}
    (ok : verifiedGroup l s = .ok link t) :
    link.evaluator = l.evaluator ∧ link.destination.config = l.destination.config ∧
    link.route = l.route ∧ link.rule = l.rule := by
  apply Triple.of_ok ok
  unfold verifiedGroup ManagedWarm.boundGroup
  vcgen <;> grind

private theorem requested {e scope token placement trigger} {s t : Token}
    (ok : Reconcile.triggerAt e scope token placement s = .ok trigger t) :
    trigger.scope = scope ∧ trigger.token = token := by
  apply Triple.of_ok ok
  unfold Reconcile.triggerAt
  vcgen <;> grind

/-- A grouped read with a selected child. The evaluator still has the
original winner at its decision read, independently of the hold. A later
read verifies the enrolled placement group for the very same selection. -/
public def GroupSelection (l : GroupLink) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id)
    (g : Grant) (item : SelectedIntent) (key : Key) (s t : Token) : Prop :=
  let e := l.evaluator
  let c := e.config
  let tx := PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c)
  g.authority = id.val ∧ g.assignment = 0 ∧
  ∃ link a trigger b original u view v winner x work rows y snapshot z page decision,
    verifiedGroup l s = .ok link a ∧
    link.evaluator = e ∧ link.destination.config = l.destination.config ∧
    link.route = l.route ∧ link.rule = l.rule ∧
    Reconcile.triggerAt e scope token placement a = .ok trigger b ∧
    trigger.scope = scope ∧ trigger.token = token ∧
    Scheduled.proposalAt link trigger id placement.claimant b = .ok (g.call, original) u ∧
    g.call.key = ⟨trigger.run.attempt.invocation, trigger.run.attempt.number⟩ ∧
    g.call.request.claimant = placement.claimant ∧
    ResourceReservedPostgres.Decision.read tx c.pin c.pool c.limits g.call .ordinary u = .ok view v ∧
    view.receipt = some (.recorded (.granted 0)) ∧ view.winner = some winner ∧
    winner.row.call = g.call ∧ winner.row.assignment = 0 ∧ view.charged = some winner.held ∧
    PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary g.call v = .ok (some original) x ∧
    g.work = .ok work ∧ work.attempt = trigger.run.attempt ∧
    item.origin.attempt = trigger.run.attempt ∧
    ManagedWarm.inventory link work x = .ok rows y ∧ rows.toList = [(item, key)] ∧
    selectionStatus tx link.policy g y = .ok (false, snapshot) z ∧
    ManagedWarm.lastPage work snapshot = .ok page ∧ ManagedWarm.classify link render g page = .ok item ∧
    ManagedObservation.Observed (link.destination.writer · true) link.destination.config
      link.route.history link.route.scope link.rule item key decision z t

/-- Invert the actual read used after coordinator replacement. An old
receipt alone does not identify the evaluator's current winner. -/
public theorem inspectedGroup {l render scope token placement id g item key s t}
    (ok : inspectGroup l render scope token placement id s = .ok (some (g, some (item, key))) t) :
    GroupSelection l render scope token placement id g item key s t := by
  have hobs :
      ∃ link a trigger b call original u view v x work rows y snapshot z page decision,
        g = ⟨call, 0, id.val⟩ ∧
        verifiedGroup l s = .ok link a ∧
        Reconcile.triggerAt link.evaluator scope token placement a = .ok trigger b ∧
        Scheduled.proposalAt link trigger id placement.claimant b = .ok (call, original) u ∧
        ResourceReservedPostgres.Decision.read
          (PostgresAdmission.Identity.ledger link.evaluator.writer
            (PostgresAdmission.Identity.scope link.evaluator.source link.evaluator.writer link.evaluator.config))
          link.evaluator.config.pin link.evaluator.config.pool link.evaluator.config.limits
          call .ordinary u = .ok view v ∧
        view.winner ≠ none ∧
        PostgresAdmission.Identity.observeEnrollment link.evaluator.source link.evaluator.writer
          link.evaluator.config .ordinary call v = .ok (some original) x ∧
        view.receipt = some (.recorded (.granted 0)) ∧
        view.winner.map (·.row.call) = some call ∧
        g.work = .ok work ∧
        ManagedWarm.inventory link work x = .ok rows y ∧
        selectionStatus
          (PostgresAdmission.Identity.ledger link.evaluator.writer
            (PostgresAdmission.Identity.scope link.evaluator.source link.evaluator.writer link.evaluator.config))
          link.policy g y = .ok (false, snapshot) z ∧
        rows.toList = [(item, key)] ∧
        ManagedWarm.lastPage work snapshot = .ok page ∧
        ManagedWarm.classify link render g page = .ok item ∧
        ManagedObservation.observe (link.destination.writer · true) link.destination.config
          link.route.history link.route.scope link.rule item key z = .ok decision t := by
    apply Triple.of_ok ok
    unfold inspectGroup
    vcgen
    all_goals try (exfalso; grind)
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at *
      rename_i hopt _ hcond
      obtain ⟨hgeq, hpair⟩ := Prod.mk.inj (Option.some.inj hopt)
      obtain ⟨hiteq, hceq⟩ := Prod.mk.inj (Option.some.inj hpair)
      obtain ⟨rfl, rfl⟩ := hcond
      obtain ⟨hrec, hmap, hsaved⟩ := (by assumption :
        _ = some (GrantRecovery.Result.recorded (GrantRecovery.Receipt.granted 0)) ∧
        Option.map (fun x : ResourceReservedPostgres.Decision.Grant => x.row.call) _ = some _ ∧
        _ = some _)
      subst hgeq hiteq hceq hsaved
      subst_vars
      refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl,
        by assumption, by assumption, by assumption, by assumption, by grind, by assumption,
        hrec, hmap, by assumption, by assumption, by assumption, by assumption, by assumption,
        by assumption, by assumption⟩
  rcases hobs with ⟨link, a, trigger, b, call, original, u, view, v, x, work, rows, y, snapshot, z,
    page, decision, hg, checked, found, proposed, read, hwin, enrolled, hrec, hmap, valid, inventory,
    status, registered, lastPage, classification, observed⟩
  subst hg
  obtain ⟨evaluator, config, route, rule⟩ := pinned checked
  obtain ⟨jobset, requestedToken⟩ := requested found
  obtain ⟨⟨claimant, enrolledWork, identified, _⟩, _, _, _, _, _, offer, _⟩ := Scheduled.proposedAt proposed
  have parent : call.key = ⟨trigger.run.attempt.invocation, trigger.run.attempt.number⟩ := by
    rw [offer]
  obtain ⟨winner, current, _, same | stale⟩ := ResourceReservedPostgres.Decision.granted
    (ResourceReservedPostgres.Decision.read_consistent read) hrec
  case inr =>
    rw [current, Option.map_some] at hmap
    exact (stale.1 (congrArg (·.operation) (Option.some.inj hmap))).elim
  obtain ⟨interpreted, _, _, _, _, invocation, number⟩ := PostgresEnrollment.identified identified
  have sameWork : enrolledWork = work :=
    Except.ok.inj (interpreted.symm.trans (Grant.original valid).1)
  rw [sameWork, parent] at invocation number
  have attempt : work.attempt = trigger.run.attempt := by
    change work.attempt.invocation = trigger.run.attempt.invocation at invocation
    change work.attempt.number = trigger.run.attempt.number at number
    exact (congrArg₂ Journal.Attempt.mk invocation number)
  rw [evaluator] at found read enrolled status
  have cited := (occurrence valid lastPage classification).trans attempt
  exact ⟨rfl, rfl, link, a, trigger, b, original, u, view, v, winner, x, work, rows, y, snapshot, z,
    page, decision, checked, evaluator, config, route, rule, found, jobset, requestedToken, proposed,
    parent, claimant, read, hrec, current, same.1, same.2.1.symm, same.2.2, enrolled, valid, attempt,
    cited, inventory, registered, status, lastPage, classification, ManagedObservation.observedGroup observed⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation
