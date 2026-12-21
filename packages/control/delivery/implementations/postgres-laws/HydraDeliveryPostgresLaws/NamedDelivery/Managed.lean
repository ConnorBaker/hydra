module

public import HydraDeliveryPostgres.NamedDelivery.Managed
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
public import HydraDeliveryPostgres.NamedDelivery.Managed.GroupIssue
public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraDeliveryNix.NamedRetention
public import HydraElasticityPostgres.Managed
public import HydraNixExecution.NixExecutionBoundary.Retained
public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
public import HydraDeliveryFiles.NamedDelivery.Files
public import HydraFoundationProof.WP
import all HydraDeliveryNix.NamedDelivery.Publication.Managed
import all HydraDeliveryPostgres.NamedDelivery.Managed
import all HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
import all HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
import all HydraDeliveryPostgres.NamedDelivery.Managed.GroupIssue
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation

namespace Hydra.Controller.NamedDelivery.Postgres.Managed

open Lean Hydra.Agent Hydra.Completion Hydra.Store NamedEvaluationMaterialization

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres
open NamedRealizationConsumer.Postgres.ManagedObservation
open DurableQueue.PostgresAdmission
open RealizationHandoff (SelectedIntent)
open Hydra.WP Std.WP

local notation "Proposal" => ResourceReservedPostgres.Decision.Call
local notation "Tx" => Sql.Postgres.Transaction

section
set_option experimental.vcgen true

/-- Shared trigger-to-group-observation prefix used by both grouped journal
recovery and grouped warm-worker issuance. -/
public theorem groupPrefix_ok {α : Type}
    {link : ManagedWarm.GroupLink} {render : Render} {scope : String}
    {token : ByteArray} {placement : EvaluationEnrollment.Placement}
    {id : Evaluator.JournalAuthority.Id}
    {k : Json → SelectedIntent → Key → IO α} {res : α} {s t : World}
    (ok : (do
      let trigger ← Reconcile.groupTrigger link scope token placement
      let some text := String.fromUTF8? trigger.run.binding | throw (IO.userError "invalid scheduled binding")
      let registration ← IO.ofExcept (Json.parse text)
      let some (_, some (item, key)) ←
        Successor.Observation.inspectAnyGroup link render scope token placement id
        | throw (IO.userError "missing grouped realization")
      k registration item key) s = .ok res t) :
    ∃ trigger a text registration grant item key c,
      Reconcile.groupTrigger link scope token placement s = .ok trigger a ∧
      String.fromUTF8? trigger.run.binding = some text ∧
      Json.parse text = .ok registration ∧
      Successor.Observation.inspectAnyGroup link render scope token placement id a =
        .ok (some (grant, some (item, key))) c ∧
      k registration item key c = .ok res t := by
  apply Triple.of_ok ok; vcgen; subst_vars
  exact ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption⟩

/-- Each successful lookup saw retirement, the exact original claim and
its drain evidence and read the worker instance for this same identity. -/
public theorem retired_read {pool h actor quiet s t}
    (ok : retired pool h s = .ok (actor, quiet) t) :
    ∃ u journal claim v,
      pool.journal.read h.key h.dispatch s = .ok .retiredClaimed u ∧
      pool.journal.managed = some journal ∧ journal.read h.key h.dispatch u = .ok (some claim) v ∧
      quiet.identity = claim.identity ∧ claim.quiescence = some quiet.evidence ∧
      pool.readInstance h.key h.dispatch claim.identity v = .ok (some actor) t := by
  unfold retired at ok; apply Triple.of_ok ok; vcgen
  rename_i heq _; cases heq; simp only [beq_iff_eq] at *; subst_vars
  exact ⟨_, _, _, _, by assumption, by assumption, by assumption, rfl, by assumption, by assumption⟩

/-- Tie the original scheduled trigger, enrolled child and exact terminal
receipt to retirement on the same key, generation, assignment and offer. -/
public theorem original_read {reader trigger pool s o t}
    (ok : original reader trigger pool s = .ok o t) :
    o.assignment = 0 ∧
    ∃ g u v, Successor.Observation.Associated reader trigger g o.item o.proposal s u ∧
      ManagedObservation.Recorded (fun h b => NativeResult.read h b .named)
        reader.results o.item o.proposal o.assignment u o.receipt v ∧
      retired pool (ManagedObservation.dispatch o.proposal o.assignment) v = .ok (o.actor, o.quiet) t := by
  unfold original at ok; apply Triple.of_ok ok; vcgen
  · rename_i ho _; cases ho; rfl
  · rename_i ho _; cases ho; subst_vars
    exact ⟨_, _, _, Successor.Observation.inspected (by assumption),
      ManagedObservation.recorded (by assumption), by assumption⟩

-- Both entry points recover only the original protected occurrence. The
-- caller has already joined the offer to the checked receipt and worker.

variable {r : Rule} {limits : Array ResourceReservation.Limit} {item : SelectedIntent} {key : Key}
  {o : Observation r limits item key}

/-- A returned query uses all original offers in order. The winning
operation identifies just the position used to decode its receipt. -/
public theorem placementQuery_checked {origin project jobset trigger receiver history scope registration}
    {result : PlacementResult (fun h => NativeResult.Receipt h .named) o} {q}
    (ok : placementQuery origin project jobset trigger receiver history scope registration result =
      .ok q) :
    q.citation.offers = Array.ofFn (placementOffer o) ∧
    q.winner = dispatch result.grant.row.call result.grant.row.assignment ∧ q.winner.key = key ∧
    q.registration = some registration ∧ q.receiver = receiver ∧
    q.citation.history = history ∧ q.citation.scope = scope ∧
    ∀ i, (placementOffer o i).operation = q.winner.dispatch.operation ↔ i = result.index := by
  obtain ⟨_, atKey, _, _, _, _, unique⟩ := o.unique result.chosen
  simp only [placementQuery, Publication.Managed.query, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  rename_i resolved; cases ok
  split at resolved <;> try contradiction
  split at resolved <;> try contradiction
  split at resolved <;> try contradiction
  cases resolved; exact ⟨rfl, rfl, atKey, rfl, rfl, rfl, rfl, unique⟩

/-- The winning dispatch indexes both the checked receipt and the original
retired launch, including after unused retirement and replanning. -/
public theorem retiredPlacement_read {tx c history scope r item key o s t}
    (ok : readRetiredPlacement tx c history scope r item key s = .ok (some o) t) :
    let call := o.result.grant.row.call
    let a := o.result.grant.row.assignment
    let h := dispatch call a
    let read := fun sql => tx sql true
    ∃ u v pool w x journal claim y,
      Observed read c history scope r item key o.group s u ∧
      call = callAt (o.group.inputs o.result.index).call a ∧ call.key = key ∧
      Recorded (fun h b => NativeResult.read h b .named) (resultReader read c)
        item call a u o.result.evidence v ∧
      WarmPool.Postgres.Managed.reopen tx (originalFleet c history scope o.group)
        call.request.claimant v = .ok pool w ∧
      pool.journal.read h.key h.dispatch w = .ok .retiredClaimed x ∧
      pool.journal.managed = some journal ∧ journal.read h.key h.dispatch x = .ok (some claim) y ∧
      o.quiet.identity = claim.identity ∧ claim.quiescence = some o.quiet.evidence ∧
      pool.readInstance h.key h.dispatch claim.identity y = .ok (some o.actor) t := by
  unfold readRetiredPlacement at ok; apply Triple.of_ok ok; vcgen
  · rename_i heq _; cases heq; subst_vars
    obtain ⟨u, observed, same, address, _, _, receipt⟩ := placementResult_read (by assumption)
    obtain ⟨x, journal, claim, y, state, managed, seen, identity, evidence, instanceId⟩ := retired_read (by assumption)
    exact ⟨u, _, _, _, _, journal, claim, y, observed, same, address,
      receipt, by assumption, state, managed, seen, identity, evidence, instanceId⟩
  · rename_i hnone _; cases hnone

/-- Only the child returned by the authenticated grouped observation is
used for the retired placement lookup. -/
public theorem readGroup_checked {link render scope token placement id selected s t}
    (ok : readGroup link render scope token placement id s = .ok selected t) :
    ∃ trigger a text grant c,
      Reconcile.groupTrigger link scope token placement s = .ok trigger a ∧
      String.fromUTF8? trigger.run.binding = some text ∧ Json.parse text = .ok selected.registration ∧
      Successor.Observation.inspectAnyGroup link render scope token placement id a =
        .ok (some (grant, some (selected.item, selected.key))) c ∧
      readRetiredPlacement link.destination.writer link.destination.config
        link.route.history link.route.scope link.rule selected.item selected.key c =
          .ok (some selected.retired) t := by
  unfold readGroup at ok
  obtain ⟨trigger, a, text, registration, grant, item, key, c, first, htext, hjson, inspected, ok⟩ := groupPrefix_ok ok
  apply Triple.of_ok ok; vcgen; subst_vars
  exact ⟨trigger, a, text, grant, c, first, htext, hjson, inspected, by assumption⟩

/-- A successful grouped issue checked the original actor and complete
ordered roster and resolved the launch descriptor for that same winning
position before invoking the common local handover and export. -/
public theorem issueGroup_checked
    {link render placement id project jobset token claimants claimant assigned resolve
      directory worker destination file s t}
    (ok : issueGroup link render placement id project jobset token claimants claimant assigned
      resolve directory worker destination file s = .ok () t) :
    ∃ selected u q,
      readGroup link render (toJson (project, jobset)).compress token.toUTF8 placement id s =
        .ok selected u ∧
      let r := selected.retired
      let i := r.result.index
      let call := r.result.grant.row.call
      let assignment := r.result.grant.row.assignment
      let pin := link.destination.config.pin
      (originalFleet link.destination.config link.route.history link.route.scope r.group).claimants =
        claimants ∧ call.request.claimant = claimant ∧ r.actor = assigned ∧
      placementQuery link.evaluator.config.origin.evaluation project jobset token destination.receiver
        link.route.history link.route.scope selected.registration r.result = .ok q ∧
      ∃ work v, resolve link.rule.placements[i].profile call.request.descriptor u = .ok work v ∧
        ∃ retained w, NamedRetention.retainOriginal
          ⟨⟨pin.domain, q.citation.history, q.citation.scope⟩, call, assignment⟩ r.quiet
          (NixExecutionBoundary.readProtected directory (pin.domain, q.citation.history)
            (resolve link.rule.placements[i].profile))
          pin.verify worker directory r.result.evidence.result.artifact v = .ok retained w := by
  unfold issueGroup at ok; apply Triple.of_ok ok; vcgen; subst_vars
  rename_i hread hsame hquery _ _ hresolve _ hissue
  simp only [Bool.and_eq_true, beq_iff_eq] at hsame
  refine ⟨_, _, _, hread, hsame.1.1, hsame.1.2, hsame.2, hquery, _, _, hresolve, ?_⟩
  apply Triple.of_ok hissue; unfold exportOriginal; vcgen; all_goals exact ⟨_, _, by assumption⟩

end

end Hydra.Controller.NamedDelivery.Postgres.Managed
