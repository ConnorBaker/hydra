module

public import HydraDeliveryPostgres.NamedDelivery.Journal
public import HydraDeliveryPostgres.NamedDelivery.Journal.Read
public import HydraDeliveryPostgres.NamedDelivery.Journal.Group
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
public import HydraDeliveryFiles.NamedDelivery.Command
import all HydraDeliveryFiles.NamedDelivery.Command
import all HydraDeliveryPostgres.NamedDelivery.Journal.Read
import all HydraDeliveryPostgres.NamedDelivery.Journal.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
public import HydraFoundationProof.WP
import all HydraDeliveryPostgres.NamedDelivery.Journal
import HydraDeliveryNixLaws.NamedDelivery.Publication.Managed
public import HydraDeliveryFilesLaws.NamedDelivery.Command
public import HydraDeliveryPostgresLaws.NamedDelivery.Managed
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Observation

namespace Hydra.Controller.NamedDelivery.Postgres

open Lean Sql Hydra.Agent Hydra.Completion NamedEvaluationMaterialization
open Hydra.Controller.NamedDelivery.Publication

namespace Journal

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres
open NamedRealizationConsumer.Postgres.ManagedObservation
open RealizationHandoff (SelectedIntent)
open Hydra.WP Std.WP

/-- Recovery uses the actual scheduled producer and the linked child's
initial assignment. Its scope contains exactly the resulting query and
the artifact decoded from that same terminal result. -/
public theorem scheduled_read {reader project jobset token placement target s selected t}
    (ok : scheduled reader project jobset token placement target s = .ok selected t) :
    ∃ a registry b run c text registration enrolled producer item call receipt u v,
      reader.verifyPolicy s = .ok () a ∧
      Scheduled.registry ⟨fun sql _ => reader.evaluator.source sql,
        fun sql _ => reader.evaluator.ledger sql, reader.evaluator.config⟩ a = .ok registry b ∧
      registry.lookup (toJson (project, jobset)).compress.toUTF8 token.toUTF8 b = .ok (some run) c ∧
      String.fromUTF8? run.binding = some text ∧ Json.parse text = .ok registration ∧
      EvaluationEnrollment.Schedule.decode registration = .ok (.single enrolled) ∧
      (toJson enrolled == toJson placement) = true ∧
      Successor.Observation.Associated reader
        ⟨(toJson (project, jobset)).compress, token.toUTF8, run⟩ producer item call u v ∧
      ManagedObservation.Recorded (fun h b => Agent.NativeResult.read h b .named)
        reader.results item call 0 v receipt t ∧
      Publication.Managed.query reader.evaluator.config.origin.evaluation project jobset token
        target.receiver reader.route registration item receipt = .ok selected.query ∧
      selected.directory = target.directory ∧ selected.artifact = receipt.result.artifact := by
  unfold scheduled at ok; apply Triple.of_ok ok
  set_option experimental.vcgen true in
  vcgen; rename_i heq _; cases heq; subst_vars
  obtain ⟨registry, c, text, enrolled, hreg, hlookup, hutf, hparse, hdec, heq⟩ := Scheduled.lookedUpPlacement (by assumption)
  exact ⟨_, registry, c, _, _, text, _, enrolled, _, _, _, _, _, _,
    by assumption, hreg, hlookup, hutf, hparse, hdec, heq,
    Successor.Observation.inspected (by assumption),
    ManagedObservation.recorded (by assumption), by assumption, rfl, rfl⟩

/-- The conditional insert and readback accepted this report. A concurrent
sender may have recorded the same reference under a different report tag. -/
public def Committed (j : Journal) (scope : Scope) (event : Issuance.Stored)
    (report : Json) (s t : World) : Prop :=
  j.commit scope event report s = .ok () t

/-- Newly confirmed delivery used the pending journal order and committed
the report returned by this delivery. A historical skip cannot witness it. -/
public theorem retry_confirmed {j : Journal} {scope : Scope} {call : Call} {stage : Publish}
    {s t : World} (ok : j.retry scope call stage s = .ok .confirmed t) :
    ∃ state u report v, j.load scope s = .ok (some state) u ∧ state.first = none ∧
      deliver state.event.order none call stage u = .ok report v ∧
      j.Committed scope state.event report v t := by
  unfold retry at ok; apply Triple.of_ok ok
  set_option experimental.vcgen true in
  vcgen; subst_vars
  rename_i state u hread hrest
  cases h : state.first with
  | none => rw [h] at hrest; obtain ⟨_, report, v, delivered, saved⟩ := Command.retry_pending hrest; exact ⟨state, _, report, v, hread, h, delivered, saved⟩
  | some report => rw [h] at hrest; apply Triple.of_ok hrest; simp only [Command.retry]; set_option experimental.vcgen true in vcgen; simp_all

/-- Even after loss of local sender state the loaded reservation must
match the complete occurrence, assignment, receiver and checked root. -/
public theorem State.bound {scope : Scope} (state : State scope) :
    scope.query.attempt = 0 ∧ scope.query.selection = state.event.request.selection ∧
    scope.query.receiver = state.event.request.receiver ∧
    scope.directory = state.event.request.directory ∧
    (scope.query.citation == state.event.citation) = true ∧
    (scope.query.evidence == state.event.evidence) = true ∧
    (scope.query.registration == state.event.registration?) = true ∧
    (state.event.winner? == some state.winner) = true ∧
    scope.query.winner = handle state.winner ∧ scope.query.workerPath = some state.winner.path ∧
    ∃ claim, state.event.order.check = .ok claim ∧ claim.root = scope.artifact := by
  have ok := state.checked
  simp only [agrees, Bool.and_eq_true, beq_iff_eq, Publication.Managed.permits_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, w⟩, h⟩, i⟩, k⟩ := ok
  exact ⟨a, b, c, d, beq_iff_eq.mpr e, f, g, w, h, i, k⟩

variable {r : Rule} {limits : Array ResourceReservation.Limit} {item : SelectedIntent} {key : Key}
  {o : Observation r limits item key}

/-- The grouped journal pins the same successful artifact and directory
as the gateway. The query preserves every offered placement in order. -/
public theorem ofPlacement_checked {origin project jobset token history scope target registration}
    {result : PlacementResult (fun h => NativeResult.Receipt h .named) o} {selected}
    (ok : ofPlacement origin project jobset token history scope target registration result =
      .ok selected) :
    Managed.placementQuery origin project jobset token target.receiver history scope registration result =
      .ok selected.query ∧ selected.directory = target.directory ∧
    selected.artifact = result.evidence.result.artifact ∧
    selected.query.citation.offers = Array.ofFn (Managed.placementOffer o) ∧
    selected.query.winner = dispatch result.grant.row.call result.grant.row.assignment := by
  unfold ofPlacement at ok
  cases query : Managed.placementQuery origin project jobset token target.receiver history scope
      registration result <;> rw [query] at ok
  · contradiction
  cases ok
  obtain ⟨offers, winner, _⟩ := Managed.placementQuery_checked query
  exact ⟨rfl, rfl, rfl, offers, winner⟩

/-- Ordered observations leading to an accepted scope. Continuity of the
protected history between these separate operations is a caller obligation. -/
public theorem scheduledGroup_read {link render project jobset token placement id target s selected t}
    (ok : scheduledGroup link render project jobset token placement id target s = .ok selected t) :
    ∃ trigger a text registration grant item key c o result,
      Reconcile.groupTrigger link (toJson (project, jobset)).compress token.toUTF8 placement s =
        .ok trigger a ∧
      String.fromUTF8? trigger.run.binding = some text ∧ Json.parse text = .ok registration ∧
      Successor.Observation.inspectAnyGroup link render (toJson (project, jobset)).compress token.toUTF8
        placement id a = .ok (some (grant, some (item, key))) c ∧
      readPlacementResult (fun h b => NativeResult.read h b .named) (link.destination.writer · true)
        link.destination.config link.route.history link.route.scope link.rule item key c =
          .ok ⟨o, some result⟩ t ∧
      ofPlacement link.evaluator.config.origin.evaluation project jobset token link.route.history
        link.route.scope target registration result = .ok selected := by
  unfold scheduledGroup at ok
  obtain ⟨trigger, a, text, registration, grant, item, key, c, first, htext, hjson, inspected, ok⟩ := Managed.groupPrefix_ok ok
  apply Triple.of_ok ok
  set_option experimental.vcgen true in
  vcgen; subst_vars
  exact ⟨trigger, a, text, registration, grant, item, key, c, _, _,
    first, htext, hjson, inspected, by assumption, by assumption⟩

end Journal

end Hydra.Controller.NamedDelivery.Postgres
