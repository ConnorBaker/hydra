module

public import HydraDeliveryPostgres.NamedDelivery.Journal.Group
public import HydraDeliveryPostgres.NamedDelivery.Journal.Read
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
import HydraFoundationProof.WP
import all HydraDeliveryPostgres.NamedDelivery.Journal.Group
public import HydraDeliveryPostgresLaws.NamedDelivery.Journal
public import HydraDeliveryPostgresLaws.NamedDelivery.Managed
public import HydraDeliveryPostgresLaws.NamedDelivery.Managed.PlacementQuery
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile

namespace Hydra.Controller.NamedDelivery.Postgres.Journal

open Lean Hydra.Agent Hydra.Completion NamedEvaluationMaterialization

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres.ManagedObservation

open RealizationHandoff (SelectedIntent)
open Hydra.WP Std.WP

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
  obtain ⟨trigger, a, first, ok⟩ := EIO.bind_ok ok
  cases text : String.fromUTF8? trigger.run.binding <;> rw [text] at ok
  · exact (EIO.throw_ok_absurd ok).elim
  dsimp only at ok
  obtain ⟨registration, b, parsed, ok⟩ := EIO.bind_ok ok
  obtain ⟨_ | ⟨grant, _ | ⟨item, key⟩⟩, c, inspected, ok⟩ := EIO.bind_ok ok
  · exact (EIO.throw_ok_absurd ok).elim
  · exact (EIO.throw_ok_absurd ok).elim
  dsimp only at ok
  obtain ⟨⟨o, _ | result⟩, _, observed, ok⟩ := EIO.bind_ok ok
  · exact (EIO.throw_ok_absurd ok).elim
  obtain ⟨accepted, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp ok
  obtain ⟨json, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp parsed
  exact ⟨_, _, _, _, _, _, _, _, _, _, first, text, json, inspected, observed, accepted⟩

end Hydra.Controller.NamedDelivery.Postgres.Journal
