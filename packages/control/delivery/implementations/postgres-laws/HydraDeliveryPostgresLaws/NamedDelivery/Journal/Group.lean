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
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Group

namespace Hydra.Controller.NamedDelivery.Postgres.Journal

open Lean Hydra.Agent Hydra.Completion NamedEvaluationMaterialization

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres.ManagedObservation

open RealizationHandoff (SelectedIntent)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

private theorem eioBindOk {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  vcgen
  subst_vars
  rename_i a u hx _ _ hf
  exact ⟨a, u, hx, hf⟩

private theorem eioThrowAbsurd {ε α : Type} {e : ε} {a : α} {s t : World} {P : Prop}
    (ok : (throw e : EIO ε α) s = .ok a t) : P := by
  apply Triple.of_ok ok
  vcgen

end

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
  obtain ⟨trigger, a, first, ok⟩ := eioBindOk ok
  cases text : String.fromUTF8? trigger.run.binding <;> rw [text] at ok
  · exact eioThrowAbsurd ok
  dsimp only at ok
  obtain ⟨registration, b, parsed, ok⟩ := eioBindOk ok
  obtain ⟨_ | ⟨grant, _ | ⟨item, key⟩⟩, c, inspected, ok⟩ := eioBindOk ok
  · exact eioThrowAbsurd ok
  · exact eioThrowAbsurd ok
  dsimp only at ok
  obtain ⟨⟨o, _ | result⟩, _, observed, ok⟩ := eioBindOk ok
  · exact eioThrowAbsurd ok
  obtain ⟨accepted, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp ok
  obtain ⟨json, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp parsed
  exact ⟨_, _, _, _, _, _, _, _, _, _, first, text, json, inspected, observed, accepted⟩

end Hydra.Controller.NamedDelivery.Postgres.Journal
