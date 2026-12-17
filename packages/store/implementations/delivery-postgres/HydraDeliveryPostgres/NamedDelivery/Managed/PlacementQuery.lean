module

public import HydraDelivery.NamedDelivery.Publication.Managed
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
import all HydraDelivery.NamedDelivery.Publication.Managed
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation

namespace Hydra.Controller.NamedDelivery.Postgres.Managed

open Lean Hydra.Agent Hydra.Completion NamedEvaluationMaterialization
open NamedRealizationConsumer.Postgres.ManagedObservation
open RealizationHandoff (SelectedIntent)

variable {r : Rule} {limits : Array ResourceReservation.Limit} {item : SelectedIntent} {key : Key}
  {o : Observation r limits item key}

/-- The full outer offer at an original enrollment position. -/
public def placementOffer (o : Observation r limits item key) (i : Fin r.placements.size) :
    Issue.Offer :=
  let call := (o.inputs i).call
  ⟨call.operation, call.request.claimant, call.request.descriptor⟩

/-- Retain the complete enrollment in the citation, while binding the
winning dispatch and output to the receipt at the successful index. -/
public def placementQuery (origin project jobset trigger receiver history scope : String)
    (registration : Json)
    (result : PlacementResult (fun h => NativeResult.Receipt h .named) o) :
    Except String Publication.Query := do
  let offer := placementOffer o result.index
  let q ← Publication.Managed.query origin project jobset trigger receiver
    ⟨history, scope, offer.claimant⟩ registration item result.evidence
  return {q with citation.offers := Array.ofFn (placementOffer o)}

/-- A returned query uses all original offers in order. The winning
operation identifies just the position used to decode its receipt. -/
public theorem placementQuery_checked {origin project jobset trigger receiver history scope registration}
    {result : PlacementResult (fun h => NativeResult.Receipt h .named) o} {q}
    (ok : placementQuery origin project jobset trigger receiver history scope registration result =
      .ok q) :
    q.citation.offers = Array.ofFn (placementOffer o) ∧
    q.winner = dispatch (o.inputs result.index).call 0 ∧ q.winner.key = key ∧
    q.registration = some registration ∧ q.receiver = receiver ∧
    q.citation.history = history ∧ q.citation.scope = scope ∧
    ∀ i, (placementOffer o i).operation = q.winner.dispatch.operation ↔ i = result.index := by
  obtain ⟨same, atKey, _, _, _, unique⟩ := o.unique result.chosen
  rw [same] at atKey unique
  simp only [placementQuery, Publication.Managed.query, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  rename_i resolved
  cases ok
  split at resolved <;> try contradiction
  split at resolved <;> try contradiction
  split at resolved <;> try contradiction
  cases resolved
  exact ⟨rfl, rfl, atKey, rfl, rfl, rfl, rfl, unique⟩

end Hydra.Controller.NamedDelivery.Postgres.Managed
