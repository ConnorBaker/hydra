module

public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation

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

end Hydra.Controller.NamedDelivery.Postgres.Managed
