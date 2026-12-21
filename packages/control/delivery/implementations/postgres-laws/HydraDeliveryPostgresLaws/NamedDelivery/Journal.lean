module

public import HydraDeliveryPostgres.NamedDelivery.Journal
public import HydraDeliveryPostgres.NamedDelivery.Journal.Read
public import HydraDeliveryPostgres.NamedDelivery.Journal.Group
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
public import HydraDeliveryFiles.NamedDelivery.Command
import all HydraDeliveryFiles.NamedDelivery.Command
import all HydraDeliveryPostgres.NamedDelivery.Journal.Read
import all HydraDeliveryPostgres.NamedDelivery.Journal.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraFoundationProof.WP
import all HydraDeliveryPostgres.NamedDelivery.Journal
import HydraDeliveryNixLaws.NamedDelivery.Listener
public import HydraDeliveryFilesLaws.NamedDelivery.Command
public import HydraDeliveryPostgresLaws.NamedDelivery.Managed
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor

namespace Hydra.Controller.NamedDelivery.Postgres

open Lean Sql Hydra.Agent Hydra.Completion NamedEvaluationMaterialization
open Hydra.Controller.NamedDelivery.Publication

namespace Journal

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres
open NamedRealizationConsumer.Postgres.ManagedObservation
open RealizationHandoff (SelectedIntent)
open Hydra.WP Std.WP

/-- The conditional insert and readback accepted this report. A concurrent
sender may have recorded the same reference under a different report tag. -/
public def Committed (j : Journal) (scope : Scope) (event : Issuance.Stored)
    (report : Json) (s t : World) : Prop :=
  j.commit scope event report s = .ok () t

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

end Journal

end Hydra.Controller.NamedDelivery.Postgres
