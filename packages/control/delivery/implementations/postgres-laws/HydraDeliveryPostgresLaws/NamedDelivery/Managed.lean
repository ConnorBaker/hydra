module

public import HydraDeliveryPostgres.NamedDelivery.Managed
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
public import HydraDeliveryPostgres.NamedDelivery.Managed.GroupIssue
public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraDeliveryNix.NamedRetention
public import HydraElasticityPostgres.Managed
public import HydraNixExecution.NixExecutionBoundary.Retained
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraDeliveryFiles.NamedDelivery.Files
public import HydraFoundationProof.WP
import all HydraDeliveryNix.NamedDelivery.Publication.Managed
import all HydraDeliveryPostgres.NamedDelivery.Managed
import all HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
import all HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
import all HydraDeliveryPostgres.NamedDelivery.Managed.GroupIssue
import all HydraDeliveryPostgres.NamedDelivery.Journal.Group
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedRealizationConsumer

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

-- Both entry points recover only the original protected occurrence. The
-- caller has already joined the offer to the checked receipt and worker.

variable {r : Rule} {limits : Array ResourceReservation.Limit} {item : SelectedIntent} {key : Key}
  {o : Observation r limits item key}

/-- A successful grouped issue checked the original actor and complete
ordered roster and resolved the launch descriptor for that same winning
position before invoking the common local handover and export. -/
public theorem issueGroup_checked
    {link render placement id project jobset token claimants claimant assigned resolve
      directory worker destination file s t}
    (ok : issueGroup link render placement id project jobset token claimants claimant assigned
      resolve directory worker destination file none s = .ok () t) :
    ∃ trigger a registration b p item key c r u q,
      let scope := (toJson (project, jobset)).compress
      let i := r.result.index
      let call := r.result.grant.row.call
      let assignment := r.result.grant.row.assignment
      let pin := link.destination.config.pin
      Reconcile.groupTrigger link scope token.toUTF8 placement s = .ok trigger a ∧
      Successor.Observation.inspectAnyGroup link render scope token.toUTF8 placement id none b =
        .ok (some (p, some (item, key))) c ∧
      readRetiredPlacement link.destination.writer link.destination.config
        link.route.history link.route.scope link.rule item key none c = .ok (some r) u ∧
      (originalFleet link.destination.config link.route.history link.route.scope r.group).claimants =
        claimants ∧ call.request.claimant = claimant ∧ r.actor = assigned ∧
      placementQuery link.evaluator.config.origin.evaluation project jobset token destination.receiver
        link.route.history link.route.scope registration r.result = .ok q ∧
      ∃ work v, resolve link.rule.placements[i].profile call.request.descriptor u = .ok work v ∧
        ∃ retained w, NamedRetention.retainOriginal
          ⟨⟨pin.domain, q.citation.history, q.citation.scope⟩, call, assignment⟩ r.quiet
          (NixExecutionBoundary.readProtected directory (pin.domain, q.citation.history)
            (resolve link.rule.placements[i].profile))
          pin.verify worker directory r.result.evidence.result.artifact v = .ok retained w := by
  unfold issueGroup readGroupWith Journal.observeGroupItem at ok; apply Triple.of_ok ok; vcgen; dsimp only at *; subst_vars
  have hsame := (by assumption : ((_ == _) && (_ == _) && (_ == _)) = true)
  simp only [Bool.and_eq_true, beq_iff_eq] at hsame
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
    hsame.1.1, hsame.1.2, hsame.2, by assumption, _, _, by assumption, ?_⟩
  apply Triple.of_ok (by assumption : exportOriginal _ _ _ _ _ _ _ _ _ _ _ _ = _); unfold exportOriginal; vcgen
  all_goals exact ⟨_, _, by assumption⟩

end

end Hydra.Controller.NamedDelivery.Postgres.Managed
