module

public import HydraDeliveryPostgres.NamedDelivery.Managed.GroupIssue
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
import all HydraDeliveryPostgres.NamedDelivery.Managed
import HydraFoundationProof.WP
import all HydraDeliveryPostgres.NamedDelivery.Managed.GroupIssue
public import HydraDeliveryPostgresLaws.NamedDelivery.Managed
public import HydraDeliveryPostgresLaws.NamedDelivery.Managed.PlacementQuery
public import HydraDeliveryPostgresLaws.NamedDelivery.Managed.PlacementSet
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile

namespace Hydra.Controller.NamedDelivery.Postgres.Managed

open Lean Hydra.Agent Hydra.Completion Hydra.Store NamedEvaluationMaterialization

open NamedEvaluationMaterialization.Postgres RealizationHandoff
open Hydra.WP Std.WP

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
  obtain ⟨trigger, a, first, ok⟩ := EIO.bind_ok ok
  cases text : String.fromUTF8? trigger.run.binding <;> rw [text] at ok
  · exact (EIO.throw_ok_absurd ok).elim
  dsimp only at ok
  obtain ⟨registration, b, parsed, ok⟩ := EIO.bind_ok ok
  obtain ⟨_ | ⟨grant, _ | ⟨item, key⟩⟩, c, inspected, ok⟩ := EIO.bind_ok ok
  · exact (EIO.throw_ok_absurd ok).elim
  · exact (EIO.throw_ok_absurd ok).elim
  dsimp only at ok
  obtain ⟨_ | result, _, observed, ok⟩ := EIO.bind_ok ok
  · exact (EIO.throw_ok_absurd ok).elim
  obtain ⟨heq, rfl⟩ := EIO.pure_ok ok
  cases heq
  obtain ⟨json, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp parsed
  exact ⟨_, _, _, _, _, first, text, json, inspected, observed⟩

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
  unfold issueGroup at ok
  obtain ⟨selected, u, read, ok⟩ := EIO.bind_ok ok
  dsimp only at ok
  split at ok
  case isFalse =>
    obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok
    exact (EIO.throw_ok_absurd bad).elim
  rename_i same
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨q, _, queried, ok⟩ := EIO.bind_ok ok
  obtain ⟨query, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp queried
  obtain ⟨_, v, resolved, issued⟩ := EIO.bind_ok ok
  refine ⟨selected, u, q, read, same.1.1, same.1.2, same.2, query, ?_⟩
  obtain ⟨work, w, ran, done⟩ := EIO.bind_ok resolved
  obtain ⟨heq, rfl⟩ := EIO.pure_ok done
  cases heq
  unfold exportOriginal at issued
  obtain ⟨retained, y, kept, _⟩ := EIO.bind_ok issued
  exact ⟨work, w, ran, retained, y, kept⟩

end Hydra.Controller.NamedDelivery.Postgres.Managed
