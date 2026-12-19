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
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Group

namespace Hydra.Controller.NamedDelivery.Postgres.Managed

open Lean Hydra.Agent Hydra.Completion Hydra.Store NamedEvaluationMaterialization

open NamedEvaluationMaterialization.Postgres RealizationHandoff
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

private theorem eioPureEq {ε α : Type} {a b : α} {s t : World}
    (ok : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hu ha ht => ⟨ha, hu.symm.trans ht⟩)

private theorem eioThrowAbsurd {ε α : Type} {e : ε} {a : α} {s t : World} {P : Prop}
    (ok : (throw e : EIO ε α) s = .ok a t) : P := by
  apply Triple.of_ok ok
  vcgen

end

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
  obtain ⟨trigger, a, first, ok⟩ := eioBindOk ok
  cases text : String.fromUTF8? trigger.run.binding <;> rw [text] at ok
  · exact eioThrowAbsurd ok
  dsimp only at ok
  obtain ⟨registration, b, parsed, ok⟩ := eioBindOk ok
  obtain ⟨_ | ⟨grant, _ | ⟨item, key⟩⟩, c, inspected, ok⟩ := eioBindOk ok
  · exact eioThrowAbsurd ok
  · exact eioThrowAbsurd ok
  dsimp only at ok
  obtain ⟨_ | result, _, observed, ok⟩ := eioBindOk ok
  · exact eioThrowAbsurd ok
  obtain ⟨heq, rfl⟩ := eioPureEq ok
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
  obtain ⟨selected, u, read, ok⟩ := eioBindOk ok
  dsimp only at ok
  split at ok
  case isFalse =>
    obtain ⟨_, _, bad, _⟩ := eioBindOk ok
    exact eioThrowAbsurd bad
  rename_i same
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨q, _, queried, ok⟩ := eioBindOk ok
  obtain ⟨query, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp queried
  obtain ⟨_, v, resolved, issued⟩ := eioBindOk ok
  refine ⟨selected, u, q, read, same.1.1, same.1.2, same.2, query, ?_⟩
  obtain ⟨work, w, ran, done⟩ := eioBindOk resolved
  obtain ⟨heq, rfl⟩ := eioPureEq done
  cases heq
  unfold exportOriginal at issued
  obtain ⟨retained, y, kept, _⟩ := eioBindOk issued
  exact ⟨work, w, ran, retained, y, kept⟩

end Hydra.Controller.NamedDelivery.Postgres.Managed
