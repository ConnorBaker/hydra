module

public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraDeliveryPostgres.NamedDelivery.Managed
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.NamedDelivery.Postgres.Managed

open Lean Hydra.Agent Hydra.Completion Hydra.Store NamedEvaluationMaterialization
open NamedEvaluationMaterialization.Postgres RealizationHandoff

/-- The protected trigger registration and exact original actor for a
successful grouped placement. No live fleet member can replace this actor. -/
public structure GroupSelection (link : ManagedWarm.GroupLink) where
  private mk ::
  /-- Complete registration read from the trigger. -/
  registration : Json
  /-- Cited selection authenticated by the evaluator checkpoint. -/
  item : SelectedIntent
  /-- Registered child request and generation. -/
  key : Key
  /-- Checked receipt and original execution occurrence on the destination. -/
  retired : RetiredPlacement link.rule link.destination.config.limits item key

/-- The trigger registry and enrolled intent are read separately. The
caller preserves one immutable history through both observations. -/
public def readGroup (link : ManagedWarm.GroupLink) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : Evaluator.JournalAuthority.Id) :
    IO (GroupSelection link) := do
  let trigger ← Reconcile.groupTrigger link scope token placement
  let some text := String.fromUTF8? trigger.run.binding | throw (IO.userError "invalid scheduled binding")
  let registration ← IO.ofExcept (Json.parse text)
  let some (_, some (item, key)) ← ScheduledObservation.inspectGroup link render scope token placement id
    | throw (IO.userError "missing grouped realization")
  let some retired ← readRetiredPlacement link.destination.writer link.destination.config
      link.route.history link.route.scope link.rule item key
    | throw (IO.userError "missing successful grouped placement")
  return ⟨registration, item, key, retired⟩

/-- Only the child returned by the authenticated grouped observation is
used for the retired placement lookup. -/
public theorem readGroup_checked {link render scope token placement id selected s t}
    (ok : readGroup link render scope token placement id s = .ok selected t) :
    ∃ trigger a text grant c,
      Reconcile.groupTrigger link scope token placement s = .ok trigger a ∧
      String.fromUTF8? trigger.run.binding = some text ∧ Json.parse text = .ok selected.registration ∧
      ScheduledObservation.inspectGroup link render scope token placement id a =
        .ok (some (grant, some (selected.item, selected.key))) c ∧
      readRetiredPlacement link.destination.writer link.destination.config
        link.route.history link.route.scope link.rule selected.item selected.key c =
          .ok (some selected.retired) t := by
  unfold readGroup at ok
  obtain ⟨trigger, a, first, ok⟩ := EST.bind_ok.mp ok
  cases text : String.fromUTF8? trigger.run.binding <;> rw [text] at ok
  · contradiction
  dsimp only at ok
  obtain ⟨registration, b, parsed, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_ | ⟨grant, _ | ⟨item, key⟩⟩, c, inspected, ok⟩ := EST.bind_ok.mp ok
  · contradiction
  · contradiction
  dsimp only at ok
  obtain ⟨_ | result, _, observed, ok⟩ := EST.bind_ok.mp ok
  · contradiction
  cases ok
  obtain ⟨json, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp parsed
  exact ⟨_, _, _, _, _, first, text, json, inspected, observed⟩

/-- Use the winning index for the actor, launch profile and canonical
offer. Reopen the same local execution and transfer its protection only
after checking the protected placement against the worker configuration. -/
public def issueGroup (link : ManagedWarm.GroupLink) (render : Render)
    (placement : EvaluationEnrollment.Placement) (id : Evaluator.JournalAuthority.Id)
    (project jobset token : String) (claimants : Array UInt64) (claimant : UInt64)
    (assigned : WorkerInstance) (resolve : String → String → IO ExecutionAuthority.NixSelection)
    (directory : System.FilePath) (worker : Retention.Registry) (destination : Issue.Target)
    (file : System.FilePath) : IO Unit := do
  let selected ← readGroup link render (toJson (project, jobset)).compress token.toUTF8 placement id
  let r := selected.retired
  let index := r.result.index
  let call := r.result.grant.row.call
  let assignment := r.result.grant.row.assignment
  let d := link.destination.config
  let fleet := originalFleet d link.route.history link.route.scope r.group
  unless fleet.claimants == claimants && call.request.claimant == claimant && r.actor == assigned do
    throw (IO.userError "different grouped worker assignment")
  let q ← IO.ofExcept (placementQuery link.evaluator.config.origin.evaluation project jobset token
    destination.receiver link.route.history link.route.scope selected.registration r.result)
  let launch := resolve link.rule.placements[index].profile
  discard <| launch call.request.descriptor
  let original : Original := ⟨selected.item, call, assignment, r.result.evidence, r.actor, r.quiet⟩
  exportOriginal original q (placementOffer r.group index) d.pin.domain d.pin.verify
    selected.registration launch
    directory worker destination file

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
  obtain ⟨selected, u, read, ok⟩ := EST.bind_ok.mp ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i same
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨q, _, queried, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨query, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp queried
  obtain ⟨_, v, resolved, issued⟩ := EST.bind_ok.mp ok
  refine ⟨selected, u, q, read, same.1.1, same.1.2, same.2, query, ?_⟩
  obtain ⟨work, w, ran, done⟩ := EST.bind_ok.mp resolved
  cases done
  unfold exportOriginal at issued
  obtain ⟨retained, y, kept, _⟩ := EST.bind_ok.mp issued
  exact ⟨work, v, ran, retained, y, kept⟩

end Hydra.Controller.NamedDelivery.Postgres.Managed
