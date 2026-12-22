module

public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraDeliveryPostgres.NamedDelivery.Managed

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
  let some (_, some (item, key)) ← Successor.Observation.inspectAnyGroup link render scope token placement id
    | throw (IO.userError "missing grouped realization")
  let some retired ← readRetiredPlacement link.destination.writer link.destination.config
      link.route.history link.route.scope link.rule item key
    | throw (IO.userError "missing successful grouped placement")
  return ⟨registration, item, key, retired⟩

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

/-- Historical-aware variant of `issueGroup` supporting pre-expansion
realizations after a fenced shared group expansion. -/
public def issueGroupWithHistory (link : ManagedWarm.GroupLink)
    (mkRender : Array ResourceReservation.Limit → Render)
    (placement : EvaluationEnrollment.Placement) (id : Evaluator.JournalAuthority.Id)
    (project jobset token : String) (claimants : Array UInt64) (claimant : UInt64)
    (assigned : WorkerInstance) (resolve : String → String → IO ExecutionAuthority.NixSelection)
    (directory : System.FilePath) (worker : Retention.Registry) (destination : Issue.Target)
    (file : System.FilePath) : IO Unit := do
  let scope := (toJson (project, jobset)).compress
  let trigger ← Reconcile.groupTrigger link scope token.toUTF8 placement
  let some text := String.fromUTF8? trigger.run.binding | throw (IO.userError "invalid scheduled binding")
  let registration ← IO.ofExcept (Json.parse text)
  let some (_, some (item, key)) ← Successor.Observation.inspectAnyGroupWithHistory
      link mkRender scope token.toUTF8 placement id
    | throw (IO.userError "missing grouped realization")
  let d := link.destination.config
  let (effRule, _, _) ← GroupExpansion.resolveRuleForItem
    (link.evaluator.source · true) (link.destination.writer · true)
    (Sql.encodeBlob (ScheduledObservation.groupPolicyBytes link)) link.rule d.limits item
  let fleetClaimants := link.rule.placements.map (·.claimant)
  let some r ← readRetiredPlacementWithRoster link.destination.writer d
      link.route.history link.route.scope effRule item key fleetClaimants
    | throw (IO.userError "missing successful grouped placement")
  let index := r.result.index
  let call := r.result.grant.row.call
  let assignment := r.result.grant.row.assignment
  unless fleetClaimants == claimants && call.request.claimant == claimant && r.actor == assigned do
    throw (IO.userError "different grouped worker assignment")
  let q ← IO.ofExcept (placementQuery link.evaluator.config.origin.evaluation project jobset token
    destination.receiver link.route.history link.route.scope registration r.result)
  let launch := resolve effRule.placements[index].profile
  discard <| launch call.request.descriptor
  let original : Original := ⟨item, call, assignment, r.result.evidence, r.actor, r.quiet⟩
  exportOriginal original q (placementOffer r.group index) d.pin.domain d.pin.verify
    registration launch
    directory worker destination file

end Hydra.Controller.NamedDelivery.Postgres.Managed
