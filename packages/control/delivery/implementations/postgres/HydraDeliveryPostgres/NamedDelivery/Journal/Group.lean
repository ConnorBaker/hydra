module

public import HydraDeliveryPostgres.NamedDelivery.Journal.Read
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation

namespace Hydra.Controller.NamedDelivery.Postgres.Journal

open Lean Hydra.Agent Hydra.Completion NamedEvaluationMaterialization

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres.ManagedObservation

open RealizationHandoff (SelectedIntent)

variable {r : Rule} {limits : Array ResourceReservation.Limit} {item : SelectedIntent} {key : Key}
  {o : Observation r limits item key}

/-- Shared authorization from the original registration, full offer
vector, winning result and independently configured receiver. -/
public def ofPlacement (origin project jobset token history scope : String)
    (target : Issue.Target) (registration : Json)
    (result : PlacementResult (fun h => NativeResult.Receipt h .named) o) :
    Except String Scope := do
  let q ← Managed.placementQuery origin project jobset token target.receiver history scope registration result
  return ⟨q, target.directory, result.evidence.result.artifact⟩

/-- Recover the grouped scope on one immutable history. These ordered reads
require neither a live worker nor a transaction across the two ledgers. -/
public def scheduledGroup (link : ManagedWarm.GroupLink) (render : Render)
    (project jobset token : String) (placement : EvaluationEnrollment.Placement)
    (id : Evaluator.JournalAuthority.Id) (target : Issue.Target) : IO Scope := do
  let scope := (toJson (project, jobset)).compress
  let trigger ← Reconcile.groupTrigger link scope token.toUTF8 placement
  let some text := String.fromUTF8? trigger.run.binding | throw (IO.userError "invalid scheduled binding")
  let registration ← IO.ofExcept (Json.parse text)
  let some (_, some (item, key)) ← Successor.Observation.inspectAnyGroup link render scope token.toUTF8 placement id
    | throw (IO.userError "missing grouped realization")
  let d := link.destination
  let ⟨_, some result⟩ ← readPlacementResult (fun h b => NativeResult.read h b .named)
    (d.writer · true) d.config link.route.history link.route.scope link.rule item key
    | throw (IO.userError "missing successful grouped placement")
  IO.ofExcept (ofPlacement link.evaluator.config.origin.evaluation project jobset token
    link.route.history link.route.scope target registration result)

/-- Historical-aware variant of `scheduledGroup` supporting pre-expansion
realizations after a fenced shared group expansion. -/
public def scheduledGroupWithHistory (link : ManagedWarm.GroupLink)
    (mkRender : Array ResourceReservation.Limit → Render)
    (project jobset token : String) (placement : EvaluationEnrollment.Placement)
    (id : Evaluator.JournalAuthority.Id) (target : Issue.Target) : IO Scope := do
  let scope := (toJson (project, jobset)).compress
  let trigger ← Reconcile.groupTrigger link scope token.toUTF8 placement
  let some text := String.fromUTF8? trigger.run.binding | throw (IO.userError "invalid scheduled binding")
  let registration ← IO.ofExcept (Json.parse text)
  let some (_, some (item, key)) ← Successor.Observation.inspectAnyGroupWithHistory
      link mkRender scope token.toUTF8 placement id
    | throw (IO.userError "missing grouped realization")
  let d := link.destination
  let (effRule, _, _) ← GroupExpansion.resolveRuleForItem
    (link.evaluator.source · true) (d.writer · true)
    (Sql.encodeBlob (ScheduledObservation.groupPolicyBytes link)) link.rule d.config.limits item
  let ⟨_, some result⟩ ← readPlacementResultWithRoster (fun h b => NativeResult.read h b .named)
    (d.writer · true) d.config link.route.history link.route.scope effRule item key
    (link.rule.placements.map (·.claimant))
    | throw (IO.userError "missing successful grouped placement")
  IO.ofExcept (ofPlacement link.evaluator.config.origin.evaluation project jobset token
    link.route.history link.route.scope target registration result)

end Hydra.Controller.NamedDelivery.Postgres.Journal
