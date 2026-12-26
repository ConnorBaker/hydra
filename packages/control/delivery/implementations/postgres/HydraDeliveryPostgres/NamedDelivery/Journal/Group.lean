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

/-- Bind an authenticated publication query to its receiver target and terminal artifact. -/
@[expose] public def Scope.ofQuery (q : Publication.Query) (target : Issue.Target)
    (artifact : Hydra.Store.PublicationEvidence.Artifact) : Scope :=
  ⟨q, target.directory, artifact⟩

/-- Shared authorization from the original registration, full offer
vector, winning result and independently configured receiver. -/
public def ofPlacement (origin project jobset token history scope : String)
    (target : Issue.Target) (registration : Json)
    (result : PlacementResult (fun h => NativeResult.Receipt h .named) o) :
    Except String Scope := do
  let q ← Managed.placementQuery origin project jobset token target.receiver history scope registration result
  return Scope.ofQuery q target result.evidence.result.artifact

/-- Observed grouped trigger registration, selected item, child key, and
effective rule/roster (matching `link.rule` when `mkRender` is `none`). -/
public structure GroupObservation (link : ManagedWarm.GroupLink)
    (mkRender : Option (Array ResourceReservation.Limit → Render)) where
  /-- Complete registration read from the trigger. -/
  registration : Json
  /-- Cited selection authenticated by the evaluator checkpoint. -/
  item : SelectedIntent
  /-- Registered child request and generation. -/
  key : Key
  /-- Effective rule for this realization (expanded roster when migrated). -/
  effRule : Rule
  /-- Expanded fleet claimants when resolved via `mkRender`. -/
  fleetClaimants : Option (Array UInt64)
  /-- Without `mkRender`, the effective rule is `link.rule` and no expanded roster is set. -/
  base_none : mkRender = none → effRule = link.rule ∧ fleetClaimants = none

/-- Observe the grouped trigger registration, selected item, child key, and
effective rule/roster (resolving pre-expansion items when `mkRender` is set). -/
public def observeGroupItem (link : ManagedWarm.GroupLink) (render : Render)
    (scope : String) (token : ByteArray) (placement : EvaluationEnrollment.Placement)
    (id : Evaluator.JournalAuthority.Id)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none)
    (missingMsg : String := "missing grouped realization") :
    IO (GroupObservation link mkRender) := do
  let trigger ← Reconcile.groupTrigger link scope token placement
  let some text := String.fromUTF8? trigger.run.binding | throw (IO.userError "invalid scheduled binding")
  let registration ← IO.ofExcept (Json.parse text)
  let some (_, some (item, key)) ← Successor.Observation.inspectAnyGroup
      link render scope token placement id mkRender
    | throw (IO.userError missingMsg)
  let d := link.destination
  match h : mkRender with
  | none => return ⟨registration, item, key, link.rule, none, fun _ => ⟨rfl, rfl⟩⟩
  | some _ =>
    let (eff, _, _) ← GroupExpansion.resolveRuleForItem
      (link.evaluator.readTx · true) (d.writer · true)
      (Sql.encodeBlob (ScheduledObservation.groupPolicyBytes link)) link.rule d.config.limits item
    return ⟨registration, item, key, eff, some (link.rule.placements.map (·.claimant)),
      fun hnone => by cases h.symm.trans hnone⟩

/-- Recover the grouped scope on one immutable history. These ordered reads
require neither a live worker nor a transaction across the two ledgers.
When `mkRender` is supplied, resolves pre-expansion realizations through
`report_policy_history` and `group_migrations` against the expanded fleet roster. -/
public def scheduledGroup (link : ManagedWarm.GroupLink) (render : Render)
    (project jobset token : String) (placement : EvaluationEnrollment.Placement)
    (id : Evaluator.JournalAuthority.Id) (target : Issue.Target)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) : IO Scope := do
  let scope := (toJson (project, jobset)).compress
  let obs ← observeGroupItem link render scope token.toUTF8 placement id mkRender
  let d := link.destination
  let ⟨_, some result⟩ ← readPlacementResult (fun h b => NativeResult.read h b .named)
    (d.writer · true) d.config link.route.history link.route.scope obs.effRule obs.item obs.key
    obs.fleetClaimants
    | throw (IO.userError "missing successful grouped placement")
  IO.ofExcept (ofPlacement link.evaluator.config.origin.evaluation project jobset token
    link.route.history link.route.scope target obs.registration result)

/-- Authenticate the configured policy and look up the single-lane trigger
and registration for `(project, jobset, token, placement)`. -/
public def observeSingleTrigger (reader : ScheduledObservation.Reader)
    (project jobset token : String) (placement : EvaluationEnrollment.Placement) :
    IO (Scheduled.Trigger × Json) := do
  reader.verifyPolicy
  let scope := (toJson (project, jobset)).compress
  let e := reader.evaluator
  let (run, registration) ← Scheduled.lookupPlacement
    ⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩ scope token.toUTF8 placement
  return (⟨scope, token.toUTF8, run⟩, registration)

/-- Mode-parameterized publication input for `scheduledFor`. -/
public abbrev ScheduledSource : Bool → Type
  | false => ScheduledObservation.Reader
  | true => ManagedWarm.GroupLink × Render × Evaluator.JournalAuthority.Id ×
      Option (Array ResourceReservation.Limit → Render)

/-- Recover a publication `Scope` uniformly for single-worker (`grouped = false`)
and grouped (`grouped = true`) managed transfers. -/
public def scheduledFor (grouped : Bool) (source : ScheduledSource grouped)
    (project jobset token : String) (placement : EvaluationEnrollment.Placement)
    (target : Issue.Target) : IO Scope :=
  match grouped, source with
  | false, reader => do
    let (trigger, registration) ← observeSingleTrigger reader project jobset token placement
    let some (_, some (item, call)) ← Successor.Observation.inspect reader trigger
      | throw (IO.userError "missing scheduled managed realization")
    let some receipt ← readResult (fun h b => Agent.NativeResult.read h b .named)
        reader.results item call 0
      | throw (IO.userError "missing successful managed terminal receipt")
    let q ← IO.ofExcept (Publication.Managed.query reader.evaluator.config.origin.evaluation
      project jobset token target.receiver reader.route registration item receipt)
    return Scope.ofQuery q target receipt.result.artifact
  | true, (link, render, id, mkRender) =>
    scheduledGroup link render project jobset token placement id target mkRender

end Hydra.Controller.NamedDelivery.Postgres.Journal
