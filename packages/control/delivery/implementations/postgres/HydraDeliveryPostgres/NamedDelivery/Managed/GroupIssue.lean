module

public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementQuery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import HydraDeliveryPostgres.NamedDelivery.Journal.Group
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

/-- The protected trigger registration, effective rule/roster, and exact
original actor for a successful grouped placement (supporting pre-expansion
realizations when `mkRender` is supplied). -/
public structure GroupSelectionWith (link : ManagedWarm.GroupLink)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) where
  private mk ::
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
  /-- Checked receipt and original execution occurrence on the destination. -/
  retired : RetiredPlacement effRule link.destination.config.limits item key
  /-- Without `mkRender`, the effective rule is `link.rule` and no expanded roster is set. -/
  base_none : mkRender = none → effRule = link.rule ∧ fleetClaimants = none

/-- The trigger registry and enrolled intent are read separately. The
caller preserves one immutable history through both observations.
When `mkRender` is supplied, resolves pre-expansion realizations through
`report_policy_history` and `group_migrations` against the expanded fleet roster. -/
public def readGroupWith (link : ManagedWarm.GroupLink) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement)
    (id : Evaluator.JournalAuthority.Id)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) :
    IO (GroupSelectionWith link mkRender) := do
  let obs ← Journal.observeGroupItem link render scope token placement id mkRender
  let some retired ← readRetiredPlacement link.destination.writer link.destination.config
      link.route.history link.route.scope obs.effRule obs.item obs.key obs.fleetClaimants
    | throw (IO.userError "missing successful grouped placement")
  return ⟨obs.registration, obs.item, obs.key, obs.effRule, obs.fleetClaimants, retired, obs.base_none⟩

/-- The trigger registry and enrolled intent are read separately. The
caller preserves one immutable history through both observations. -/
public def readGroup (link : ManagedWarm.GroupLink) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : Evaluator.JournalAuthority.Id) :
    IO (GroupSelection link) := do
  let sel ← readGroupWith link render scope token placement id none
  return ⟨sel.registration, sel.item, sel.key, (sel.base_none rfl).1 ▸ sel.retired⟩

/-- Use the winning index for the actor, launch profile and canonical
offer. Reopen the same local execution and transfer its protection only
after checking the protected placement against the worker configuration.
When `mkRender` is supplied, resolves pre-expansion realizations through
`report_policy_history` and `group_migrations` against the expanded fleet roster. -/
public def issueGroup (link : ManagedWarm.GroupLink) (render : Render)
    (placement : EvaluationEnrollment.Placement) (id : Evaluator.JournalAuthority.Id)
    (project jobset token : String) (claimants : Array UInt64) (claimant : UInt64)
    (assigned : WorkerInstance) (resolve : String → String → IO ExecutionAuthority.NixSelection)
    (directory : System.FilePath) (worker : Retention.Registry) (destination : Issue.Target)
    (file : System.FilePath)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) : IO Unit := do
  let scope := (toJson (project, jobset)).compress
  let sel ← readGroupWith link render scope token.toUTF8 placement id mkRender
  let d := link.destination.config
  let r := sel.retired
  let index := r.result.index
  let call := r.result.grant.row.call
  let assignment := r.result.grant.row.assignment
  let observedClaimants := sel.fleetClaimants.getD (originalFleet d link.route.history link.route.scope r.group).claimants
  unless observedClaimants == claimants && call.request.claimant == claimant && r.actor == assigned do
    throw (IO.userError "different grouped worker assignment")
  let q ← IO.ofExcept (placementQuery link.evaluator.config.origin.evaluation project jobset token
    destination.receiver link.route.history link.route.scope sel.registration r.result)
  let launch := resolve sel.effRule.placements[index].profile
  discard <| launch call.request.descriptor
  let original : Original := ⟨sel.item, call, assignment, r.result.evidence, r.actor, r.quiet⟩
  exportOriginal original q (placementOffer r.group index) d.pin.domain d.pin.verify
    sel.registration launch
    directory worker destination file

/-- Mode-parameterized inputs for `issueFor`. -/
public abbrev IssueSource : Bool → Type
  | false => ScheduledObservation.Reader × WarmPool.Postgres.Managed.Pool ×
      (String → IO ExecutionAuthority.NixSelection)
  | true => ManagedWarm.GroupLink × Render × Evaluator.JournalAuthority.Id ×
      Array UInt64 × UInt64 × (String → String → IO ExecutionAuthority.NixSelection) ×
      Option (Array ResourceReservation.Limit → Render)

/-- Issue a scheduled delivery uniformly for single-worker (`grouped = false`)
and grouped (`grouped = true`) managed transfers. -/
public def issueFor (grouped : Bool) (source : IssueSource grouped)
    (placement : EvaluationEnrollment.Placement)
    (project jobset token : String) (assigned : WorkerInstance)
    (directory : System.FilePath) (worker : Retention.Registry)
    (destination : Issue.Target) (file : System.FilePath) : IO Unit :=
  match grouped, source with
  | false, (reader, pool, resolve) =>
    issue reader pool assigned resolve directory worker destination project jobset token placement file
  | true, (link, render, id, claimants, claimant, resolve, mkRender) =>
    issueGroup link render placement id project jobset token claimants claimant assigned
      resolve directory worker destination file mkRender

end Hydra.Controller.NamedDelivery.Postgres.Managed
