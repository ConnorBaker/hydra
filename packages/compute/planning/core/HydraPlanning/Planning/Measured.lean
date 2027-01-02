module

public import HydraPlanning.Planning.Scope
public import HydraCompletionApi.Reserved
public import HydraPlanning.HeldLoad
public import HydraPlanning.PhaseTelemetry.Advice
public import HydraPlanning.RecordingForecast.Coverage

/-! Stage one placement comparison from a fresh population observation.
Only the local policy sees grant calls and chooses historical recordings.
The planner's snapshot identity and hard capacity remain unchanged. -/

namespace Hydra.Controller.Planning.Measured

open Hydra.Scheduler
open Hydra.Completion (LedgerLineage)
open Hydra.Usage.PhaseRecording (Recording)

/-- Trusted local choices for one authority. The caller bounds all IO,
including sampling and planning, and warrants meter coverage, clock
alignment and the availability of the history at the planning cut. -/
public structure Policy (OperationId Claimant Descriptor : Type) where
  /-- Current Unix time in milliseconds. -/
  clock : IO Nat
  /-- Interpret the exact bound call independently of the meter provider.
  Return none when its workload class or target is uncertain. -/
  select : Snapshot.Request → Snapshot.Alternative →
    Hydra.GrantProposal.Call OperationId Claimant Descriptor → IO (Option RecordingForecast.Offer)
  /-- Supply this decision's grid, expected meter bindings and history.
  The configuration is a template. Its offers and parent snapshot ID are
  ignored and supplied directly from the local capture. -/
  prepare : Array RecordingForecast.Offer → IO (HeldLoad.Config × Array Recording)
  /-- Return an echo and raw observations. An echo only correlates the
  request. The provider remains responsible for truthful readings. -/
  fetch : Scope.Tag → IO (Scope.Tag × Array HeldLoad.Sample)

variable {OperationId Claimant Descriptor : Type}

private def targets (policy : Policy OperationId Claimant Descriptor)
    (offers : Offers OperationId Claimant Descriptor) (incumbent : Snapshot.Plan) :
    IO (Option (Array RecordingForecast.Offer)) := OptionT.run do
  let mut selected := #[]
  let requests := offers.snapshot.requestLookup incumbent.selected.size
  for choice in incumbent.selected do
    let some request := requests.get choice.requestId | failure
    for alternative in request.alternatives do
      let some call := offers.callFor request.id alternative.id | failure
      let target ← OptionT.mk (policy.select request alternative call.val)
      unless target.request == request.id && target.alternative == alternative.id &&
          target.selection.worker == alternative.machine && target.selection.kind == request.kind do
        failure
      selected := selected.push target
  return selected

/-- Compare a projected report under the same lineage, deadline and
monotone clock checks for both fresh samples and local recording files.
The caller verifies scope before acquisition and catches IO failures. -/
public def compareReport (clock : IO Nat) (authority : LedgerLineage)
    (planner : Snapshot → IO (Except String Snapshot.Plan))
    (snapshot : Snapshot) (incumbent : PhaseAdvice.Incumbent snapshot) (report : PhaseTelemetry.Report)
    (acquired : Nat) : IO (PhaseAdvice.Advice snapshot incumbent) := do
  let forecast := report.forecast snapshot.id (some acquired)
  let ⟨comparison, prepared⟩ := incumbent.prepare forecast
  let some projected := comparison.projection | return .unavailable
  let valid := report.forecastGuard.accepts snapshot.id
  let before ← clock
  unless acquired ≤ before && valid before do return .unavailable
  let reply ← planner projected
  authority.verify
  let after ← clock
  unless before ≤ after && valid after do return .unavailable
  return .compared comparison ⟨forecast, prepared⟩ reply.toOption

/-- Decide on the retained grid before consulting the planner. A refusal
observes the reason and leaves the incumbent available. -/
public def compareCovered (mode : RecordingForecast.Coverage)
    (onRefusal : RecordingForecast.Refusal → BaseIO Unit)
    (clock : IO Nat) (authority : LedgerLineage)
    (planner : Snapshot → IO (Except String Snapshot.Plan))
    (snapshot : Snapshot) (incumbent : PhaseAdvice.Incumbent snapshot) (feed : RecordingForecast.Report)
    (acquired : Nat) : IO (PhaseAdvice.Advice snapshot incumbent) :=
  match feed.checkCoverage mode with
  | .error cause => do
    onRefusal cause
    return .unavailable
  | .ok () => compareReport clock authority planner snapshot incumbent feed.report acquired

/-- Only a nonempty checked incumbent with a verified lineage can start
acquisition. Loss of the lineage or failure of the comparison is advisory. -/
@[inline] public def withLineage (lineage : Option LedgerLineage)
    (compare : LedgerLineage → OfferedRefinement OperationId Claimant Descriptor) :
    OfferedRefinement OperationId Claimant Descriptor := fun offers incumbent => do
  if incumbent.val.selected.isEmpty then return .disabled
  let some authority := lineage | return .unavailable
  tryCatch (do authority.verify; compare authority offers incumbent) fun _ => pure .unavailable

/-- Compare every alternative of the incumbent work using the same planner.
Each comparison draws its own challenge, even on retry or replica handoff.
Challenge uniqueness is assumed. Failure of this optional step leaves the
validated incumbent available. The grant authority still checks submission. -/
public def refineWithCoverage (mode : RecordingForecast.Coverage)
    (onRefusal : RecordingForecast.Refusal → BaseIO Unit)
    (policy : Policy OperationId Claimant Descriptor)
    (lineage : Option LedgerLineage) (pool : String)
    (planner : Snapshot → IO (Except String Snapshot.Plan)) :
    OfferedRefinement OperationId Claimant Descriptor :=
  withLineage lineage fun authority offers incumbent => do
    let some chosen ← targets policy offers incumbent | return .unavailable
    let (template, history) ← policy.prepare chosen
    let snapshot := offers.snapshot
    let config := { template with offers := chosen, plan := { template.plan with snapshotId := snapshot.id } }
    let capture : Scope.Capture offers :=
      ⟨⟨authority.domain, authority.identity, pool, ← IO.getRandomBytes 32⟩⟩
    unless capture.accepts capture.tag do return .unavailable
    let (echo, raw) ← policy.fetch capture.tag
    let some samples := capture.check echo raw | return .unavailable
    let acquired ← policy.clock
    let .ok feed := HeldLoad.project config samples history acquired | return .unavailable
    compareCovered mode onRefusal policy.clock authority planner snapshot incumbent feed acquired

/-- Retain the default comparison on any nonempty common set of slots. -/
public def refine (policy : Policy OperationId Claimant Descriptor)
    (lineage : Option LedgerLineage) (pool : String)
    (planner : Snapshot → IO (Except String Snapshot.Plan)) :
    OfferedRefinement OperationId Claimant Descriptor :=
  refineWithCoverage .common (fun _ => pure ()) policy lineage pool planner

end Hydra.Controller.Planning.Measured
