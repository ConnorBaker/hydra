module

public import Hydra.Controller.Planning.Scope
public import Hydra.Completion.Reserved
public import Hydra.Scheduler.HeldLoad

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
    IO (Option (Array RecordingForecast.Offer)) := do
  let mut selected := #[]
  for choice in incumbent.selected do
    let some request := offers.snapshot.requests.find? (·.id == choice.requestId) | return none
    let kind : Hydra.Usage.PhaseProfile.Kind := match request.kind with
      | .evaluation => .evaluation
      | .realization => .realization
    for alternative in request.alternatives do
      let some call := offers.callFor request.id alternative.id | return none
      let some target ← policy.select request alternative call.val | return none
      unless target.request == request.id && target.alternative == alternative.id &&
          target.selection.worker == alternative.machine && target.selection.kind == kind do
        return none
      selected := selected.push target
  return some selected

/-- Compare every alternative of the incumbent work using the same planner.
Each comparison draws its own challenge, even on retry or replica handoff.
Challenge uniqueness is assumed. Failure of this optional step leaves the
validated incumbent available. The grant authority still checks submission. -/
public def refine (policy : Policy OperationId Claimant Descriptor)
    (lineage : Option LedgerLineage) (pool : String)
    (planner : Snapshot → IO (Except String Snapshot.Plan)) :
    OfferedRefinement OperationId Claimant Descriptor := fun offers incumbent => do
  if incumbent.selected.isEmpty then return .disabled
  let some authority := lineage | return .unavailable
  try
    authority.verify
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
    let forecast := feed.report.forecast snapshot.id (some acquired)
    match prepared : PhaseAdvice.prepare snapshot incumbent forecast with
    | .error _ => return .unavailable
    | .ok comparison =>
      let some projected := comparison.projection | return .unavailable
      let valid := feed.report.forecastGuard.accepts snapshot.id
      let before ← policy.clock
      unless acquired ≤ before && valid before do return .unavailable
      let reply ← planner projected
      authority.verify
      let after ← policy.clock
      unless before ≤ after && valid after do return .unavailable
      return .compared comparison ⟨forecast, prepared⟩ reply.toOption
  catch _ => return .unavailable

end Hydra.Controller.Planning.Measured
