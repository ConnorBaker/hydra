module

public import HydraPlanning.RecordingForecast.Coverage
public import HydraPlanning.PhaseTelemetry.Advice

/-! Check one worker's CPU series in the actual comparison snapshot.
Reconstruct the projection from one supplied history without reading the
files again. This diagnostic does not change scheduling policy. -/

namespace Hydra.Scheduler.RecordingForecast

open Hydra.Usage.PhaseRecording

/-- The first occurrence wins, even on an unchecked snapshot with duplicate names. -/
public def resourceIndex (snapshot : Snapshot) : Std.HashMap String (Snapshot.Resource × Nat) :=
  snapshot.resources.zipIdx.firstByKey (·.1.name)

/-- The selected input and the alternative carrying its checked rates. -/
public structure RetainedCpu where
  /-- Configured placement and event alignment. -/
  offer : Offer
  /-- The unique recording selected at the history cut. -/
  recording : Recording
  /-- Destination CPU series. -/
  series : PhaseTelemetry.Series
  /-- Second planner input, including the original hard dimensions. -/
  projection : Snapshot
  /-- Exact projected alternative, including charges in resource order. -/
  alternative : Snapshot.Alternative
  /-- Number of original hard dimensions preceding the forecast. -/
  hardDimensions : Nat
  private index : Std.HashMap String (Snapshot.Resource × Nat)
  private indexed : index = resourceIndex projection

/-- Locate one worker-local slot after the hard resource prefix. -/
public def RetainedCpu.rate? (r : RetainedCpu) (slot : Nat) : Option Nat := do
  let name := PhaseTelemetry.name r.series.worker .cpuMilli slot
  let j ← r.index[name]?.map (·.2)
  guard (r.hardDimensions ≤ j)
  r.alternative.charges[j]?

/-- Reuse one prepared comparison across all alternatives of this observation. -/
public structure CpuReplay where
  projection : Snapshot
  resources : Std.HashMap String (Snapshot.Resource × Nat)
  retainedCpu? : String → String → Option RetainedCpu

/-- Require the entire recording to start at the grid origin, tile the grid
and survive common projection with the original rates. A measured zero is
valid. Missing input, a missing dimension or missing time coverage fails.
Supply the history read time to project and the comparison acquisition
time to forecast, as in the scheduler. -/
public def replayCpu (cfg : Config) (rows : Array Recording) (historyReadAtMs : Nat)
    (mode : Coverage) (snapshot : Snapshot) (incumbent : Snapshot.Plan) (comparisonAtMs : Nat) :
    Option CpuReplay := do
  let history := byCitation rows
  let feed ← (project cfg history historyReadAtMs).toOption
  guard (feed.checkCoverage mode).isOk
  let forecast := feed.report.forecast snapshot.id (some comparisonAtMs)
  let comparison ← (PhaseAdvice.prepare snapshot incumbent forecast).toOption
  let projection ← comparison.projection
  let jobs := projection.requests.map fun job => (job, job.alternatives.firstByKey (·.id))
  let requests := jobs.firstByKey (·.1.id)
  let offers := cfg.offers.firstByKey fun o => (o.request, o.alternative, o.selection.worker, o.selection.kind)
  let metrics := cfg.grid.series.firstByKey fun s => (s.worker, s.metric)
  let index := resourceIndex projection
  return ⟨projection, index, fun request alternative => do
    let (job, alternatives) ← requests[request]?
    let alt ← alternatives[alternative]?
    let offer ← offers[(request, alternative, alt.machine, job.kind)]?
    let recording ← (offer.selection.select history cfg.cutMs).toOption
    let series ← metrics[(offer.selection.worker, PhaseTelemetry.Metric.cpuMilli)]?
    guard (offer.offsetUsec + recording.offsetUsec = 0)
    guard (series.held.size = cfg.grid.slots ∧ 0 < series.held.size)
    guard ((recording.profile.points.toList.map (·.runningUsec)).sum =
      series.held.size * cfg.grid.slotUsec)
    let r : RetainedCpu := ⟨offer, recording, series, projection, alt, snapshot.resources.size, index, rfl⟩
    let localRates := offer.recordedCharges cfg.grid recording historyReadAtMs series
    guard ((Array.range series.held.size).all fun i =>
      (r.rate? i).any fun n => (localRates[i]?.bind Except.toOption) == some n)
    return r⟩

end Hydra.Scheduler.RecordingForecast
