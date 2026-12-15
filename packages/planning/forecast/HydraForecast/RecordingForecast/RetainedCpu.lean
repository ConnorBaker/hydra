module

public import HydraForecast.RecordingForecast.Coverage
public import HydraForecast.PhaseTelemetry.Advice

/-! Check one worker's CPU series in the actual comparison snapshot.
Reconstruct the projection from one supplied history without reading the
files again. This diagnostic does not change scheduling policy. -/

namespace Hydra.Scheduler.RecordingForecast

open Hydra.Usage.PhaseRecording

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

/-- Locate one worker-local slot after the hard resource prefix. -/
public def RetainedCpu.rate? (r : RetainedCpu) (slot : Nat) : Option Nat := do
  let name := PhaseTelemetry.name r.series.worker .cpuMilli slot
  let j ← r.projection.resources.findIdx? (·.name == name)
  guard (r.hardDimensions ≤ j)
  r.alternative.charges[j]?

/-- Require the entire recording to start at the grid origin, tile the grid
and survive common projection with the original rates. A measured zero is
valid. Missing input, a missing dimension or missing time coverage fails.
Supply the history read time to project and the comparison acquisition
time to forecast, as in the scheduler. Each slot searches the projected
resource array, so use bounded grids for this diagnostic. -/
public def retainedCpu? (cfg : Config) (history : Array Recording) (historyReadAtMs : Nat)
    (mode : Coverage) (snapshot : Snapshot) (incumbent : Snapshot.Plan) (comparisonAtMs : Nat)
    (request alternative : String) : Option RetainedCpu := do
  let feed ← (project cfg history historyReadAtMs).toOption
  guard (feed.checkCoverage mode).isOk
  let forecast := feed.report.forecast snapshot.id (some comparisonAtMs)
  let comparison ← (PhaseAdvice.prepare snapshot incumbent forecast).toOption
  let projection ← comparison.projection
  let job ← projection.requests.find? (·.id == request)
  let alt ← job.alternatives.find? (·.id == alternative)
  let kind : Hydra.Usage.PhaseProfile.Kind := match job.kind with
    | .realization => .realization
    | .evaluation => .evaluation
  let offer ← cfg.offers.find? (fun o => o.request == request && o.alternative == alternative &&
    o.selection.worker == alt.machine && decide (o.selection.kind = kind))
  let recording ← (offer.selection.select history cfg.cutMs).toOption
  let series ← cfg.grid.series.find? fun s =>
    s.worker == offer.selection.worker && s.metric == .cpuMilli
  guard (offer.offsetUsec + recording.offsetUsec = 0)
  guard (series.held.size = cfg.grid.slots ∧ 0 < series.held.size)
  guard ((recording.profile.points.toList.map (·.runningUsec)).sum =
    series.held.size * cfg.grid.slotUsec)
  let r : RetainedCpu := ⟨offer, recording, series, projection, alt, snapshot.resources.size⟩
  let localRates := offer.recordedCharges cfg.grid recording historyReadAtMs series
  guard ((Array.range series.held.size).all fun i =>
    (r.rate? i).any fun n => (localRates[i]?.bind Except.toOption) == some n)
  return r

end Hydra.Scheduler.RecordingForecast
