module

public import HydraForecast.PhaseAdvice
public import HydraForecast.PhaseTelemetry.Projection

/-! Interpret a telemetry report as advice for a particular placement observation. -/

namespace Hydra.Scheduler.PhaseTelemetry

open Hydra.Usage.PhaseProfile

/-- Check the declaration for this observation at conversion time. A declared
expiry requires the caller's current Unix time in milliseconds. Missing time
or a failed check makes comparison unavailable. The pure forecast carries no
clock, so convert again for each use. -/
public def Report.forecast (report : Report) (snapshotId : String)
    (nowMs : Option Nat := none) : PhaseAdvice.Forecast :=
  if !report.forecastGuard.acceptsAt? snapshotId nowMs then
    ⟨snapshotId, #[], fun _ _ => none⟩
  else ⟨snapshotId, report.resources, fun request alternative => do
    let kind : Kind := match request.kind with
      | .evaluation => .evaluation
      | .realization => .realization
    let offer ← report.offers.find? fun offer => offer.request == request.id &&
      offer.alternative == alternative.id && offer.machine == alternative.machine && offer.kind == kind
    return offer.charges⟩

/-- A rejected report cannot change a checked plan for this snapshot,
even if a planner supplies a reply without a comparison snapshot. -/
public theorem Report.prepare_rejected (report : Report) (snapshot : Snapshot)
    (incumbent : Snapshot.Plan) (nowMs : Option Nat)
    (valid : snapshot.validate incumbent = .ok ())
    (rejected : report.forecastGuard.acceptsAt? snapshot.id nowMs = false) :
    ∃ comparison,
      PhaseAdvice.prepare snapshot incumbent (report.forecast snapshot.id nowMs) = .ok comparison ∧
      comparison.projection = none ∧
      ∀ reply, PhaseAdvice.finishObserved comparison reply = (incumbent, .unavailable) := by
  apply PhaseAdvice.prepare_empty_dimensions snapshot incumbent _ valid
  simp [forecast, rejected]

end Hydra.Scheduler.PhaseTelemetry
