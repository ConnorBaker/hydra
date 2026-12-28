module

public import HydraPlanning.PhaseAdvice
public import HydraPlanning.PhaseTelemetry.Projection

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
  else
    let offers := report.offers.firstByKey fun o => (o.request, o.alternative, o.machine, o.kind)
    ⟨snapshotId, report.resources, fun request alternative =>
      offers[(request.id, alternative.id, alternative.machine, request.kind)]?.map (·.charges)⟩

/-- A fresh report supplies the first complete identity match. Even an
unvalidated report may repeat a request and placement on other machines. -/
public theorem Report.charge_accepted (report : Report) (id : String) (now : Option Nat)
    (accepted : report.forecastGuard.acceptsAt? id now = true)
    (request : Snapshot.Request) (alternative : Snapshot.Alternative) :
    (report.forecast id now).charge request alternative =
      (report.offers.find? fun o => o.request == request.id && o.alternative == alternative.id &&
        o.machine == alternative.machine && o.kind == request.kind).map (·.charges) := by
  simp [forecast, accepted, Array.getElem?_firstByKey, Bool.and_assoc]
  rfl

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
