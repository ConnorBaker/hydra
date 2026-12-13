module

public import Hydra.Scheduler.RecordingForecast
import Std.Data.HashSet.Lemmas

/-! A comparison can rely on the common measured slots alone or require
every configured metric slot on the workers with offers. The policy acts
on generated reports before scheduling. It never inserts a charge. -/

namespace Hydra.Scheduler.RecordingForecast

/-- How much of the configured grid must survive common projection. -/
public inductive Coverage where
  /-- Use the nonempty set of retained dimensions. -/
  | common
  /-- Require the entire ordered grid on offered destinations. -/
  | complete
  deriving DecidableEq, Repr

/-- No requested mode keeps the consumer's default. An unknown or null
mode cannot authorize comparison on a smaller grid. -/
public def Coverage.parse (raw : Lean.Json) : Except String (Option Coverage) := do
  match (← raw.getObj?).get? "coverage" with
  | none => return none
  | some (.str "common") => return some .common
  | some (.str "complete") => return some .complete
  | _ => throw "recording coverage must be common or complete"

/-- Why the projected report could not be used under a coverage policy. -/
public inductive Refusal where
  /-- The projection retained no dimensions, including when a recording is missing. -/
  | noCommon
  /-- The retained grid differs from the required grid. Counts are diagnostic. -/
  | incomplete (required available : Nat)
  deriving DecidableEq, BEq, Repr

/-- Public diagnostics describe the grid without naming private offers. -/
public def Refusal.message : Refusal → String
  | .noCommon => "no common recording dimensions"
  | .incomplete required available =>
    s!"incomplete recording grid ({available} retained, {required} required)"

/-- All requested worker, metric and slot names in grid order. Ignore
series for workers without offers, as in the common projection. -/
public def Report.required (feed : Report) : Array String :=
  let workers := Std.HashSet.ofList (feed.report.offers.toList.map (·.machine))
  feed.report.series.flatMap fun series =>
    if workers.contains series.worker then
      (Array.range feed.report.slots).map (PhaseTelemetry.name series.worker series.metric)
    else #[]

/-- Check the retained names themselves so a repeated slot cannot stand
in for a missing one. Recording selection and measurement validation are
the responsibility of the projection producing this report. -/
public def Report.checkCoverage (feed : Report) (mode : Coverage) : Except Refusal Unit :=
  if feed.report.resources.isEmpty then .error .noCommon
  else match mode with
  | .common => .ok ()
  | .complete =>
    let required := feed.required
    if feed.report.resources.map (·.name) = required then .ok ()
    else .error (.incomplete required.size feed.report.resources.size)

/-- Exact coverage criteria for the same generated report. -/
public theorem Report.checkCoverage_iff (feed : Report) (mode : Coverage) :
    feed.checkCoverage mode = .ok () ↔
      feed.report.resources ≠ #[] ∧
      (mode = .complete → feed.report.resources.map (·.name) = feed.required) := by
  cases mode <;> simp [checkCoverage]
  split <;> simp_all

/-- Series for unoffered workers do not block a complete comparison. -/
public theorem Report.mem_required_iff (feed : Report) (name : String) :
    name ∈ feed.required ↔
      ∃ series ∈ feed.report.series,
        (∃ offer ∈ feed.report.offers, offer.machine = series.worker) ∧
        ∃ slot < feed.report.slots, PhaseTelemetry.name series.worker series.metric slot = name := by
  simp only [required, Array.mem_flatMap]
  refine exists_congr fun series => and_congr_right fun _ => ?_
  split <;> simp_all

end Hydra.Scheduler.RecordingForecast
