module

public import HydraPlanning.Planning.Measured
import all HydraPlanning.Planning.Measured
import all HydraForecast.PhaseAdvice
import all HydraForecast.RecordingForecast.Coverage
import HydraFoundation.EST
import HydraPlacementLaws.RecordingForecast.Selection
import all Init.System.ST
import all Init.System.IO

/-! A changed placement from the comparison shared by live observations
and recording files identifies the checked reply and the sampled times. -/

namespace Hydra.Controller.Planning.Measured

open Hydra.Scheduler
open Hydra.Completion (LedgerLineage)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {clock : IO Nat} {authority : LedgerLineage}
  {planner : Snapshot → IO (Except String Snapshot.Plan)}
  {snapshot : Snapshot} {incumbent : Snapshot.Plan} {report : PhaseTelemetry.Report}
  {acquired : Nat} {s t : Token} {advice : PhaseAdvice.Advice snapshot incumbent}

private theorem changed_compared {comparison : PhaseAdvice.Comparison} {projected : Snapshot}
    {reply : Except String Snapshot.Plan}
    (prepared : PhaseAdvice.prepare snapshot incumbent
      (report.forecast snapshot.id (some acquired)) = .ok comparison)
    (projection : comparison.projection = some projected)
    (changed : (PhaseAdvice.Advice.compared comparison ⟨_, prepared⟩ reply.toOption).result.1 ≠ incumbent) :
    ∃ plan, reply = .ok plan ∧ projected.validate plan = .ok () := by
  have same : comparison.incumbent = incumbent := by
    unfold PhaseAdvice.prepare at prepared
    split at prepared
    · contradiction
    cases prepared
    rfl
  unfold PhaseAdvice.Advice.result at changed
  split at changed
  · exact absurd rfl changed
  change PhaseAdvice.finish comparison reply.toOption ≠ incumbent at changed
  cases reply with
  | error _ => exact absurd ((PhaseAdvice.finish_none _).trans same) changed
  | ok plan =>
    refine ⟨plan, rfl, ?_⟩
    cases valid : projected.validate plan with
    | ok _ => rfl
    | error reason =>
      exact absurd ((PhaseAdvice.finish_rejected _ _ _ reason projection valid).trans same) changed

/-- A change requires a valid projected answer between clock readings,
successful lineage verification and a hard plan for the same ordered work.
The caller supplies acquisition time. The guard bounds the readings only when the
report declares an expiry. -/
public theorem changed_trace
    (run : compareReport clock authority planner snapshot incumbent report acquired s = .ok advice t)
    (changed : advice.result.1 ≠ incumbent) :
    snapshot.validate incumbent = .ok () ∧
    advice.result.1.selected.map Snapshot.Selection.requestId =
      incumbent.selected.map Snapshot.Selection.requestId ∧
    snapshot.validate advice.result.1 = .ok () ∧
    report.forecastGuard.accepts snapshot.id acquired = true ∧
    ∃ comparison projected before plan after u v w,
      PhaseAdvice.prepare snapshot incumbent
        (report.forecast snapshot.id (some acquired)) = .ok comparison ∧
      comparison.projection = some projected ∧
      clock s = .ok before u ∧ acquired ≤ before ∧
      report.forecastGuard.accepts snapshot.id before = true ∧
      planner projected u = .ok (.ok plan) v ∧ projected.validate plan = .ok () ∧
      authority.verify v = .ok () w ∧ clock w = .ok after t ∧ before ≤ after ∧
      report.forecastGuard.accepts snapshot.id after = true ∧
      advice.result.1 = PhaseAdvice.finish comparison (some plan) := by
  have unavailable : advice ≠ .unavailable := by
    rintro rfl
    exact changed PhaseAdvice.Advice.unavailable_plan
  generalize action : compareReport clock authority planner snapshot incumbent report acquired = io at run
  unfold compareReport at action
  dsimp only at action
  split at action
  · subst io
    cases run
    contradiction
  rename_i comparison prepared
  split at action
  swap
  · subst io
    cases run
    contradiction
  rename_i projected projection
  subst io
  obtain ⟨before, u, first, rest⟩ := EST.bind_ok.mp run
  split at rest
  swap
  · cases rest
    contradiction
  rename_i accepted
  obtain ⟨reply, v, planned, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨_, w, verified, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨after, _, last, rest⟩ := EST.bind_ok.mp rest
  split at rest
  swap
  · cases rest
    contradiction
  rename_i confirmed
  cases rest
  obtain ⟨plan, rfl, validates⟩ := changed_compared prepared projection changed
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted confirmed
  have valid : snapshot.validate incumbent = .ok () := by
    unfold PhaseAdvice.prepare at prepared
    split at prepared
    · contradiction
    assumption
  have applicable : report.forecastGuard.accepts snapshot.id acquired = true := by
    by_contra bad
    have rejected : report.forecastGuard.acceptsAt? snapshot.id (some acquired) = false := by
      simpa only [ForecastGuard.acceptsAt?, Option.isSome_some, Bool.or_true, Bool.true_and,
        Option.getD_some] using Bool.eq_false_iff.mpr bad
    obtain ⟨_, checked, missing, _⟩ := report.prepare_rejected _ _ _ valid rejected
    rw [prepared] at checked
    cases checked
    rw [projection] at missing
    contradiction
  refine ⟨valid, ?_, ?_, applicable, comparison, projected, before, plan, after, u, v, w,
    prepared, projection, first, accepted.1, accepted.2, planned, validates, verified, last,
    confirmed.1, confirmed.2, ?_⟩
  · exact (PhaseAdvice.Advice.result_refines _ valid).1
  · exact (PhaseAdvice.Advice.result_refines _ valid).2
  · unfold PhaseAdvice.Advice.result at changed ⊢
    split
    · split at changed <;> contradiction
    · rfl

variable {mode : RecordingForecast.Coverage} {onRefusal : RecordingForecast.Refusal → BaseIO Unit}
  {feed : RecordingForecast.Report}

/-- Refusing a projection runs only the reporting continuation. -/
public theorem coverage_refused {cause : RecordingForecast.Refusal}
    (refused : feed.checkCoverage mode = .error cause) :
    compareCovered mode onRefusal clock authority planner snapshot incumbent feed acquired =
      (do onRefusal cause; return .unavailable) := by
  simp only [compareCovered, refused]

/-- Even one failed recording selection precludes both comparison modes.
The observer sees the loss of all common dimensions. -/
public theorem coverage_missing {projectedAt : Nat} {config : RecordingForecast.Config}
    {history : Array Hydra.Usage.PhaseRecording.Recording} {offer : RecordingForecast.Offer}
    {reason : String}
    (member : offer ∈ config.offers)
    (missing : offer.selection.select history config.cutMs = .error reason)
    (projected : RecordingForecast.project config history projectedAt = .ok feed) :
    compareCovered mode onRefusal clock authority planner snapshot incumbent feed acquired =
      (do onRefusal .noCommon; return .unavailable) := by
  apply coverage_refused
  simp [RecordingForecast.Report.checkCoverage,
    (RecordingForecast.project_missing member missing projected).1]

/-- An actual placement change requires the coverage chosen by the caller
and comes from the ordinary checked comparison on this same report. -/
public theorem coverage_of_change
    (run : compareCovered mode onRefusal clock authority planner snapshot incumbent feed acquired s =
      .ok advice t)
    (changed : advice.result.1 ≠ incumbent) :
    feed.report.resources ≠ #[] ∧
    (mode = .complete → feed.report.resources.map (·.name) = feed.required) ∧
    compareReport clock authority planner snapshot incumbent feed.report acquired s = .ok advice t := by
  cases check : feed.checkCoverage mode with
  | error cause =>
    rw [coverage_refused check] at run
    obtain ⟨_, _, _, done⟩ := EST.bind_ok.mp run
    cases done
    exact absurd PhaseAdvice.Advice.unavailable_plan changed
  | ok _ =>
    obtain ⟨available, complete⟩ := (feed.checkCoverage_iff mode).mp check
    exact ⟨available, complete, by simpa only [compareCovered, check] using run⟩

end Hydra.Controller.Planning.Measured
