module

public import HydraPlanning.RecordingForecast.RetainedCpu
public import HydraSystemLaws.Placement.RecordingForecast.Cpu
import all HydraPlanning.RecordingForecast.RetainedCpu

namespace Hydra.Scheduler.RecordingForecast

open Hydra.Usage.PhaseRecording Hydra.Usage.PhaseProfile

variable {cfg : Config} {history : Array Recording} {historyReadAtMs comparisonAtMs : Nat}
  {mode : Coverage} {snapshot : Snapshot} {inc : Snapshot.Plan}
  {request alternative : String} {r : RetainedCpu}

private theorem success {ε α} {x : Except ε α} {y : α}
    (ok : x.toOption = some y) : x = .ok y := by
  cases x <;> simp_all [Except.toOption]

/-- The rate is taken from the named projected resource after the hard prefix. -/
public theorem RetainedCpu.rate_index {slot n : Nat} (ok : r.rate? slot = some n) :
    ∃ j, r.hardDimensions ≤ j ∧ ∃ h : j < r.projection.resources.size,
      r.projection.resources[j].name = PhaseTelemetry.name r.series.worker .cpuMilli slot ∧
      r.alternative.charges[j]? = some n := by
  simp [RetainedCpu.rate?, Option.bind_eq_some_iff] at ok
  obtain ⟨j, found, after, value⟩ := ok
  obtain ⟨h, name, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  exact ⟨j, after, h, beq_iff_eq.mp name, value⟩

/-- The CPU read belongs to the selected history and to an actual
alternative of the prepared comparison, with the exact hard prefix. -/
public theorem retainedCpu_source
    (ok : retainedCpu? cfg history historyReadAtMs mode snapshot inc
      comparisonAtMs request alternative = some r) :
    ∃ feed comparison job, project cfg history historyReadAtMs = .ok feed ∧
      feed.checkCoverage mode = .ok () ∧
      PhaseAdvice.prepare snapshot inc (feed.report.forecast snapshot.id (some comparisonAtMs)) =
        .ok comparison ∧ comparison.projection = some r.projection ∧
      job ∈ r.projection.requests ∧ job.id = request ∧
      r.alternative ∈ job.alternatives ∧ r.alternative.id = alternative ∧
      r.hardDimensions = snapshot.resources.size ∧
      r.offer ∈ cfg.offers ∧ r.offer.request = request ∧ r.offer.alternative = alternative ∧
      r.offer.selection.worker = r.alternative.machine ∧
      r.offer.selection.kind =
        (match job.kind with | .realization => .realization | .evaluation => .evaluation) ∧
      r.offer.selection.select history cfg.cutMs = .ok r.recording ∧
      r.series ∈ cfg.grid.series ∧ r.series.worker = r.offer.selection.worker ∧
      r.series.metric = .cpuMilli ∧ r.offer.offsetUsec + r.recording.offsetUsec = 0 ∧
      r.series.held.size = cfg.grid.slots ∧ 0 < cfg.grid.slots ∧
      (r.recording.profile.points.toList.map Point.runningUsec).sum =
        cfg.grid.slots * cfg.grid.slotUsec := by
  simp [retainedCpu?, Option.bind_eq_some_iff] at ok
  obtain ⟨feed, projected, coverage, cmp, prepared, projection, issued, job, found, alt, placed,
    offer, matched, row, selected, series, localSeries, aligned, slots, span, _, rfl⟩ := ok
  have covered : feed.checkCoverage mode = .ok () := by
    cases h : feed.checkCoverage mode <;> simp [h, Except.isOk, Except.toBool] at coverage ⊢
  have jobId := Array.find?_some found
  have altId := Array.find?_some placed
  have bound := Array.find?_some matched
  have target := Array.find?_some localSeries
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at jobId altId bound target
  refine ⟨feed, cmp, job, success projected, covered, success prepared, issued,
    Array.mem_of_find?_eq_some found, jobId, Array.mem_of_find?_eq_some placed, altId, rfl,
    Array.mem_of_find?_eq_some matched, bound.1.1.1, bound.1.1.2, bound.1.2, bound.2,
    success selected,
    Array.mem_of_find?_eq_some localSeries, target.1, target.2, ?_, slots.1, ?_, ?_⟩
  · simp [aligned]
  · exact slots.1 ▸ slots.2
  · exact slots.1 ▸ span

/-- Every checked slot survives at exactly the local recorded rate. The
area of the retained series bounds the CPU charge on the recovered scope
of this recording. The same peak rates may describe different totals. -/
public theorem retainedCpu_bound
    (ok : retainedCpu? cfg history historyReadAtMs mode snapshot inc
      comparisonAtMs request alternative = some r) :
    ∃ scope used, ∃ rate : Nat → Nat,
      r.recording.profile.scope = some scope ∧
      r.recording.profile.cpuFor scope .elapsed r.offer.selection.execution r.offer.selection.kind
        r.offer.selection.worker r.offer.selection.workKey = some used ∧
      (∀ i < cfg.grid.slots, r.rate? i = some (rate i) ∧
        (r.offer.recordedCharges cfg.grid r.recording historyReadAtMs r.series)[i]? = some (.ok (rate i))) ∧
      used * 1000 ≤ ∑ i ∈ Finset.range cfg.grid.slots, rate i * cfg.grid.slotUsec := by
  simp [retainedCpu?, Option.bind_eq_some_iff, -Array.size_range] at ok
  obtain ⟨_, _, _, _, _, projection, _, _, _, alt, _, offer, _, row, selected, series, localSeries,
    aligned, slots, span, cells, rfl⟩ := ok
  let result : RetainedCpu := ⟨offer, row, series, projection, alt, snapshot.resources.size⟩
  let rate := fun i => (result.rate? i).getD 0
  have target := Array.find?_some localSeries
  simp only [Bool.and_eq_true, beq_iff_eq] at target
  have checked (i) (hi : i < series.held.size) :
      result.rate? i = some (rate i) ∧
      (offer.recordedCharges cfg.grid row historyReadAtMs series)[i]? = some (.ok (rate i)) := by
    obtain ⟨n, actual, good⟩ := (Option.any_eq_true ..).mp (cells i (by simpa using hi))
    have eq : rate i = n := by
      change result.rate? i = some n at actual
      simp [rate, actual]
    obtain ⟨e, entry, known⟩ := Option.bind_eq_some_iff.mp (beq_iff_eq.mp good)
    rw [eq]
    exact ⟨actual, entry.trans (congrArg some (success known))⟩
  obtain ⟨scope, used, scopeEq, cpu, le, _⟩ := Offer.cpu_bound (offer := offer)
    (success selected) cfg.grid historyReadAtMs series target.1 target.2 (by simp [aligned]) span
    slots.2 rate (fun i hi => (checked i hi).2)
  rw [← slots.1]
  exact ⟨scope, used, rate, scopeEq, cpu, checked, le⟩

open Hydra.Usage.PhaseSampler Hydra.Usage.PhaseAccounting

/-- Given the chain which produced these exact points, a successful check
implies CPU counter continuity and bounds the measured endpoint difference.
The history alone does not identify the original chain. -/
public theorem retainedCpu_counters {first last : Reading} {tail : List Reading}
    (ok : retainedCpu? cfg history historyReadAtMs mode snapshot inc
      comparisonAtMs request alternative = some r)
    (chain : Chain first tail r.recording.profile.points.toList last) :
    (first :: tail).IsChain Advances ∧
    ∃ start stop, first.cpuUsec = some start ∧ last.cpuUsec = some stop ∧ start ≤ stop ∧
      ∃ rate : Nat → Nat, (∀ i < cfg.grid.slots, r.rate? i = some (rate i)) ∧
        (stop - start) * 1000 ≤ ∑ i ∈ Finset.range cfg.grid.slots, rate i * cfg.grid.slotUsec := by
  obtain ⟨_, used, rate, _, exactUse, cells, area⟩ := retainedCpu_bound ok
  obtain ⟨_, _, _, _, _, _, _, _, advances, base, lo, hi⟩ :=
    (RetainedProfile.cpuFor_eq_some_iff _ _ _ _ _ _ _ chain used).mp exactUse
  refine ⟨advances, base, base + used, lo, hi, Nat.le_add_right .., rate,
    fun i valid => (cells i valid).1, ?_⟩
  simpa using area

end Hydra.Scheduler.RecordingForecast
