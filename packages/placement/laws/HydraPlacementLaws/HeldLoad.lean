module

public import HydraForecast.HeldLoad
import all HydraPlacementLaws.RecordingForecast.Rate
import all HydraForecast.HeldLoad
import all HydraForecast.PhaseTelemetry.Metric
import all HydraMetering.PhaseAccounting
import all HydraMetering.PhaseSampler

/-! Read a competing-load prediction back to the measurements used by
the scheduler. Coverage, disjointness, meter continuity and the mapping
between clocks are supplied by the deployment. -/

namespace Hydra.Scheduler.HeldLoad

open Hydra.Usage PhaseTelemetry

private theorem measured {s : Sample} {p : Point} {m : Metric} {v : Nat}
    (step : PhaseSampler.interval s.first s.last = some p) (value : pointValue p m = some v) :
    match m with
    | .cpuMilli => ∃ start delta, s.first.cpuUsec = some start ∧
        s.last.cpuUsec = some (start + delta) ∧
        ∀ rate, v ≤ rate ↔ delta * 1000 ≤ rate * (s.last.clockUsec - s.first.clockUsec)
    | .runnableMilli => s.last.runnableMilli = some v
    | .memoryBytes => s.last.memoryBytes = some v := by
  cases m with
  | cpuMilli =>
    obtain ⟨_, _, elapsed, counter⟩ := PhaseAccounting.checked step
    have upper (rate : Nat) := RecordingForecast.pointValue_le_iff p rate
    simp [value, RecordingForecast.Bounds] at upper
    obtain ⟨positive, delta, used, _⟩ := (upper v).mp le_rfl
    obtain ⟨start, first, last⟩ := (counter delta).mp used
    refine ⟨start, delta, first, last, fun rate => ?_⟩
    rw [upper, ← elapsed, Nat.add_sub_cancel_left]
    simp [used, positive]
  | runnableMilli | memoryBytes =>
    unfold PhaseSampler.interval at step
    simp [guard] at step
    split at step
    · simp only [Option.bind_some, Option.some.injEq] at step
      subst p
      exact value
    · contradiction

/-- A known slot uses a unique binding and sample for this worker. CPU
is the least whole milli-thread bound on the measured interval average.
Gauges use the endpoint, with a shared memory basis for byte readings. -/
public theorem cell_measurement {c : Config} {samples : Array Sample} {budget : Budget} {i v : Nat}
    (known : (held c samples budget)[i]? = some (some v)) :
    ∃ b s, c.plan.bindings.filter (·.expected.worker == budget.worker) = #[b] ∧
      samples.filter (·.meter.worker == budget.worker) = #[s] ∧ s.meter = b.expected ∧
      s.first.incarnation = s.meter.incarnation ∧ s.last.incarnation = s.meter.incarnation ∧
      s.first.clockUsec < s.last.clockUsec ∧ s.meter.scope.domain = budget.measurement.domain ∧
      match budget.metric with
      | .cpuMilli => ∃ start delta, s.first.cpuUsec = some start ∧
          s.last.cpuUsec = some (start + delta) ∧
          ∀ rate, v ≤ rate ↔ delta * 1000 ≤ rate * (s.last.clockUsec - s.first.clockUsec)
      | .runnableMilli => s.last.runnableMilli = some v
      | .memoryBytes => s.last.memoryBytes = some v ∧ ∃ basis,
          s.meter.scope.memoryBasis = some basis ∧ budget.measurement.memoryBasis = some basis := by
  obtain ⟨_, o, found, _, _, _, _, _, rfl⟩ := (cell_eq_some_iff ..).mp known
  delta observe at found
  generalize c.plan.bindings.filter (·.expected.worker == budget.worker) = bs at found ⊢
  rcases bs with ⟨_ | ⟨b, _ | _⟩⟩ <;> try contradiction
  generalize samples.filter (·.meter.worker == budget.worker) = ss at found ⊢
  rcases ss with ⟨_ | ⟨s, _ | _⟩⟩ <;> try contradiction
  refine ⟨b, s, rfl, rfl, ?_⟩
  obtain ⟨_, check, found⟩ := Option.bind_eq_some_iff.mp found
  simp [guard, Option.bind_eq_some_iff, Array.getLit] at check found
  obtain ⟨_, _, domain, read⟩ := found
  have fromPair :
      (budget.metric = .memoryBytes → ∃ basis, b.expected.scope.memoryBasis = some basis ∧
        budget.measurement.memoryBasis = some basis) ∧
      ∃ p, PhaseSampler.interval s.first s.last = some p ∧ pointValue p budget.metric = some o.value := by
    split at read
    · simp [Option.bind_eq_some_iff, Option.isSome_iff_exists] at read
      obtain ⟨⟨⟨basis, provided⟩, same⟩, p, step, _, result, rfl⟩ := read
      exact ⟨fun _ => ⟨basis, provided, same.symm.trans provided⟩, p, step, result⟩
    · rename_i different
      simp [Option.bind_eq_some_iff] at read
      obtain ⟨p, step, _, result, rfl⟩ := read
      exact ⟨fun h => (different h).elim, p, step, result⟩
  obtain ⟨basis, p, step, result⟩ := fromPair
  obtain ⟨same, positive, _⟩ := PhaseAccounting.checked step
  refine ⟨check.1, ?_⟩
  rw [check.1]
  refine ⟨check.2, same.symm.trans check.2, positive, domain, ?_⟩
  cases metric : budget.metric <;> rw [metric] at result <;>
    have data := measured (s := s) step result
  · exact data
  · exact data
  · exact ⟨data, basis metric⟩

/-- In a supported CPU slot, zero means the counter was present at both
ends and unchanged. This says nothing about load after the last reading. -/
public theorem cpu_zero_iff {c : Config} {samples : Array Sample} {budget : Budget} {i v : Nat}
    (known : (held c samples budget)[i]? = some (some v)) (cpu : budget.metric = .cpuMilli)
    {s : Sample} (present : s ∈ samples) (worker : s.meter.worker = budget.worker) :
    v = 0 ↔ ∃ n, s.first.cpuUsec = some n ∧ s.last.cpuUsec = some n := by
  obtain ⟨_, actual, _, readings, _, _, _, _, _, measurement⟩ := cell_measurement known
  have selected : s ∈ samples.filter (·.meter.worker == budget.worker) := Array.mem_filter.mpr
    ⟨present, beq_iff_eq.mpr worker⟩
  rw [readings] at selected
  have same : s = actual := by simpa using selected
  subst actual
  rw [cpu] at measurement
  obtain ⟨start, delta, first, last, bound⟩ := measurement
  simpa [first, last, Nat.mul_eq_zero] using bound 0

end Hydra.Scheduler.HeldLoad
