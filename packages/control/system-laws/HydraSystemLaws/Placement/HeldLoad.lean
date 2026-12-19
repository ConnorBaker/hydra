module

public import HydraPlanning.HeldLoad
import all HydraSystemLaws.Placement.RecordingForecast.Rate
import all HydraPlanning.HeldLoad
import all HydraPlanning.PhaseTelemetry.Metric
import all HydraMetering.PhaseAccounting
import all HydraMetering.PhaseSampler
public import HydraMeteringLaws.PhaseAccounting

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

private theorem cpu_pair_iff (s : Sample) (v : Nat) :
    (∃ p, PhaseSampler.interval s.first s.last = some p ∧ pointValue p .cpuMilli = some v) ↔
      s.first.incarnation = s.last.incarnation ∧ s.first.clockUsec < s.last.clockUsec ∧
      ∃ start delta, s.first.cpuUsec = some start ∧ s.last.cpuUsec = some (start + delta) ∧
        ∀ rate, v ≤ rate ↔ delta * 1000 ≤ rate * (s.last.clockUsec - s.first.clockUsec) := by
  constructor
  · rintro ⟨p, step, value⟩
    obtain ⟨same, later, _⟩ := PhaseAccounting.checked step
    exact ⟨same, later, measured (s := s) step value⟩
  · rintro ⟨same, later, start, delta, initial, final, least⟩
    have existsPoint : ∃ p, PhaseSampler.interval s.first s.last = some p := by
      simp [PhaseSampler.interval, same, later, guard]
    obtain ⟨p, step⟩ := existsPoint
    obtain ⟨_, _, elapsed, counter⟩ := PhaseAccounting.checked step
    have used := (counter delta).mpr ⟨start, initial, final⟩
    have duration : 0 < p.runningUsec := by omega
    have bounds (rate : Nat) :
        (∃ n, pointValue p .cpuMilli = some n ∧ n ≤ rate) ↔ v ≤ rate := by
      rw [RecordingForecast.pointValue_le_iff, least, ← elapsed, Nat.add_sub_cancel_left]
      simp [RecordingForecast.Bounds, duration, used]
    obtain ⟨n, value, upper⟩ := (bounds v).mpr le_rfl
    have lower := (bounds n).mp ⟨n, value, le_rfl⟩
    exact ⟨p, step, by rwa [Nat.le_antisymm lower upper]⟩

/-- For a single binding and sample on the requested worker, characterize
the CPU prediction directly from the inputs. A zero budget for age or
persistence cannot supply a positive-width prediction. -/
public theorem cpu_cell_iff {c : Config} {samples : Array Sample} {budget : Budget}
    {b : Binding} {s : Sample} {i v : Nat} (cpu : budget.metric = .cpuMilli)
    (bound : c.plan.bindings.filter (·.expected.worker == budget.worker) = #[b])
    (read : samples.filter (·.meter.worker == budget.worker) = #[s]) :
    (held c samples budget)[i]? = some (some v) ↔
      i < c.slots ∧ s.meter = b.expected ∧
      s.first.incarnation = b.expected.incarnation ∧
      s.last.incarnation = b.expected.incarnation ∧
      (∀ field ∈ [b.expected.worker, b.expected.scope.provider, b.expected.scope.identity,
        b.expected.incarnation, b.expected.clockId], field.trimAscii.isEmpty = false) ∧
      (∀ other ∈ c.plan.bindings, other.expected.worker ≠ budget.worker →
        b.expected.clockId = other.expected.clockId →
        b.expected.scope.provider = other.expected.scope.provider →
        b.expected.scope.identity ≠ other.expected.scope.identity ∧
          b.expected.incarnation ≠ other.expected.incarnation) ∧
      b.expected.scope.domain = budget.measurement.domain ∧
      s.first.clockUsec < s.last.clockUsec ∧
      c.plan.cutMs ≤ c.plan.originMs ∧ 0 < c.slotUsec ∧
      s.last.clockUsec ≤ b.cutUsec ∧ b.cutUsec ≤ s.first.clockUsec + b.maxAgeUsec ∧
      b.cutUsec + (c.plan.originMs - c.plan.cutMs) * 1000 + (i + 1) * c.slotUsec ≤
        s.last.clockUsec + b.persistUsec ∧
      ∃ start delta, s.first.cpuUsec = some start ∧ s.last.cpuUsec = some (start + delta) ∧
        ∀ rate, v ≤ rate ↔ delta * 1000 ≤ rate * (s.last.clockUsec - s.first.clockUsec) := by
  rw [cell_eq_some_iff]
  have parse {o : Observation} : observe c.plan samples budget = some o ↔
      s.meter = b.expected ∧ s.first.incarnation = b.expected.incarnation ∧
      (∀ field ∈ [b.expected.worker, b.expected.scope.provider, b.expected.scope.identity,
        b.expected.incarnation, b.expected.clockId], field.trimAscii.isEmpty = false) ∧
      (∀ other ∈ c.plan.bindings, other.expected.worker ≠ budget.worker →
        b.expected.clockId = other.expected.clockId →
        b.expected.scope.provider = other.expected.scope.provider →
        b.expected.scope.identity ≠ other.expected.scope.identity ∧
          b.expected.incarnation ≠ other.expected.incarnation) ∧
      b.expected.scope.domain = budget.measurement.domain ∧
      ∃ p v, PhaseSampler.interval s.first s.last = some p ∧ pointValue p .cpuMilli = some v ∧
        (⟨b, s.first.clockUsec, s.last.clockUsec, v⟩ : Observation) = o := by
    delta observe
    rw [bound, read]
    refine Option.bind_eq_some_iff.trans ?_
    have members (p : Binding → Prop) : (∀ x ∈ c.plan.bindings, p x) ↔
        ∀ i (h : i < c.plan.bindings.size), p c.plan.bindings[i] := by
      exact ⟨fun all i h => all _ (Array.getElem_mem h), fun all x hx => by
        obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp hx
        exact all i h⟩
    simp [cpu, aliases, guard, Option.bind_eq_some_iff, Array.getLit, members, and_assoc]
  simp [parse, cpu_pair_iff]
  intro _
  grind only
end Hydra.Scheduler.HeldLoad
