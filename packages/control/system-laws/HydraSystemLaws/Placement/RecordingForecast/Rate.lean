module

public import HydraPlanningFiles.RecordingForecast
import all HydraPlanning.RecordingForecast
public import HydraMetering.PhaseAlignment
public import HydraMetering.PhaseAccounting
import all HydraMetering.PhaseAccounting
import all HydraPlanningFiles.RecordingForecast
import all HydraPlanning.PhaseTelemetry.Metric
import all HydraPlanning.PhaseTelemetry.Projection
import all HydraMetering.PhaseAlignment
public import HydraMeteringLaws.PhaseAccounting

/-! What does an advisory CPU slot say about the measured work? A positive
interval determines the least whole milli-thread bound on its observed
average. The local slot uses the least common bound for every intersecting
interval, before unsupported dimensions are dropped across workers. -/

namespace Hydra.Scheduler.RecordingForecast

open Hydra.Usage.PhaseAlignment Hydra.Scheduler.PhaseTelemetry

/-- The bound covers the entire increment over the measured duration.
A missing increment or a zero duration supplies no such observation. -/
public def Bounds (p : Point) (rate : Nat) : Prop :=
  0 < p.runningUsec ∧ ∃ used, p.cpuUsec = some used ∧ used * 1000 ≤ rate * p.runningUsec

/-- The executable rounding convention is exactly the least integer
milli-thread bound on this interval's CPU average. -/
public theorem pointValue_le_iff (p : Point) (rate : Nat) :
    (∃ n, pointValue p .cpuMilli = some n ∧ n ≤ rate) ↔ Bounds p rate := by
  by_cases duration : 0 < p.runningUsec
  · cases measured : p.cpuUsec with
    | none => simp [pointValue, Bounds, measured]
    | some used =>
      simp [pointValue, Bounds, measured, duration, Nat.ne_of_gt duration, guard,
        Nat.div_le_iff_le_mul duration]
      omega
  · have zero := Nat.eq_zero_of_not_pos duration
    simp [pointValue, Bounds, zero, guard]

/-- Which integer rates cover every measured point that contributes
to this slot? An empty intersection would make this set uninformative. -/
public def rates (points : Array Point) (offset start width : Nat) : Set Nat :=
  {rate | ∀ p, Overlaps points.toList offset start width p → Bounds p rate}

/-- Full coverage and an attained least bound characterize every known
CPU slot, including a measured zero. The lengths are the full lengths
of the overlapping intervals even if the slot clips their endpoints. -/
public theorem cpu_estimate_iff (points : Array Point) (offset start width rate : Nat) :
    estimate points (fun p => pointValue p .cpuMilli) offset start width = some rate ↔
      0 < width ∧ offset ≤ start ∧ (∀ p ∈ points, 0 < p.runningUsec) ∧
      start + width ≤ offset + (points.toList.map Hydra.Usage.PhaseProfile.Point.runningUsec).sum ∧
      (∃ p, Overlaps points.toList offset start width p) ∧
      IsLeast (rates points offset start width) rate := by
  rw [estimate_eq_some_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨p, hit, value⟩, upper⟩
    refine ⟨⟨p, hit⟩, fun q h => (pointValue_le_iff q rate).mp (upper q h), ?_⟩
    intro other bound
    obtain ⟨n, eq, small⟩ := (pointValue_le_iff p other).mpr (bound p hit)
    exact Option.some.inj (eq.symm.trans value) ▸ small
  · rintro ⟨⟨p, hit⟩, all, least⟩
    have bounded := fun q h => (pointValue_le_iff q rate).mpr (all q h)
    refine ⟨?_, bounded⟩
    by_contra none
    have smaller : rate - 1 ∈ rates points offset start width := by
      intro q h
      obtain ⟨n, value, le⟩ := bounded q h
      have different : n ≠ rate := fun eq => none ⟨q, h, eq ▸ value⟩
      exact (pointValue_le_iff q _).mp ⟨n, value, by omega⟩
    have low : rate ≤ rate - 1 := least smaller
    obtain ⟨n, value, le⟩ := bounded p hit
    exact none ⟨p, hit, by rwa [show rate = n by omega]⟩

/-- An interval average can miss demand in a clipped slot. The same 10
units of CPU over 20 units of time can yield different first-slot charges
if a reading at the boundary exposes a burst. -/
public theorem sampling_hides_burst :
    let whole : Array Point := #[⟨20, some 10, none, none⟩]
    let split : Array Point := #[⟨10, some 10, none, none⟩, ⟨10, some 0, none, none⟩]
    let cpu := fun p => pointValue p .cpuMilli
    estimate whole cpu 0 0 10 = some 500 ∧ estimate split cpu 0 0 10 = some 1000 ∧
      estimate whole cpu 0 10 10 = some 500 ∧ estimate split cpu 0 10 10 = some 0 := by
  decide

open Hydra.Usage.PhaseRecording (Recording)
open Hydra.Usage.PhaseProfile (Clock Domain)

/-- A CPU series compares like clocks and populations. Provider names
and memory accounting bases are irrelevant to this particular check. -/
public def ComparableCpu (grid : Grid) (series : Series) (recording : Recording) : Prop :=
  (∃ clock, grid.clock = some clock ∧ recording.profile.clock = some clock) ∧
  ∃ expected actual, series.measurement = some expected ∧ recording.profile.scope = some actual ∧
    actual.domain = expected.domain

private theorem check_cpu (grid : Grid) (series : Series) (offer : Offer)
    (recording : Recording) (acq : Nat) (metric : series.metric = .cpuMilli) :
    let source := recording.profile
    checkMeasurement grid.clock series offer.observation
      ⟨source.citation, none, some source.execution, acq, source.points,
        source.clock, source.scope, source.kind⟩ = .ok () ↔ ComparableCpu grid series recording := by
  have clocks (a b : Clock) : (a == b) = true ↔ a = b := by cases a <;> cases b <;> decide
  have domains (a b : Domain) : (a == b) = true ↔ a = b := by cases a <;> cases b <;> decide
  simp only [checkMeasurement, ComparableCpu, metric, clocks, domains]
  cases gc : grid.clock <;> cases rc : recording.profile.clock <;>
    cases m : series.measurement <;> cases s : recording.profile.scope <;>
    simp [bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
  all_goals split_ifs <;> simp_all

/-- A successful local charge requires a compatible measurement and
a known estimate at the aligned slot, for any of the three metrics. -/
private theorem Offer.recorded_value_iff (offer : Offer) (grid : Grid) (recording : Recording)
    (acq : Nat) (series : Series) (slot value : Nat)
    (target : series.worker = offer.selection.worker) (valid : slot < series.held.size) :
    (offer.recordedCharges grid recording acq series)[slot]? = some (.ok value) ↔
    let source := recording.profile
    checkMeasurement grid.clock series offer.observation
      ⟨source.citation, none, some source.execution, acq, source.points,
        source.clock, source.scope, source.kind⟩ = .ok () ∧
      estimate source.points (fun p => pointValue p series.metric)
        (offer.offsetUsec + recording.offsetUsec) (slot * grid.slotUsec) grid.slotUsec =
        some value := by
  dsimp only
  simp only [Offer.recordedCharges, seriesCharges, target, bne_self_eq_false, Bool.false_eq_true,
    ite_false]
  generalize checkMeasurement _ _ _ _ = check
  cases check with
  | error => simp [valid]
  | ok =>
    simp only [sweep_eq_map, Array.getElem?_map, Array.getElem?_range, valid, ite_true,
      Option.map_some, true_and]
    split <;> simp_all

/-- A successful local slot has a measured witness. Every overlapping point
has a value, including when the reported peak is zero. Other workers'
dimensions use structural zeros and are outside this implication. -/
public theorem Offer.recorded_points {offer : Offer} {grid : Grid} {recording : Recording}
    {acq : Nat} {series : Series} {slot peak : Nat}
    (target : series.worker = offer.selection.worker) (valid : slot < series.held.size)
    (known : (offer.recordedCharges grid recording acq series)[slot]? = some (.ok peak)) :
    let hit := Overlaps recording.profile.points.toList (offer.offsetUsec + recording.offsetUsec)
      (slot * grid.slotUsec) grid.slotUsec
    (∃ p ∈ recording.profile.points, hit p ∧ pointValue p series.metric = some peak) ∧
      ∀ p, hit p → ∃ n, pointValue p series.metric = some n ∧ n ≤ peak := by
  have estimate := ((offer.recorded_value_iff grid recording acq series slot peak target valid).mp known).2
  obtain ⟨_, _, _, _, ⟨p, overlap, value⟩, bound⟩ := (estimate_eq_some_iff ..).mp estimate
  refine ⟨⟨p, ?_, overlap, value⟩, bound⟩
  obtain ⟨before, after, eq, _⟩ := overlap
  rw [← Array.mem_toList_iff, eq]
  simp

/-- At the target worker, a successful CPU cell in the projector's
series is exactly a compatible measurement and a known estimate at
the sum of the proposed and recorded offsets. -/
public theorem Offer.recorded_cpu_iff (offer : Offer) (grid : Grid) (recording : Recording)
    (acq : Nat) (series : Series) (slot rate : Nat)
    (target : series.worker = offer.selection.worker) (metric : series.metric = .cpuMilli)
    (valid : slot < series.held.size) :
    (offer.recordedCharges grid recording acq series)[slot]? = some (.ok rate) ↔
    ComparableCpu grid series recording ∧
      estimate recording.profile.points (fun p => pointValue p .cpuMilli)
        (offer.offsetUsec + recording.offsetUsec) (slot * grid.slotUsec) grid.slotUsec =
        some rate := by
  rw [offer.recorded_value_iff grid recording acq series slot rate target valid]
  dsimp only
  have compatible := check_cpu grid series offer recording acq metric
  dsimp only at compatible
  rw [compatible, metric]

open Hydra.Usage.PhaseSampler Hydra.Usage.PhaseAccounting

/-- For an actual sampler interval, the CPU bound tests the two recorded
counters and the elapsed time between them. A gap or a decrease cannot
supply a measured zero. The provider supplies counter and clock fidelity. -/
public theorem bounds_interval_iff {first last : Reading} {p : Point}
    (step : interval first last = some p) (rate : Nat) :
    Bounds p rate ↔ ∃ start used, first.cpuUsec = some start ∧
      last.cpuUsec = some (start + used) ∧
      used * 1000 ≤ rate * (last.clockUsec - first.clockUsec) := by
  have chain : Chain first [last] [p] last := .cons step (.nil last)
  have elapsed := chain.elapsed
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at elapsed
  have order := (List.isChain_cons_cons.mp chain.comparable).1.2
  have duration : last.clockUsec - first.clockUsec = p.runningUsec := by omega
  have measured (n : Nat) : p.cpuUsec = some n ↔
      ∃ start, first.cpuUsec = some start ∧ last.cpuUsec = some (start + n) := by
    have sum : cpuTotal [p] = p.cpuUsec := by
      simp [cpuTotal, charges, List.mapM_cons]
    rw [← sum, chain.cpu_exact]
    constructor
    · exact fun h => h.2.2
    · rintro ⟨start, a, b⟩
      exact ⟨by simp, List.isChain_cons_cons.mpr ⟨⟨start, n, a, b⟩, List.isChain_singleton _⟩,
        start, a, b⟩
  rw [duration, Bounds, and_iff_right (by omega : 0 < p.runningUsec)]
  simp only [measured]
  constructor
  · rintro ⟨used, ⟨start, a, b⟩, limit⟩
    exact ⟨start, used, a, b, limit⟩
  · rintro ⟨start, used, a, b, limit⟩
    exact ⟨used, ⟨start, a, b⟩, limit⟩

end Hydra.Scheduler.RecordingForecast
