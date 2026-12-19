module

public import HydraSystemLaws.Placement.RecordingForecast.Rate
public import HydraSystemLaws.Placement.RecordingForecast.Selection
public import HydraMeteringLaws.ProfileCharge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import all HydraPlanning.PhaseTelemetry.Metric
import all HydraMetering.PhaseAccounting
import all HydraMetering.PhaseAlignment
import all HydraMetering.PhaseRecording
import all HydraMeteringLaws.ProfileCharge
import all HydraSystemLaws.Placement.RecordingForecast.Rate
public import HydraMeteringLaws.PhaseAccounting
import all HydraMeteringLaws.PhaseAccounting

/-! Compare an entire measured CPU increment with the planner's local
series, before eliminating unsupported dimensions. The grid tiles exactly
the observed span. The comparison does not extrapolate beyond it. -/

namespace Hydra.Scheduler.RecordingForecast

open Hydra.Usage.PhaseProfile Hydra.Usage.PhaseRecording
open Hydra.Usage.PhaseAccounting Hydra.Usage.PhaseAlignment
open Hydra.Scheduler.PhaseTelemetry (Grid Series)

-- Count each microsecond exactly once, even for an interval crossing a slot boundary.
private theorem grid_sum (slots width : Nat) (rate : Nat → Nat) :
    (∑ t ∈ Finset.range (slots * width), rate (t / width)) =
      ∑ i ∈ Finset.range slots, rate i * width := by
  induction slots with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    calc
      _ = ∑ _ ∈ Finset.range width, rate n := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (by
          rw [Nat.succ_mul]
          exact Nat.add_lt_add_left (Finset.mem_range.mp ht) _)]
      _ = _ := by simp [Nat.mul_comm]

private theorem point_sum (rate : Nat → Nat) {width d x start : Nat}
    (positive : 0 < d)
    (covered : ∀ t < d, x ≤ rate ((start + t) / width) * d) :
    let area := ∑ t ∈ Finset.range d, rate ((start + t) / width)
    x ≤ area ∧ (x = area ↔ ∀ t < d, x = rate ((start + t) / width) * d) := by
  intro area
  have compare (t) (ht : t ∈ Finset.range d) := covered t (Finset.mem_range.mp ht)
  have bound := Finset.sum_le_sum compare
  have tight := Finset.sum_eq_sum_iff_of_le compare
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, ← Finset.sum_mul, Nat.mul_comm d] at bound tight
  exact ⟨Nat.le_of_mul_le_mul_right bound positive, by
    simpa only [Nat.mul_left_inj (Nat.ne_of_gt positive), Finset.mem_range] using tight⟩

private theorem slot_at (t width : Nat) (w : 0 < width) :
    t / width * width ≤ t ∧ t < t / width * width + width :=
  ⟨Nat.div_mul_le_self t width, by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul w).mp (Nat.lt_succ_self _)⟩

private theorem tight_sums {a b c d : Nat} (le : a ≤ b) (lt : c ≤ d) (eq : a + c = b + d) :
    a = b ∧ c = d := by omega

private theorem profile_sum (rate : Nat → Nat) {width slots : Nat}
    (w : 0 < width) (points : List Point) (start : Nat)
    (positive : ∀ p ∈ points, 0 < p.runningUsec)
    (fits : start + (points.map Point.runningUsec).sum ≤ slots * width)
    (bound : ∀ i < slots, ∀ p, Overlaps points start (i * width) width p → Bounds p (rate i)) :
    let area := ∑ t ∈ Finset.range (points.map Point.runningUsec).sum, rate ((start + t) / width)
    ∃ used, charges points = some used ∧ used * 1000 ≤ area ∧
      (used * 1000 = area ↔ ∀ i < slots, ∀ p, Overlaps points start (i * width) width p →
        ∀ n, p.cpuUsec = some n → n * 1000 = rate i * p.runningUsec) := by
  induction points generalizing start with
  | nil => exact ⟨0, rfl, by simp, by simp [Overlaps]⟩
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_range_add, ← Nat.add_assoc] at fits ⊢
    have d := positive p (by simp)
    obtain ⟨y, known, rest, tight⟩ := ih (start + p.runningUsec)
      (fun q h => positive q (by simp [h])) fits (by
        intro i hi q h
        exact bound i hi q ((overlaps_cons ..).mpr (.inr h)))
    have cell (t : Nat) (ht : t < p.runningUsec) :=
      bound ((start + t) / width) ((Nat.div_lt_iff_lt_mul w).mpr (by omega)) p
        ((overlaps_cons ..).mpr (.inl ⟨rfl, by have := slot_at (start + t) width w; omega⟩))
    obtain ⟨x, value, _⟩ := (cell 0 d).2
    have part := point_sum rate (width := width) (x := x * 1000) (start := start) d (by
      intro t ht
      obtain ⟨n, eq, ok⟩ := (cell t ht).2
      rwa [← Option.some.inj (value.symm.trans eq)] at ok)
    refine ⟨x + y, Hydra.Usage.PhaseAccounting.charges_cons.mpr ⟨x, y, value, known, rfl⟩, ?_, ?_⟩
    · rw [Nat.add_mul]
      exact Nat.add_le_add part.1 rest
    rw [Nat.add_mul]
    constructor
    · intro eq i hi q hit n read
      obtain ⟨firstEq, restEq⟩ := tight_sums part.1 rest eq
      have first := part.2.mp firstEq
      have later := tight.mp restEq
      rcases (overlaps_cons ..).mp hit with ⟨rfl, l, r⟩ | h
      · have atSlot : (start + (i * width - start)) / width = i :=
          Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
        have exactAt := first (i * width - start) (by omega)
        rwa [atSlot, Option.some.inj (value.symm.trans read)] at exactAt
      · exact later i hi q h n read
    · intro every
      apply congrArg₂ (· + ·)
      · apply part.2.mpr
        intro t ht
        have := slot_at (start + t) width w
        apply every _ ((Nat.div_lt_iff_lt_mul w).mpr (by omega)) p _ x value
        exact (overlaps_cons ..).mpr (.inl ⟨rfl, by omega⟩)
      · exact tight.mpr fun i hi q h => every i hi q ((overlaps_cons ..).mpr (.inr h))

/-- A local CPU series tiling the selected recording bounds the measured
charge of that execution. Equality requires every intersecting interval
to have exactly the slot rate, without rounding. The statement concerns
the series before common dimensions or held load enter the comparison. -/
public theorem Offer.cpu_bound {offer : Offer} {recording : Recording}
    {history : Array Recording} {cut : Nat}
    (chosen : offer.selection.select history cut = .ok recording)
    (grid : Grid) (acquired : Nat) (series : Series)
    (target : series.worker = offer.selection.worker) (metric : series.metric = .cpuMilli)
    (aligned : offer.offsetUsec + recording.offsetUsec = 0)
    (span : (recording.profile.points.toList.map Point.runningUsec).sum =
      series.held.size * grid.slotUsec)
    (slots : 0 < series.held.size)
    (rate : Nat → Nat)
    (cells : ∀ i < series.held.size,
      (offer.recordedCharges grid recording acquired series)[i]? = some (.ok (rate i))) :
    let total := ∑ i ∈ Finset.range series.held.size, rate i * grid.slotUsec
    ∃ scope used, recording.profile.scope = some scope ∧
      recording.profile.cpuFor scope .elapsed offer.selection.execution offer.selection.kind
        offer.selection.worker offer.selection.workKey = some used ∧
      used * 1000 ≤ total ∧
      (used * 1000 = total ↔ ∀ i < series.held.size, ∀ p,
        Overlaps recording.profile.points.toList 0 (i * grid.slotUsec) grid.slotUsec p →
          ∀ n, p.cpuUsec = some n → n * 1000 = rate i * p.runningUsec) := by
  intro total
  have projected (i) (hi : i < series.held.size) :=
    (offer.recorded_cpu_iff grid recording acquired series i _ target metric hi).mp (cells i hi)
  have estimated (i) (hi : i < series.held.size) :=
    (cpu_estimate_iff ..).mp (aligned ▸ (projected i hi).2)
  obtain ⟨w, _, pos, _, _, _⟩ := estimated 0 slots
  obtain ⟨used, measured, le, eq⟩ := profile_sum rate (slots := series.held.size) w
    recording.profile.points.toList 0 (by simpa only [Array.mem_toList_iff] using pos)
    (by rw [Nat.zero_add, span]) fun i hi => (estimated i hi).2.2.2.2.2.1
  simp only [span, Nat.zero_add, grid_sum _ _ _] at le eq
  obtain ⟨valid, _, execution, worker, key, kind, _⟩ :=
    (Selection.check_ok_iff ..).mp (select_ok_iff.mp chosen).2
  obtain ⟨_, scope, _, scopeEq, _⟩ := (projected 0 slots).1.2
  have known : cpuTotal recording.profile.points.toList = some used := by
    cases list : recording.profile.points.toList with
    | nil => simp [list, slots.ne', w.ne'] at span
    | cons p ps => rw [list] at measured; exact measured
  refine ⟨scope, used, scopeEq, ?_, le, eq⟩
  cases validProfile : recording.profile.validate with
  | error => simp [Recording.validate, validProfile, bind, Except.bind] at valid
  | ok =>
    have clock : recording.profile.clock = some .elapsed := by
      by_contra gap
      simp [Recording.validate, validProfile, gap, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at valid
    simp [RetainedProfile.cpuFor, validProfile, scopeEq, clock, execution, worker, key, kind, known]

/-- Two slots can hide the difference between a known idle interval
and sustained use. A missing middle increment makes both estimates unknown. -/
public theorem same_rates_different_usage :
    let observe := fun middle : Option Nat =>
      let points : Array Point := #[⟨5, some 5, none, none⟩, ⟨10, middle, none, none⟩,
        ⟨5, some 5, none, none⟩]
      let rate := fun start => estimate points (fun p => PhaseTelemetry.pointValue p .cpuMilli)
        0 start 10
      (cpuTotal points.toList, rate 0, rate 10)
    observe (some 0) = (some 10, some 1000, some 1000) ∧
    observe (some 10) = (some 20, some 1000, some 1000) ∧
    observe none = (none, none, none) := by
  decide

open Hydra.Usage.PhaseSampler

-- A finite chain admits a common bound even when the counter starts above zero.
private theorem chain_bound {first last : Reading} {tail : List Reading} {points : List Point}
    (chain : Chain first tail points last) (known : (first :: tail).IsChain Advances) :
    ∃ rate, ∀ p ∈ points, Bounds p rate := by
  induction chain with
  | nil => exact ⟨0, by simp⟩
  | @cons a b _ _ p _ step _ ih =>
    obtain ⟨⟨start, used, ha, hb⟩, rest⟩ := List.isChain_cons_cons.mp known
    obtain ⟨rate, bound⟩ := ih rest
    refine ⟨max (used * 1000) rate, fun q mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · apply (bounds_interval_iff step _).mpr
      have lt := (checked step).2.1
      exact ⟨start, used, ha, hb,
        (le_max_left ..).trans (Nat.le_mul_of_pos_right _ (by omega))⟩
    · obtain ⟨pos, n, val, le⟩ := bound q later
      exact ⟨pos, n, val, le.trans (Nat.mul_le_mul_right _ (le_max_right ..))⟩

private theorem overlap_at {points : List Point} {left start width : Nat}
    (w : 0 < width) (before : left ≤ start)
    (inside : start < left + (points.map Point.runningUsec).sum) :
    ∃ p, Overlaps points left start width p := by
  induction points generalizing left with
  | nil => simp at inside; omega
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons] at inside
    by_cases hit : start < left + p.runningUsec
    · exact ⟨p, (overlaps_cons ..).mpr (.inl ⟨rfl, by omega, hit⟩)⟩
    obtain ⟨q, later⟩ := ih (left := left + p.runningUsec) (by omega) (by omega)
    exact ⟨q, (overlaps_cons ..).mpr (.inr later)⟩

/-- On a grid tiling the sampled elapsed span, every local CPU cell has a
rate exactly for compatible, aligned measurements with known nondecreasing
counters throughout. Held readings and common support are separate checks. -/
public theorem Offer.cpu_series_iff {offer : Offer} {recording : Recording}
    {history : Array Recording} {cut : Nat}
    (chosen : offer.selection.select history cut = .ok recording)
    {first last : Reading} {tail : List Reading}
    (chain : Chain first tail recording.profile.points.toList last)
    (grid : Grid) (acquired : Nat) (series : Series)
    (target : series.worker = offer.selection.worker) (metric : series.metric = .cpuMilli)
    (slots : 0 < series.held.size) (width : 0 < grid.slotUsec)
    (span : first.clockUsec + series.held.size * grid.slotUsec = last.clockUsec) :
    (∃ rate : Nat → Nat, ∀ i < series.held.size,
      (offer.recordedCharges grid recording acquired series)[i]? = some (.ok (rate i))) ↔
    ComparableCpu grid series recording ∧ offer.offsetUsec + recording.offsetUsec = 0 ∧
      (first :: tail).IsChain Advances := by
  have duration := Nat.add_left_cancel (chain.elapsed.trans span.symm)
  constructor
  · rintro ⟨rate, cells⟩
    obtain ⟨comp, est⟩ :=
      (offer.recorded_cpu_iff grid recording acquired series 0 _ target metric slots).mp (cells 0 slots)
    have aligned := (cpu_estimate_iff ..).mp est |>.2.1
    rw [Nat.zero_mul, Nat.le_zero] at aligned
    obtain ⟨scope, used, _, measured, _⟩ :=
      Offer.cpu_bound chosen grid acquired series target metric aligned duration slots rate cells
    obtain ⟨_, _, _, _, _, _, _, _, known, _⟩ :=
      (RetainedProfile.cpuFor_eq_some_iff _ _ _ _ _ _ _ chain used).mp measured
    exact ⟨comp, aligned, known⟩
  · rintro ⟨comp, aligned, known⟩
    obtain ⟨upper, bound⟩ := chain_bound chain known
    classical
    have existsRate (i : Nat) : (rates recording.profile.points 0 (i * grid.slotUsec)
        grid.slotUsec).Nonempty := by
      refine ⟨upper, fun p hit => bound p ?_⟩
      obtain ⟨before, after, eq, _⟩ := hit
      rw [eq]
      simp
    refine ⟨fun i => Nat.find (existsRate i), fun i hi => ?_⟩
    apply (offer.recorded_cpu_iff grid recording acquired series i _ target metric hi).mpr
    refine ⟨comp, ?_⟩
    rw [aligned, cpu_estimate_iff]
    have fits : i * grid.slotUsec + grid.slotUsec ≤
        0 + (recording.profile.points.toList.map Point.runningUsec).sum := by
      rw [duration, Nat.zero_add, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    exact ⟨width, Nat.zero_le _, fun p hp => (bound p (Array.mem_toList_iff.mpr hp)).1,
      fits, overlap_at width (Nat.zero_le _) (by omega),
      Nat.find_spec (existsRate i), fun _ => Nat.find_min' (existsRate i)⟩

end Hydra.Scheduler.RecordingForecast
