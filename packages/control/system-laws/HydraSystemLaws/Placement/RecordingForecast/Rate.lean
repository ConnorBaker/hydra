module

public import HydraPlanningFiles.RecordingForecast
public import HydraPlanning.RecordingForecast.Coverage
public import HydraMetering.PhaseAlignment
public import HydraMetering.PhaseAccounting
public import HydraMeteringLaws.PhaseAccounting
import all Init.Data.Array.Subarray
import all Init.Data.Stream
import all HydraPlanning.RecordingForecast
import all HydraPlanning.RecordingForecast.Coverage
import all HydraMetering.PhaseAccounting
import all HydraMetering.PhaseSampler
import all HydraMetering.PhaseRecording
import all HydraMetering.PhaseProfile
import all HydraMetering.PhaseAlignment
import all HydraPlanningFiles.RecordingForecast
import all HydraPlanning.PhaseTelemetry.Metric
import all HydraPlanning.PhaseTelemetry.Projection
import HydraPlacement.CommonDimensions
public import HydraPlanning.PhaseTelemetry.Advice
public import HydraPlanning.RecordingForecast.RetainedCpu
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import all HydraPlanning.RecordingForecast.RetainedCpu
import all HydraMeteringLaws.PhaseAccounting
import all HydraPlanning.PhaseTelemetry.Advice

/-! What does an advisory CPU slot say about the measured work? A positive
interval determines the least whole milli-thread bound on its observed
average. The local slot uses the least common bound for every intersecting
interval, before unsupported dimensions are dropped across workers. -/

namespace Hydra.Scheduler.RecordingForecast

open Hydra.Usage.PhaseAlignment Hydra.Scheduler.PhaseTelemetry

private theorem bind_ok {α β} {x : Except String α} {f : α → Except String β} {y : β}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp_all [bind, Except.bind]

-- Keep a reversed prefix for the selection pass. The final charge pass
-- can stop when its parallel stream ends, so also check early returns.
private theorem loop_inv {α β} {xs : Array α} {z b : β}
    {f : α → β → Except String (ForInStep β)} (P : List α → β → Prop)
    (init : P [] z)
    (step : ∀ x ∈ xs, ∀ u v past, f x u = .ok v → P past u →
      match v with
      | .yield w => P (x :: past) w
      | .done w => P xs.toList.reverse w)
    (ok : forIn xs z f = .ok b) : P xs.toList.reverse b := by
  rw [← Array.forIn_toList] at ok
  suffices go : ∀ l : List α, ∀ u past, l.reverse ++ past = xs.toList.reverse →
      P past u → forIn l u f = .ok b → P xs.toList.reverse b from go _ z [] (by simp) init ok
  intro l
  induction l with
  | nil => intro u past order prior ret; cases ret; simpa [← order] using prior
  | cons x xs ih =>
    intro u past order prior ret; rw [List.forIn_cons] at ret
    obtain ⟨v, one, rest⟩ := bind_ok ret
    have next := step x (by rw [← Array.mem_toList_iff, ← List.mem_reverse, ← order]; simp) u v past one prior
    cases v with
    | yield w => exact ih w (x :: past) (by simpa using order) next rest
    | done => cases rest; exact next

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
  · simp [pointValue, Bounds, Nat.eq_zero_of_not_pos duration, guard]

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
    and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨p, hit, value⟩, upper⟩
    refine ⟨⟨p, hit⟩, fun q h => (pointValue_le_iff q rate).mp (upper q h), fun other bound => ?_⟩
    obtain ⟨n, eq, small⟩ := (pointValue_le_iff p other).mpr (bound p hit)
    exact Option.some.inj (eq.symm.trans value) ▸ small
  · rintro ⟨⟨p, hit⟩, all, least⟩
    have bounded := fun q h => (pointValue_le_iff q rate).mpr (all q h)
    refine ⟨?_, bounded⟩; by_contra none
    have smaller : rate - 1 ∈ rates points offset start width := fun q h => by
      obtain ⟨n, value, _⟩ := bounded q h
      have : n ≠ rate := fun eq => none ⟨q, h, eq ▸ value⟩
      exact (pointValue_le_iff q _).mp ⟨n, value, by omega⟩
    have := least smaller; obtain ⟨n, value, _⟩ := bounded p hit
    exact none ⟨p, hit, by rwa [show rate = n by omega]⟩

open Hydra.Usage.PhaseRecording (Recording Selection)
open Hydra.Usage.PhaseProfile (Clock Domain RetainedProfile Scope)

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
  cases grid.clock <;> cases recording.profile.clock <;>
    cases series.measurement <;> cases recording.profile.scope <;>
    simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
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
  simp only [Offer.recordedCharges, seriesCharges, target, bne_self_eq_false, Bool.false_eq_true, ite_false]
  cases checkMeasurement _ _ _ _ with
  | error => simp [valid]
  | ok => simp only [sweep_eq_map, Array.getElem?_map, Array.getElem?_range, valid, ite_true, Option.map_some, true_and]; split <;> simp_all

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
  obtain ⟨_, _, eq, _⟩ := overlap; rw [← Array.mem_toList_iff, eq]; simp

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
  rw [offer.recorded_value_iff grid recording acq series slot rate target valid]; dsimp only
  have compatible := check_cpu grid series offer recording acq metric
  dsimp only at compatible; rw [compatible, metric]

section Duration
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
    have sum : cpuTotal [p] = p.cpuUsec := by simp [cpuTotal, charges, List.mapM_cons]
    rw [← sum, chain.cpu_exact]
    exact ⟨fun h => h.2.2, fun ⟨start, a, b⟩ =>
      ⟨by simp, List.isChain_cons_cons.mpr ⟨⟨start, n, a, b⟩, List.isChain_singleton _⟩, start, a, b⟩⟩
  rw [duration, Bounds, and_iff_right (by omega : 0 < p.runningUsec)]; simp only [measured]
  exact ⟨fun ⟨used, ⟨start, a, b⟩, limit⟩ => ⟨start, used, a, b, limit⟩,
    fun ⟨start, used, a, b, limit⟩ => ⟨used, ⟨start, a, b⟩, limit⟩⟩

end Duration

section Lag

variable {offer : Offer} {grid : Grid} {r : Recording} {acq : Nat}

/-- Every local cell, including a measured zero, starts at or after the
first aligned reading. Nonlocal structural zeros are not measurements. -/
public theorem Offer.aligned {series : Series} {i n : Nat}
    (locality : series.worker = offer.selection.worker)
    (measured : (offer.recordedCharges grid r acq series)[i]? = some (.ok n)) :
    offer.offsetUsec + r.offsetUsec ≤ i * grid.slotUsec := by
  simp only [Offer.recordedCharges, seriesCharges, locality, bne_self_eq_false, Bool.false_eq_true,
    ite_false] at measured
  generalize checkMeasurement _ _ _ _ = check at measured
  cases check with
  | error => simp [Array.getElem?_replicate] at measured
  | ok =>
    simp only [sweep_eq_map, Array.getElem?_map, Array.getElem?_range] at measured
    split at measured
    · simp only [Option.map_some] at measured
      split at measured
      · rename_i eq; exact ((estimate_eq_some_iff ..).mp eq).2.1
      · cases measured
    · contradiction

variable {cfg : Config} {history : Array Recording} {out : Report}

end Lag
end Hydra.Scheduler.RecordingForecast

/-! Correspondence between a decoded history and advisory placement charges.
The policy counts citations, including duplicates, independent of file order.
It trusts attribution, timestamps and the selected measurements. A different
provider can supply a comparable domain. One execution can appear under
different citations, including citations for different workers. The checks
do not authenticate the records or establish their availability at the cut. -/

namespace Hydra.Usage.PhaseRecording

variable {s : Selection} {h k : Array Recording} {cut : Nat} {r : Recording}

/-- A unique citation in the supplied history is necessary before checking
the selected occurrence. A second candidate cannot be filtered out by age,
worker, kind or execution to restore uniqueness. -/
public theorem select_ok_iff :
    s.select h cut = .ok r ↔
    h.filter (·.profile.citation == s.profile) = #[r] ∧ s.check r cut = .ok () := by
  unfold Selection.select; generalize h.filter _ = a
  rcases a with ⟨_ | ⟨a, _ | ⟨b, xs⟩⟩⟩
  · exact iff_of_false (by intro h; cases h) (by simp)
  · change (s.check a cut >>= fun _ => pure a) = .ok r ↔ _
    cases e : s.check a cut <;> simp [bind, Except.bind, pure, Except.pure] <;> grind
  · exact iff_of_false (by intro h; cases h) (by simp)

end Hydra.Usage.PhaseRecording

namespace Hydra.Scheduler.RecordingForecast
open Hydra.Usage.PhaseRecording

section Selection
variable {cfg : Config} {h k : Array Recording} {acq : Nat} {out : Report}

private theorem missing_keep {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {rows : Array CommonDimensions.Row} (bad : ∃ row ∈ rows, ∀ i : Nat, row[i]?.join = none)
    (dims : Array (CommonDimensions.Dimension α)) (workers : Array String) :
    CommonDimensions.keep workers dims rows = #[] := by
  obtain ⟨row, mem, gap⟩ := bad
  refine Array.eq_empty_iff_forall_not_mem.mpr fun i kept => ?_
  obtain ⟨_, _, _, _, ⟨_, all⟩, _⟩ := (CommonDimensions.mem_keep_iff ..).mp kept
  obtain ⟨n, found⟩ := all row mem
  simpa [found] using gap i

/-- One failed selection among the configured offers leaves no comparable
dimension. A returned report can retain observations and issues but carries
neither advisory resources nor charge vectors. -/
public theorem project_missing {offer : Offer} {reason : String}
    (member : offer ∈ cfg.offers) (failed : offer.selection.select h cfg.cutMs = .error reason)
    (done : project cfg h acq = .ok out) :
    out.report.resources = #[] ∧ out.report.offers = #[] := by
  unfold project at done
  obtain ⟨_, _, loop⟩ := bind_ok done; obtain ⟨rows, filled, finish⟩ := bind_ok loop
  let Missing (rs : Array CommonDimensions.Row) := ∃ row ∈ rs, ∀ i : Nat, row[i]?.join = none
  have bad : Missing rows.1 := by
    suffices all : offer ∈ cfg.offers.toList.reverse → Missing rows.1 from all (by simpa)
    refine loop_inv (fun past z => offer ∈ past → Missing z.1) (by simp) ?_ filled
    intro x _ u v past one prior; dsimp only at one
    cases selected : x.selection.select h cfg.cutMs with
    | error =>
      rw [selected] at one; cases one
      refine fun _ => ⟨_, Array.mem_push.mpr (.inr rfl), fun i => ?_⟩
      simp [Array.getElem?_replicate]; split <;> rfl
    | ok =>
      rw [selected] at one; obtain ⟨_, _, one⟩ := bind_ok one
      split at one <;> obtain ⟨_, _, last⟩ := bind_ok one <;> cases last <;>
      · refine fun present => ?_
        rcases List.mem_cons.mp present with rfl | mem
        · rw [failed] at selected; contradiction
        · obtain ⟨row, hm, gap⟩ := prior mem; exact ⟨row, Array.mem_push.mpr (.inl hm), gap⟩
  obtain ⟨base, filledBase, final⟩ := bind_ok finish
  have empty : base.2 = #[] := by
    refine loop_inv (fun _ z => z.2 = #[]) rfl ?_ filledBase
    rintro ⟨col, i⟩ _ u v past one prior; simp [missing_keep bad] at one; cases one; exact prior
  simp only [missing_keep bad] at final; cases final; exact ⟨empty, rfl⟩

end Selection

section Cpu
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
    calc _ = ∑ _ ∈ Finset.range width, rate n := Finset.sum_congr rfl fun t ht => by
          rw [Nat.div_eq_of_lt_le (Nat.le_add_right _ _)
            (Nat.succ_mul n width ▸ Nat.add_lt_add_left (Finset.mem_range.mp ht) _)]
      _ = _ := by simp [Nat.mul_comm]

private theorem point_sum (rate : Nat → Nat) {width d x start : Nat}
    (positive : 0 < d) (covered : ∀ t < d, x ≤ rate ((start + t) / width) * d) :
    let area := ∑ t ∈ Finset.range d, rate ((start + t) / width)
    x ≤ area ∧ (x = area ↔ ∀ t < d, x = rate ((start + t) / width) * d) := by
  intro area
  have compare (t) (ht : t ∈ Finset.range d) := covered t (Finset.mem_range.mp ht)
  have bound := Finset.sum_le_sum compare
  have tight := Finset.sum_eq_sum_iff_of_le compare
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, ← Finset.sum_mul,
    Nat.mul_comm d] at bound tight
  exact ⟨Nat.le_of_mul_le_mul_right bound positive, by
    simpa only [Nat.mul_left_inj (Nat.ne_of_gt positive), Finset.mem_range] using tight⟩

private theorem slot_at (t width : Nat) (w : 0 < width) :
    t / width * width ≤ t ∧ t < t / width * width + width :=
  ⟨Nat.div_mul_le_self t width, by
    rw [← Nat.succ_mul]; exact (Nat.div_lt_iff_lt_mul w).mp (Nat.lt_succ_self _)⟩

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
      (fun q h => positive q (by simp [h])) fits (fun i hi q h => bound i hi q ((overlaps_cons ..).mpr (.inr h)))
    have cell (t : Nat) (ht : t < p.runningUsec) :=
      bound ((start + t) / width) ((Nat.div_lt_iff_lt_mul w).mpr (by omega)) p
        ((overlaps_cons ..).mpr (.inl ⟨rfl, by have := slot_at (start + t) width w; omega⟩))
    obtain ⟨x, value, _⟩ := (cell 0 d).2
    have part := point_sum rate (width := width) (x := x * 1000) (start := start) d fun t ht => by
      obtain ⟨n, eq, ok⟩ := (cell t ht).2; rwa [← Option.some.inj (value.symm.trans eq)] at ok
    refine ⟨x + y, charges_cons.mpr ⟨x, y, value, known, rfl⟩,
      by rw [Nat.add_mul]; exact Nat.add_le_add part.1 rest, ?_⟩
    rw [Nat.add_mul]
    refine ⟨fun eq i hi q hit n read => ?_, fun every => congrArg₂ (· + ·) ?_ ?_⟩
    · have firstEq : x * 1000 = ∑ t ∈ Finset.range p.runningUsec, rate ((start + t) / width) :=
        Nat.le_antisymm part.1 (Nat.le_of_add_le_add_right (eq ▸ Nat.add_le_add_left rest _))
      have restEq : y * 1000 = ∑ t ∈ Finset.range (ps.map Point.runningUsec).sum,
          rate ((start + p.runningUsec + t) / width) :=
        Nat.le_antisymm rest (Nat.le_of_add_le_add_left (eq ▸ Nat.add_le_add_right part.1 _))
      rcases (overlaps_cons ..).mp hit with ⟨rfl, l, r⟩ | h
      · have atSlot : (start + (i * width - start)) / width = i :=
          Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
        have exactAt := part.2.mp firstEq (i * width - start) (by omega)
        rwa [atSlot, Option.some.inj (value.symm.trans read)] at exactAt
      · exact tight.mp restEq i hi q h n read
    · refine part.2.mpr fun t ht => ?_; have := slot_at (start + t) width w
      exact every _ ((Nat.div_lt_iff_lt_mul w).mpr (by omega)) p ((overlaps_cons ..).mpr (.inl ⟨rfl, by omega⟩)) x value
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
    | cons => rw [list] at measured; exact measured
  refine ⟨scope, used, scopeEq, ?_, le, eq⟩
  cases validProfile : recording.profile.validate with
  | error => simp [Recording.validate, validProfile, bind, Except.bind] at valid
  | ok =>
    have clock : recording.profile.clock = some .elapsed := by
      by_contra gap
      simp [Recording.validate, validProfile, gap, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at valid
    simp [RetainedProfile.cpuFor, validProfile, scopeEq, clock, execution, worker, key, kind, known]

open Hydra.Usage.PhaseSampler

end Cpu

section RetainedCpu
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
  obtain ⟨j, found, after, value⟩ := ok; obtain ⟨h, name, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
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
  have jobId := Array.find?_some found; have altId := Array.find?_some placed
  have bound := Array.find?_some matched; have target := Array.find?_some localSeries
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at jobId altId bound target
  exact ⟨feed, cmp, job, success projected, covered, success prepared, issued,
    Array.mem_of_find?_eq_some found, jobId, Array.mem_of_find?_eq_some placed, altId, rfl,
    Array.mem_of_find?_eq_some matched, bound.1.1.1, bound.1.1.2, bound.1.2, bound.2,
    success selected, Array.mem_of_find?_eq_some localSeries, target.1, target.2, by simp [aligned],
    slots.1, slots.1 ▸ slots.2, slots.1 ▸ span⟩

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
  have target := Array.find?_some localSeries; simp only [Bool.and_eq_true, beq_iff_eq] at target
  have checked (i) (hi : i < series.held.size) :
      result.rate? i = some (rate i) ∧
      (offer.recordedCharges cfg.grid row historyReadAtMs series)[i]? = some (.ok (rate i)) := by
    obtain ⟨n, actual, good⟩ := (Option.any_eq_true ..).mp (cells i (by simpa using hi))
    have eq : rate i = n := by change result.rate? i = some n at actual; simp [rate, actual]
    obtain ⟨e, entry, known⟩ := Option.bind_eq_some_iff.mp (beq_iff_eq.mp good)
    rw [eq]; exact ⟨actual, entry.trans (congrArg some (success known))⟩
  obtain ⟨scope, used, scopeEq, cpu, le, _⟩ := Offer.cpu_bound (offer := offer)
    (success selected) cfg.grid historyReadAtMs series target.1 target.2 (by simp [aligned]) span
    slots.2 rate (fun i hi => (checked i hi).2)
  rw [← slots.1]; exact ⟨scope, used, rate, scopeEq, cpu, checked, le⟩

open Hydra.Usage.PhaseSampler Hydra.Usage.PhaseAccounting

end RetainedCpu
end Hydra.Scheduler.RecordingForecast
