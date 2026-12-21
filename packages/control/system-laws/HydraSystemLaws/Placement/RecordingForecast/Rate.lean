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

private def burst (source : RetainedProfile) (early : Bool) : Recording :=
  ⟨{ source with clock := some .elapsed, points :=
    #[⟨10, some (if early then 10 else 0), none, none⟩,
      ⟨10, some (if early then 0 else 10), none, none⟩] }, .launch, 0, .sampleLimit⟩

private def reading (name : String) (clock cpu : Nat) : Reading :=
  ⟨name, clock, some cpu, none, none⟩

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

private def columns (xs : Array Series) : Array Column :=
  xs.flatMap fun series => series.held.mapIdx fun i x => ⟨series, i, x⟩

private theorem layout (offer : Offer) (grid : Grid) (r : Recording) (acq : Nat) (xs : Array Series) :
    let values := xs.flatMap (offer.recordedCharges grid r acq)
    (columns xs).size = values.size ∧
    ∀ (i : Nat) (col : Column) (n : Nat), (columns xs)[i]? = some col → col.series.worker = offer.selection.worker →
      values[i]? = some (.ok n) → offer.offsetUsec + r.offsetUsec ≤ col.slot * grid.slotUsec := by
  rw [← xs.toArray_toList]; generalize xs.toList = ys
  induction ys using List.reverseRecOn with
  | nil => simp [columns]
  | append_singleton ys series ih =>
    rw [show (ys ++ [series]).toArray = ys.toArray.push series by simp]
    let xs := ys.toArray; dsimp only [columns] at *
    rw [Array.flatMap_push, Array.flatMap_push]
    refine ⟨?_, fun i col n found target value => ?_⟩
    · simp only [Array.size_append, Array.size_mapIdx, ih.1, Offer.recordedCharges, seriesCharges]
      split <;> simp [sweep_eq_map]; split <;> simp
    · by_cases lt : i < (columns xs).size <;> dsimp only [columns, xs] at lt
      · rw [Array.getElem?_append_left lt] at found; rw [Array.getElem?_append_left (ih.1 ▸ lt)] at value
        exact ih.2 i _ _ found target value
      · have le := Nat.le_of_not_lt lt
        rw [Array.getElem?_append_right le, Array.getElem?_mapIdx] at found
        rw [Array.getElem?_append_right (ih.1 ▸ le), ← ih.1] at value
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found; exact Offer.aligned target value

private def Copied (values : Array (Except String Nat))
    (row : CommonDimensions.Row) (rest : Subarray (Except String Nat)) : Prop :=
  rest.array = values ∧ rest.start = row.size ∧
  ∀ (i n : Nat), row[i]? = some (some n) → values[i]? = some (.ok n)

private theorem empty (v : Array (Except String Nat)) : Copied v #[] (Std.toStream v) := by
  simp [Copied, Std.toStream, Std.Rii.Sliceable.mkSlice, Array.toSubarray, Subarray.start, Subarray.array]

private theorem copy {values : Array (Except String Nat)} {row : CommonDimensions.Row}
    {rest tail : Subarray (Except String Nat)} {x : Except String Nat}
    (prior : Copied values row rest) (step : Std.Stream.next? rest = some (x, tail)) :
    Copied values (row.push x.toOption) tail := by
  obtain ⟨rfl, size, valid⟩ := prior; simp only [Std.Stream.next?] at step
  split at step <;> cases step
  refine ⟨rfl, by rw [Array.size_push, ← size]; rfl, fun i n measured => ?_⟩
  rw [Array.getElem?_push] at measured
  split at measured
  · rename_i same
    rw [same, ← size, Array.getElem?_eq_getElem (by have := rest.stop_le_array_size; omega)]
    simp only [Except.toOption] at measured; split at measured <;> simp_all
  · exact valid i n measured

private def Supplied (values : Array (Except String Nat)) (rows : Array CommonDimensions.Row) : Prop :=
  ∃ row ∈ rows, ∀ (i n : Nat), row[i]? = some (some n) → values[i]? = some (.ok n)

private theorem supported {workers : Array String} {rows : Array CommonDimensions.Row}
    (used : Supplied (grid.series.flatMap (offer.recordedCharges grid r acq)) rows)
    (dest : offer.selection.worker ∈ workers)
    {i : Nat} {col : Column} (found : (columns grid.series)[i]? = some col)
    (kept : i ∈ CommonDimensions.keep workers ((columns grid.series).map Column.dimension) rows) :
    offer.offsetUsec + r.offsetUsec ≤ col.slot * grid.slotUsec := by
  obtain ⟨_, _, ⟨⟨_, first⟩, _⟩, peers⟩ := CommonDimensions.peer_kept _ _ kept
  obtain ⟨j, _, ⟨_, other⟩, known⟩ := peers _ dest
  obtain ⟨row, mem, cells⟩ := used; obtain ⟨n, read⟩ := known _ mem
  rw [Array.getElem?_map, found] at first; rw [Array.getElem?_map] at other
  obtain ⟨target, atTarget, same⟩ := Option.map_eq_some_iff.mp other
  have slot : target.slot = col.slot :=
    congrArg (fun k => k.2.1) ((congrArg (fun d => d.2.1) same).trans (congrArg (fun d => d.2.1) (Option.some.inj first)).symm)
  rw [← slot]; exact (layout ..).2 j target n atTarget (congrArg Prod.fst same) (cells _ _ read)

variable {cfg : Config} {history : Array Recording} {out : Report}

end Lag
end Hydra.Scheduler.RecordingForecast
