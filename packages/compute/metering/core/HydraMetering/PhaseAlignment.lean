module

public import HydraMetering.PhaseProfile

/-!
Place one consecutive recording on a planning grid. The caller supplies an
eligible recording, a comparable clock and the offset to its first reading.
The result describes recorded point values. It provides no bound on peaks
between observations or on the next execution.
-/

namespace Hydra.Usage.PhaseAlignment

open PhaseProfile

/-- Some occurrence of this point intersects the requested half-open slot.
The first point starts at the offset. Each subsequent point begins where
the preceding point ended. Both durations must be positive at use. -/
public def Overlaps (points : List Point) (offset start width : Nat) (p : Point) : Prop :=
  ∃ before after, points = before ++ p :: after ∧
    offset + (before.map Point.runningUsec).sum < start + width ∧
    start < offset + (before.map Point.runningUsec).sum + p.runningUsec

/-- Whether a point starting at `left` intersects half-open slot `[start, stop)`.
Zero-duration points belong to the slot containing `left`. -/
@[expose] public def pointIntersects (start stop left : Nat) (p : Point) : Bool :=
  if p.runningUsec == 0 then start ≤ left && left < stop
  else start < stop && left < stop && start < left + p.runningUsec

/-- No point intersects an empty half-open slot `[start, start)`. -/
public theorem pointIntersects_empty (start left : Nat) (p : Point) :
    pointIntersects start start left p = false := by
  unfold pointIntersects; split <;> simp <;> omega

/-- Parametric fold over all points intersecting `[start, stop)` starting at `left`. -/
public def collectWith {α : Type} (step : α → Point → α) (start stop : Nat) :
    List Point → Nat → α → α
  | [], _, acc => acc
  | p :: ps, left, acc =>
    let next := if pointIntersects start stop left p then step acc p else acc
    collectWith step start stop ps (left + p.runningUsec) next

-- Consume points that cannot intersect any slot starting at or after `stop`.
-- A zero-duration point at `stop` stays for the next slot; a positive-duration
-- point crossing `stop` is folded here and stays at `left` for later slots.
public def splitWith {α : Type} (step : α → Point → α) (start stop : Nat) :
    List Point → Nat → α → α × Nat × List Point
  | [], left, acc => (acc, left, [])
  | p :: ps, left, acc =>
    if left ≥ stop then (acc, left, p :: ps)
    else
      let right := left + p.runningUsec
      let next := if pointIntersects start stop left p then step acc p else acc
      if right < stop || (0 < p.runningUsec && right == stop) then
        splitWith step start stop ps right next
      else (next, left, p :: ps)

/-- Two-pointer `O(slots + points)` grid sweep parameterized by accumulator step,
initial value, and per-cell projection. -/
public def scanWith {α β : Type} (step : α → Point → α) (init : α)
    (finish : Nat → Nat → α → β) (width : Nat) :
    Nat → Nat → Nat → List Point → Array β → Array β
  | 0, _, _, _, acc => acc
  | count + 1, i, left, ps, acc =>
    let start := i * width
    let stop := start + width
    let r := splitWith step start stop ps left init
    scanWith step init finish width count (i + 1) r.2.1 r.2.2 (acc.push (finish start stop r.1))

private theorem collectWith_past_end {α : Type} (step : α → Point → α)
    (s t : Nat) (ps : List Point) (left : Nat) (h : t ≤ left) (acc : α) :
    collectWith step s t ps left acc = acc := by
  induction ps generalizing left with
  | nil => rfl
  | cons p ps ih =>
    have hno : pointIntersects s t left p = false := by
      unfold pointIntersects; split <;> simp <;> omega
    simp only [collectWith, hno, Bool.false_eq_true, ite_false]
    exact ih _ (by omega)

private theorem splitWith_correct {α : Type} (step : α → Point → α) (init : α)
    (s t : Nat) (ps : List Point) (left : Nat) (acc : α) :
    let r := splitWith step s t ps left acc
    r.1 = collectWith step s t ps left acc ∧
      ∀ a b, t ≤ a →
        collectWith step a b r.2.2 r.2.1 init = collectWith step a b ps left init := by
  induction ps generalizing left acc with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | cons p ps ih =>
    simp only [splitWith]
    by_cases hge : left ≥ t
    · simp only [hge, ite_true]
      have hno : pointIntersects s t left p = false := by
        unfold pointIntersects; split <;> simp <;> omega
      refine ⟨?_, fun _ _ _ => trivial⟩
      rw [collectWith]; simp only [hno, Bool.false_eq_true, ite_false]
      exact (collectWith_past_end step s t ps _ (by omega) acc).symm
    · simp only [hge, ite_false]
      by_cases drop : (left + p.runningUsec < t || (0 < p.runningUsec && left + p.runningUsec == t)) = true
      · simp only [drop, ite_true]
        have hdrop : left + p.runningUsec < t ∨ (0 < p.runningUsec ∧ left + p.runningUsec = t) := by
          simpa only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] using drop
        refine ⟨by rw [collectWith]; exact (ih _ _).1, fun a b hab => ?_⟩
        rw [collectWith]
        have hno : pointIntersects a b left p = false := by
          unfold pointIntersects; split
          · rename_i hz
            have : p.runningUsec = 0 := beq_iff_eq.mp hz
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact .inl (by rcases hdrop with h | ⟨hpos, _⟩ <;> omega)
          · rename_i hnz
            have : p.runningUsec ≠ 0 := by simpa using hnz
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact .inr (by rcases hdrop with hlt | ⟨_, heq⟩ <;> omega)
        simp only [hno, Bool.false_eq_true, ite_false]
        exact (ih _ _).2 a b hab
      · simp only [drop, Bool.false_eq_true, ite_false]
        have htail : t ≤ left + p.runningUsec := by
          by_cases hz : p.runningUsec = 0
          · simp [hz] at drop; omega
          · have : ¬ left + p.runningUsec < t := fun h => drop (by simp [h])
            omega
        exact ⟨by rw [collectWith, collectWith_past_end step s t ps _ htail _],
          fun _ _ _ => trivial⟩

/-- Every cell emitted by `scanWith` agrees with independent `collectWith`
projection over the full point list at that grid index. -/
theorem scanWith_correct {α β : Type} (step : α → Point → α) (init : α)
    (finish : Nat → Nat → α → β) (points : List Point) (offset width count i left : Nat)
    (ps : List Point) (acc : Array β)
    (rest : ∀ a b, i * width ≤ a →
      collectWith step a b ps left init = collectWith step a b points offset init) :
    (scanWith step init finish width count i left ps acc).toList =
    acc.toList ++ (List.range' i count).map (fun j =>
      finish (j * width) (j * width + width)
        (collectWith step (j * width) (j * width + width) points offset init)) := by
  induction count generalizing i left ps acc with
  | zero => simp [scanWith]
  | succ count ih =>
    have stepOk := splitWith_correct step init (i * width) (i * width + width) ps left init
    rw [scanWith, List.range'_succ, List.map_cons]
    simp only
    rw [ih]
    · rw [Array.toList_push, List.append_assoc, List.singleton_append, stepOk.1,
        rest _ _ (Nat.le_refl _)]
    · intro a b h
      rw [Nat.succ_mul] at h
      exact (stepOk.2 a b h).trans (rest a b (by omega))

private def peak (points : List Point) (value : Point → Option Nat) : Option Nat :=
  let values := points.map value
  if values.all Option.isSome then (values.filterMap id).max? else none

/-- Maximum recorded value for a fully covered, positive-width slot.
Compose the proposed reference offset and the delay to the first reading
to obtain `offset`. Reject malformed recordings and missing measurements
on any overlapping interval. An observed zero is a valid result. -/
public def estimate (points : Array Point) (value : Point → Option Nat)
    (offset start width : Nat) : Option Nat :=
  let ps := points.toList
  if 0 < width ∧ offset ≤ start ∧ ps.all (fun p => 0 < p.runningUsec) ∧
      start + width ≤ offset + (ps.map Point.runningUsec).sum then
    peak (collectWith (fun acc p => p :: acc) start (start + width) ps offset []) value
  else none

private theorem overlaps_cons (p q : Point) (ps : List Point) (offset start width : Nat) :
    Overlaps (q :: ps) offset start width p ↔
      (p = q ∧ offset < start + width ∧ start < offset + q.runningUsec) ∨
      Overlaps ps (offset + q.runningUsec) start width p := by
  constructor
  · rintro ⟨before, after, eq, l, r⟩
    cases before with
    | nil =>
      have h := (List.cons.inj eq).1
      subst q
      exact .inl ⟨rfl, by simpa using l, by simpa using r⟩
    | cons head tail =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      exact .inr ⟨tail, after, rest, by simpa [Nat.add_assoc] using l,
        by simpa [Nat.add_assoc] using r⟩
  · rintro (⟨rfl, l, r⟩ | ⟨before, after, eq, l, r⟩)
    · exact ⟨[], ps, rfl, by simpa using l, by simpa using r⟩
    · exact ⟨q :: before, after, congrArg (q :: ·) eq, by simpa [Nat.add_assoc] using l,
        by simpa [Nat.add_assoc] using r⟩

private theorem mem_collect (p : Point) (ps : List Point) (offset start width : Nat)
    (acc : List Point) (hwidth : 0 < width) (pos : ∀ q ∈ ps, 0 < q.runningUsec) :
    p ∈ collectWith (fun a q => q :: a) start (start + width) ps offset acc ↔
      p ∈ acc ∨ Overlaps ps offset start width p := by
  induction ps generalizing offset acc with
  | nil => simp [collectWith, Overlaps]
  | cons q ps ih =>
    have hq : pointIntersects start (start + width) offset q =
        decide (offset < start + width ∧ start < offset + q.runningUsec) := by
      unfold pointIntersects
      simp [Nat.ne_of_gt (pos q (.head _)), show start < start + width by omega]
    rw [collectWith, hq, overlaps_cons]
    simp only [decide_eq_true_eq, ih _ _ (fun r hr => pos r (.tail _ hr))]
    split <;> grind

private theorem peak_eq_some_iff (ps : List Point) (value : Point → Option Nat) (v : Nat) :
    peak ps value = some v ↔ (∃ p ∈ ps, value p = some v) ∧
      ∀ p ∈ ps, ∃ n, value p = some n ∧ n ≤ v := by
  simp only [peak, List.filterMap_map, Function.id_comp]
  split
  · next known =>
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, Option.isSome_iff_exists] at known
    rw [List.max?_eq_some_iff, List.mem_filterMap]
    refine and_congr_right fun _ => ⟨fun bound p hp => ?_, fun all n hn => ?_⟩
    · obtain ⟨n, eq⟩ := known p hp
      exact ⟨n, eq, bound n (List.mem_filterMap.mpr ⟨p, hp, eq⟩)⟩
    · obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp hn
      obtain ⟨m, hm, le⟩ := all p hp
      exact (Option.some.inj (hm.symm.trans eq)) ▸ le
  · next missing =>
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, Option.isSome_iff_exists] at missing
    exact ⟨by simp, fun ⟨_, all⟩ => (missing fun p hp =>
      (all p hp).imp fun _ h => h.1).elim⟩

/-- For a consecutive recording with positive durations, the positive-width
slot must fit entirely within its aligned span. Its estimate is precisely the
attained maximum when every overlapping occurrence supplies the metric. -/
public theorem estimate_eq_some_iff (points : Array Point) (value : Point → Option Nat)
    (offset start width v : Nat) :
    estimate points value offset start width = some v ↔
      0 < width ∧ offset ≤ start ∧ (∀ p ∈ points, 0 < p.runningUsec) ∧
      start + width ≤ offset + (points.toList.map Point.runningUsec).sum ∧
      (∃ p, Overlaps points.toList offset start width p ∧ value p = some v) ∧
      ∀ p, Overlaps points.toList offset start width p → ∃ n, value p = some n ∧ n ≤ v := by
  simp only [estimate, List.all_eq_true, Array.mem_toList_iff, decide_eq_true_eq]
  split
  · next h =>
    rw [and_iff_right h.1, and_iff_right h.2.1, and_iff_right h.2.2.1, and_iff_right h.2.2.2]
    have hpos : ∀ q ∈ points.toList, 0 < q.runningUsec :=
      fun q hq => h.2.2.1 q (Array.mem_toList_iff.mp hq)
    simp [peak_eq_some_iff, mem_collect _ _ _ _ _ _ h.1 hpos]
  · next h =>
    exact ⟨by simp, fun ⟨pos, left, valid, right, _⟩ =>
      (h ⟨pos, left, valid, right⟩).elim⟩

/-- Estimate a regular grid in index order. Each slot consumes all points
ending by its right edge and inspects at most one more point. -/
public def sweep (points : Array Point) (value : Point → Option Nat)
    (offset width slots : Nat) : Array (Option Nat) :=
  let ps := points.toList
  if 0 < width ∧ ps.all (fun p => 0 < p.runningUsec) then
    let finish := offset + (ps.map Point.runningUsec).sum
    scanWith (fun acc p => p :: acc) []
      (fun start stop acc => if offset ≤ start ∧ stop ≤ finish then peak acc value else none)
      width slots 0 offset ps #[]
  else Array.replicate slots none

/-- Every grid cell, including each unavailable result, agrees with
independent projection at that index. No validity premises are required. -/
public theorem sweep_eq_map (points : Array Point) (value : Point → Option Nat)
    (offset width slots : Nat) :
    sweep points value offset width slots =
      (Array.range slots).map (fun i => estimate points value offset (i * width) width) := by
  simp only [sweep]
  split
  · next valid =>
    apply Array.toList_inj.mp
    rw [Array.toList_map, Array.toList_range, List.range_eq_range',
      scanWith_correct (points := points.toList) (offset := offset)]
    · simp [estimate, valid.1, valid.2]
    · exact fun _ _ _ => rfl
  · next invalid =>
    have bad (start : Nat) : estimate points value offset start width = none := by
      simp only [estimate]
      split
      · next h => exact (invalid ⟨h.1, h.2.2.1⟩).elim
      · rfl
    simp only [bad]
    rw [show (fun _ : Nat => (none : Option Nat)) = Function.const Nat none from rfl,
      Array.map_const, Array.size_range]

/-! ### Series projection with zero-duration points and per-cell errors -/

/-- Fold a point's metric value into the running maximum, preserving the first error. -/
@[expose] public def stepMax (value : Point → Option Nat) (missingError : String)
    (acc : Except String Nat) (p : Point) : Except String Nat :=
  match acc with
  | .error err => .error err
  | .ok m =>
    match value p with
    | some v => .ok (max m v)
    | none => .error missingError

/-- Single-slot series projection matching `PhaseTelemetry.estimate`. Returns
`.ok 0` when no point intersects the slot, and fails per cell when a slot
extends past the tracked profile (unless `assumeFinished` is true) or when an
intersecting point lacks a usable metric value. -/
public def estimateSeries (points : Array Point) (value : Point → Option Nat)
    (width start : Nat) (assumeFinished : Bool)
    (pastEndError : String := "slot extends past the tracked profile")
    (missingError : String := "profile point has no usable reading") :
    Except String Nat :=
  let ps := points.toList
  let profileEnd := (ps.map Point.runningUsec).sum
  if start + width ≤ profileEnd || assumeFinished then
    collectWith (stepMax value missingError) start (start + width) ps 0 (.ok 0)
  else .error pastEndError

/-- Two-pointer `O(slots + points)` sweep producing per-slot `Except String Nat`
projections. Unifies `assumeFinished`, zero-duration points (including at slot
boundaries), and per-cell errors. -/
public def sweepSeries (points : Array Point) (value : Point → Option Nat)
    (width slots : Nat) (assumeFinished : Bool)
    (pastEndError : String := "slot extends past the tracked profile")
    (missingError : String := "profile point has no usable reading") :
    Array (Except String Nat) :=
  let ps := points.toList
  let profileEnd := (ps.map Point.runningUsec).sum
  scanWith (stepMax value missingError) (.ok 0)
    (fun _ stop acc => if stop ≤ profileEnd || assumeFinished then acc else .error pastEndError)
    width slots 0 0 ps #[]

end Hydra.Usage.PhaseAlignment
