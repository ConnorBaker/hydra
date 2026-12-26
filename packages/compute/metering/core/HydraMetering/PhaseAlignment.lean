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

-- Only retain points that can contribute. Taking the maximum ignores order.
private def collect (start stop : Nat) : List Point → Nat → List Point → List Point
  | [], _, acc => acc
  | p :: ps, left, acc =>
    let right := left + p.runningUsec
    collect start stop ps right (if left < stop ∧ start < right then p :: acc else acc)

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
    peak (collect start (start + width) ps offset []) value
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
    (acc : List Point) :
    p ∈ collect start (start + width) ps offset acc ↔
      p ∈ acc ∨ Overlaps ps offset start width p := by
  induction ps generalizing offset acc with
  | nil => simp [collect, Overlaps]
  | cons q ps ih =>
    rw [collect, overlaps_cons]
    simp only [ih]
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
    simp [peak_eq_some_iff, mem_collect]
  · next h =>
    exact ⟨by simp, fun ⟨pos, left, valid, right, _⟩ =>
      (h ⟨pos, left, valid, right⟩).elim⟩

-- Drop only points ending by this boundary. Keep a crossing point at its
-- original left edge, so its metric is evaluated over the original duration.
private def splitAt (start stop : Nat) : List Point → Nat →
    List Point → List Point × Nat × List Point
  | [], left, acc => (acc, left, [])
  | p :: ps, left, acc =>
    let right := left + p.runningUsec
    let next := if left < stop ∧ start < right then p :: acc else acc
    if right ≤ stop then splitAt start stop ps right next
    else (next, left, p :: ps)

private theorem past_end (ps : List Point) (s t left : Nat)
    (h : t ≤ left) (acc : List Point) :
    collect s t ps left acc = acc := by
  induction ps generalizing left with
  | nil => rfl
  | cons p ps ih =>
    rw [collect]
    simp only [Nat.not_lt.mpr h, false_and, ite_false]
    exact ih _ (by omega)

private theorem split_correct (ps : List Point) (s t left : Nat)
    (acc : List Point) :
    let r := splitAt s t ps left acc
    r.1 = collect s t ps left acc ∧
      ∀ a b, t ≤ a → collect a b r.2.2 r.2.1 [] = collect a b ps left [] := by
  induction ps generalizing left acc with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | cons p ps ih =>
    simp only [splitAt, collect]
    split
    · rename_i h
      refine ⟨(ih _ _).1, fun a b hab => ?_⟩
      simp only [Nat.not_lt.mpr (Nat.le_trans h hab), and_false, ite_false]
      exact (ih _ _).2 a b hab
    · rename_i h
      exact ⟨(past_end ps s t _ (by omega) _).symm, fun _ _ _ => rfl⟩

private def scan (value : Point → Option Nat) (offset finish width : Nat) :
    Nat → Nat → Nat → List Point → Array (Option Nat) → Array (Option Nat)
  | 0, _, _, _, acc => acc
  | count + 1, i, left, ps, acc =>
    let start := i * width
    let stop := start + width
    let r := splitAt start stop ps left []
    let cell := if offset ≤ start ∧ stop ≤ finish then peak r.1 value else none
    scan value offset finish width count (i + 1) r.2.1 r.2.2 (acc.push cell)

/-- Estimate a regular grid in index order. Each slot consumes all points
ending by its right edge and inspects at most one more point. -/
public def sweep (points : Array Point) (value : Point → Option Nat)
    (offset width slots : Nat) : Array (Option Nat) :=
  let ps := points.toList
  if 0 < width ∧ ps.all (fun p => 0 < p.runningUsec) then
    scan value offset (offset + (ps.map Point.runningUsec).sum) width slots 0 offset ps #[]
  else Array.replicate slots none

private theorem scan_correct (points : Array Point) (value : Point → Option Nat)
    (offset width count i left : Nat) (ps : List Point) (acc : Array (Option Nat))
    (valid : 0 < width ∧ points.toList.all (fun p => 0 < p.runningUsec))
    (rest : ∀ a b, i * width ≤ a → collect a b ps left [] = collect a b points.toList offset []) :
    (scan value offset (offset + (points.toList.map Point.runningUsec).sum)
      width count i left ps acc).toList =
    acc.toList ++ (List.range' i count).map (fun j => estimate points value offset (j * width) width) := by
  induction count generalizing i left ps acc with
  | zero => simp [scan]
  | succ count ih =>
    have step := split_correct ps (i * width) (i * width + width) left []
    rw [scan, List.range'_succ, List.map_cons]
    simp only
    rw [ih]
    · rw [Array.toList_push, List.append_assoc, List.singleton_append, step.1, rest _ _ (Nat.le_refl _)]
      simp [estimate, valid.1, valid.2]
    · intro a b h
      rw [Nat.succ_mul] at h
      exact (step.2 a b h).trans (rest a b (by omega))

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
    rw [Array.toList_map, Array.toList_range, List.range_eq_range', scan_correct _ _ _ _ _ _ _ _ _ valid]
    · rfl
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

/-- Whether a point starting at `left` intersects half-open slot `[start, stop)`.
Zero-duration points belong to the slot containing `left`. -/
@[expose] public def pointIntersects (start stop left : Nat) (p : Point) : Bool :=
  if p.runningUsec == 0 then start ≤ left && left < stop
  else left < stop && start < left + p.runningUsec

/-- Fold a point's metric value into the running maximum, preserving the first error. -/
@[expose] public def stepMax (value : Point → Option Nat) (missingError : String)
    (acc : Except String Nat) (p : Point) : Except String Nat :=
  match acc with
  | .error err => .error err
  | .ok m =>
    match value p with
    | some v => .ok (max m v)
    | none => .error missingError

/-- Fold all points intersecting `[start, stop)` starting from `left`. -/
public def collectSeries (value : Point → Option Nat) (missingError : String)
    (start stop : Nat) : List Point → Nat → Except String Nat → Except String Nat
  | [], _, acc => acc
  | p :: ps, left, acc =>
    let next := if pointIntersects start stop left p then stepMax value missingError acc p else acc
    collectSeries value missingError start stop ps (left + p.runningUsec) next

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
    collectSeries value missingError start (start + width) ps 0 (.ok 0)
  else .error pastEndError

-- Consume every point that cannot intersect any slot starting at or after `stop`.
-- A zero-duration point sitting exactly at `stop` is kept so the next slot sees it.
-- A positive-duration point crossing `stop` is folded here and kept at `left` for later slots.
public def splitSeriesAt (value : Point → Option Nat) (missingError : String)
    (start stop : Nat) : List Point → Nat → Except String Nat →
    Except String Nat × Nat × List Point
  | [], left, acc => (acc, left, [])
  | p :: ps, left, acc =>
    let right := left + p.runningUsec
    if right < stop || (0 < p.runningUsec && right == stop) then
      let next := if pointIntersects start stop left p then stepMax value missingError acc p else acc
      splitSeriesAt value missingError start stop ps right next
    else if left < stop then
      let next := if pointIntersects start stop left p then stepMax value missingError acc p else acc
      (next, left, p :: ps)
    else
      (acc, left, p :: ps)

public def scanSeries (value : Point → Option Nat) (profileEnd width : Nat)
    (assumeFinished : Bool) (pastEndError missingError : String) :
    Nat → Nat → Nat → List Point → Array (Except String Nat) → Array (Except String Nat)
  | 0, _, _, _, acc => acc
  | count + 1, i, left, ps, acc =>
    let start := i * width
    let stop := start + width
    let r := splitSeriesAt value missingError start stop ps left (.ok 0)
    let cell := if stop ≤ profileEnd || assumeFinished then r.1 else .error pastEndError
    scanSeries value profileEnd width assumeFinished pastEndError missingError
      count (i + 1) r.2.1 r.2.2 (acc.push cell)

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
  scanSeries value profileEnd width assumeFinished pastEndError missingError
    slots 0 0 ps #[]

end Hydra.Usage.PhaseAlignment
