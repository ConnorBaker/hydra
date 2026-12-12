module

public import Hydra.Usage.PhaseProfile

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

end Hydra.Usage.PhaseAlignment
