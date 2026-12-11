module

public import Mathlib.Algebra.Group.Support
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Lattice.Nat

/-!
# Resource accounting

Cost observations are evidence about a physical execution. An evaluation or
realization decision may cite several executions. Each cumulative counter has
one accounting scope, clock, and epoch. For example, one CPU counter may
cover an evaluator and its descendants, while a separate counter covers a
delegated realization. A reader supplies those bindings before interpreting
the readings. Replaying evidence does not introduce another execution.

Sum CPU increments over disjoint charges. Compose simultaneously sampled
memory gauges pointwise on disjoint accounting scopes before taking a peak.
Measured history can inform placement forecasts. A forecast does not witness
that a proposed assignment fits the current limits.
-/

namespace Hydra.EvaluationCost

variable {Time : Type*}

/-- CPU microseconds between two readings from the same cumulative counter
epoch. Missing, reversed, or decreasing readings do not establish a charge. -/
public def cpuDelta [LinearOrder Time] (reading : Time → Option ℕ) (start stop : Time) :
    Option ℕ := do
  let initial ← reading start
  let final ← reading stop
  if start ≤ stop ∧ initial ≤ final then some (final - initial) else none

/-- A measured CPU increment requires both endpoints in clock and counter order. -/
public theorem cpuDelta_eq_some_iff [LinearOrder Time] (reading : Time → Option ℕ)
    (start stop : Time) (used : ℕ) :
    cpuDelta reading start stop = some used ↔ start ≤ stop ∧
      ∃ initial final, reading start = some initial ∧ reading stop = some final ∧
        initial ≤ final ∧ final - initial = used := by
  cases first : reading start <;> cases last : reading stop <;>
    simp [cpuDelta, first, last, and_assoc]

/-- Splitting a measured interval at a valid common reading preserves its
CPU charge. Both increments use the same counter epoch. -/
public theorem cpuDelta_split [LinearOrder Time] (reading : Time → Option ℕ)
    {start middle stop : Time} {left right : ℕ}
    (first : cpuDelta reading start middle = some left)
    (second : cpuDelta reading middle stop = some right) :
    cpuDelta reading start stop = some (left + right) := by
  obtain ⟨startToMiddle, initial, shared, startRead, middleRead, firstOrder, rfl⟩ :=
    (cpuDelta_eq_some_iff _ _ _ _).mp first
  obtain ⟨middleToStop, nextStart, final, repeated, stopRead, secondOrder, rfl⟩ :=
    (cpuDelta_eq_some_iff _ _ _ _).mp second
  have nextStartEq : nextStart = shared := Option.some.inj (repeated.symm.trans middleRead)
  subst nextStart
  refine (cpuDelta_eq_some_iff _ _ _ _).mpr
    ⟨startToMiddle.trans middleToStop, initial, final, startRead, stopRead,
      firstOrder.trans secondOrder, ?_⟩
  rw [add_comm, Nat.sub_add_sub_cancel secondOrder firstOrder]

/-- Total CPU microseconds of distinct physical charges. A charge describes
part of an execution rather than a delivery of its telemetry. -/
public def cpuTotal {Charge : Type*} (used : Charge → ℕ) (charges : Finset Charge) : ℕ :=
  ∑ charge ∈ charges, used charge

/-- Combining scopes charges their overlap once. Summing the individual
totals would include every common charge twice. -/
public theorem cpuTotal_union_add_inter {Charge : Type*} [DecidableEq Charge]
    (used : Charge → ℕ) (left right : Finset Charge) :
    cpuTotal used (left ∪ right) + cpuTotal used (left ∩ right) =
      cpuTotal used left + cpuTotal used right :=
  Finset.sum_union_inter

/-- Peak bytes at the supplied sample times for one accounting gauge. -/
public def sampledPeak (times : Finset Time) (bytes : Time → ℕ) : ℕ :=
  times.sup bytes

/-- A sampled peak requires a nonempty time set and one reading at each time. -/
public noncomputable def observeSampledPeak (times : Finset Time) (reading : Time → Option ℕ) :
    Option ℕ := by
  classical
  exact if times.Nonempty ∧ ∀ time ∈ times, (reading time).isSome then
    some (sampledPeak times (fun time => (reading time).getD 0))
  else none

/-- A sample of zero bytes can be evidence. Missing samples prevent the claimed
peak over the requested time set. -/
public theorem observeSampledPeak_eq_none_iff (times : Finset Time) (reading : Time → Option ℕ) :
    observeSampledPeak times reading = none ↔
      times = ∅ ∨ ∃ time ∈ times, reading time = none := by
  classical
  by_cases empty : times = ∅
  · simp [empty, observeSampledPeak]
  · have nonempty := Finset.ne_empty_iff_nonempty.mp empty
    simp [observeSampledPeak, empty, nonempty]

/-- A reported maximum is attained at a supplied sample and bounds the
readings at all supplied times. The statement only covers those times. -/
public theorem observeSampledPeak_eq_some_iff (times : Finset Time)
    (reading : Time → Option ℕ) (peak : ℕ) :
    observeSampledPeak times reading = some peak ↔
      (∃ time ∈ times, reading time = some peak) ∧
      ∀ time ∈ times, ∃ bytes, reading time = some bytes ∧ bytes ≤ peak := by
  classical
  let bytesAt := fun time => (reading time).getD 0
  constructor
  · intro observed
    have complete : times.Nonempty ∧ ∀ time ∈ times, (reading time).isSome := by
      by_contra incomplete
      simp [observeSampledPeak, incomplete] at observed
    rw [observeSampledPeak, ite_eq_left complete, Option.some.injEq] at observed
    have peakEq : times.sup bytesAt = peak := observed
    obtain ⟨time, sampled, reaches⟩ := Finset.exists_mem_eq_sup times complete.1 bytesAt
    obtain ⟨bytes, atTime⟩ := Option.isSome_iff_exists.mp (complete.2 time sampled)
    refine ⟨⟨time, sampled, ?_⟩, ?_⟩
    · have equal : bytes = peak := by simpa [bytesAt, atTime] using reaches.symm.trans peakEq
      exact atTime.trans (congrArg some equal)
    · intro sample member
      obtain ⟨used, value⟩ := Option.isSome_iff_exists.mp (complete.2 sample member)
      have bound : bytesAt sample ≤ times.sup bytesAt := Finset.le_sup member
      exact ⟨used, value, by simpa [bytesAt, value, peakEq] using bound⟩
  · rintro ⟨⟨time, sampled, reaches⟩, bounds⟩
    have complete : times.Nonempty ∧ ∀ t ∈ times, (reading t).isSome := by
      refine ⟨⟨time, sampled⟩, ?_⟩
      intro t member
      obtain ⟨_, readingEq, _⟩ := bounds t member
      exact Option.isSome_of_eq_some readingEq
    have peakEq : times.sup bytesAt = peak := le_antisymm
      (Finset.sup_le (fun t member => by
        obtain ⟨_, readingEq, bound⟩ := bounds t member
        simpa [bytesAt, readingEq] using bound))
      (by
        have bound : bytesAt time ≤ times.sup bytesAt := Finset.le_sup sampled
        simpa [bytesAt, reaches] using bound)
    rw [observeSampledPeak, ite_eq_left complete, Option.some.injEq]
    exact peakEq

/-- Combining sample windows takes the maximum of their peaks for one gauge.
Retransmitting the same samples leaves the union unchanged. -/
public theorem sampledPeak_split [DecidableEq Time] (left right : Finset Time)
    (bytes : Time → ℕ) :
    sampledPeak (left ∪ right) bytes = max (sampledPeak left bytes) (sampledPeak right bytes) :=
  Finset.sup_union

/-- At aligned times a sum of individual peaks bounds the peak of the
combined gauge. The charges themselves must be additive at each time. -/
public theorem sampledPeak_add_le (times : Finset Time) (left right : Time → ℕ) :
    sampledPeak times (left + right) ≤ sampledPeak times left + sampledPeak times right := by
  apply Finset.sup_le
  intro time member
  exact Nat.add_le_add (Finset.le_sup member) (Finset.le_sup member)

/-- If two additive gauges are never nonzero together at the sample times,
their combined peak is the greater individual peak. -/
public theorem sampledPeak_add_of_disjoint_support (times : Finset Time)
    (left right : Time → ℕ)
    (separate : Disjoint (Function.support left ∩ ↑times) (Function.support right ∩ ↑times)) :
    sampledPeak times (left + right) = max (sampledPeak times left) (sampledPeak times right) := by
  change times.sup (left + right) = times.sup left ⊔ times.sup right
  rw [← Finset.sup_sup]
  apply Finset.sup_congr rfl
  intro time sampled
  by_cases noLeft : left time = 0
  · simp [noLeft]
  · have noRight : right time = 0 := by
      by_contra nonzero
      exact Set.disjoint_left.mp separate ⟨Function.mem_support.mpr noLeft, sampled⟩
        ⟨Function.mem_support.mpr nonzero, sampled⟩
    simp [noRight]

/-- Identical per-execution peaks allow different simultaneous load.
Both two-sample arrangements give each execution a peak of one byte. -/
public theorem same_individual_peaks_different_overlap :
    let times : Finset Bool := {false, true}
    let first (time : Bool) : ℕ := if time then 0 else 1
    let staggered (time : Bool) : ℕ := if time then 1 else 0
    sampledPeak times first = sampledPeak times staggered ∧
      sampledPeak times (first + first) = 2 ∧ sampledPeak times (first + staggered) = 1 := by
  simp [sampledPeak, Finset.sup_insert]

end Hydra.EvaluationCost
