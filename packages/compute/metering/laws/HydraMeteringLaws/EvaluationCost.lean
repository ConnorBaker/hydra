module

public import HydraMetering.EvaluationCost
public import HydraMetering.PhaseAlignment
public import HydraCompletionApi.Capacity
public import Mathlib.Algebra.Group.Support
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import all HydraMetering.EvaluationCost
import all HydraMetering.PhaseAlignment
import all HydraCompletionApi.Capacity

/-! Resource metering laws: CPU delta, sampled peaks, phase projection, and phase envelopes. -/

namespace Hydra.EvaluationCost

variable {Time : Type*}

/-- A measured CPU increment requires both endpoints in clock and counter order. -/
private theorem cpuDelta_eq_some_iff [LinearOrder Time] (reading : Time → Option ℕ)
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
  obtain rfl : nextStart = shared := Option.some.inj (repeated.symm.trans middleRead)
  refine (cpuDelta_eq_some_iff _ _ _ _).mpr
    ⟨startToMiddle.trans middleToStop, initial, final, startRead, stopRead,
      firstOrder.trans secondOrder, ?_⟩
  rw [add_comm, Nat.sub_add_sub_cancel secondOrder firstOrder]

/-- Combining scopes charges their overlap once. Summing the individual
totals would include every common charge twice. -/
public theorem cpuTotal_union_add_inter {Charge : Type*} [DecidableEq Charge]
    (used : Charge → ℕ) (left right : Finset Charge) :
    cpuTotal used (left ∪ right) + cpuTotal used (left ∩ right) =
      cpuTotal used left + cpuTotal used right :=
  Finset.sum_union_inter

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
    obtain ⟨time, sampled, reaches⟩ := Finset.exists_mem_eq_sup times complete.1 bytesAt
    obtain ⟨bytes, atTime⟩ := Option.isSome_iff_exists.mp (complete.2 time sampled)
    refine ⟨⟨time, sampled, ?_⟩, fun sample member => ?_⟩
    · have equal : bytes = peak := by simpa [bytesAt, atTime] using reaches.symm.trans observed
      exact atTime.trans (congrArg some equal)
    · obtain ⟨used, value⟩ := Option.isSome_iff_exists.mp (complete.2 sample member)
      exact ⟨used, value, by simpa [bytesAt, value] using (Finset.le_sup (f := bytesAt) member).trans observed.le⟩
  · rintro ⟨⟨time, sampled, reaches⟩, bounds⟩
    have complete : times.Nonempty ∧ ∀ t ∈ times, (reading t).isSome :=
      ⟨⟨time, sampled⟩, fun t member =>
        Option.isSome_of_eq_some (bounds t member).choose_spec.1⟩
    have peakEq : times.sup bytesAt = peak := le_antisymm
      (Finset.sup_le fun t member => by
        obtain ⟨_, readingEq, bound⟩ := bounds t member
        simpa [bytesAt, readingEq] using bound)
      (by simpa [bytesAt, reaches] using Finset.le_sup (f := bytesAt) sampled)
    rw [observeSampledPeak, ite_eq_left complete, Option.some.injEq]
    exact peakEq

end Hydra.EvaluationCost

/-!
Read a slot of recorded intervals as a sampled peak. The observation is
indexed by the overlapping points. Repeated equal points have the same
value and contribute once to the maximum. An interval may cross a slot
boundary, so its recorded value can contribute to more than one slot.
-/

namespace Hydra.Usage.PhaseProjection

open PhaseProfile PhaseAlignment EvaluationCost

/-- Recorded points with at least one occurrence overlapping the slot. -/
public noncomputable def samples (points : Array Point) (offset start width : Nat) :
    Finset Point := by
  classical
  exact points.toList.toFinset.filter (Overlaps points.toList offset start width)

end Hydra.Usage.PhaseProjection
