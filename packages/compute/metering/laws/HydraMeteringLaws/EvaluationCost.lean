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

/-- A sample of zero bytes can be evidence. Missing samples prevent the claimed
peak over the requested time set. -/
public theorem observeSampledPeak_eq_none_iff (times : Finset Time) (reading : Time → Option ℕ) :
    observeSampledPeak times reading = none ↔
      times = ∅ ∨ ∃ time ∈ times, reading time = none := by
  classical
  by_cases empty : times = ∅
  · simp [empty, observeSampledPeak]
  · simp [observeSampledPeak, empty, Finset.ne_empty_iff_nonempty.mp empty]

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

/-- Combining sample windows takes the maximum of their peaks for one gauge.
Retransmitting the same samples leaves the union unchanged. -/
public theorem sampledPeak_split [DecidableEq Time] (left right : Finset Time)
    (bytes : Time → ℕ) :
    sampledPeak (left ∪ right) bytes = max (sampledPeak left bytes) (sampledPeak right bytes) :=
  Finset.sup_union

/-- At aligned times a sum of individual peaks bounds the peak of the
combined gauge. The charges themselves must be additive at each time. -/
public theorem sampledPeak_add_le (times : Finset Time) (left right : Time → ℕ) :
    sampledPeak times (left + right) ≤ sampledPeak times left + sampledPeak times right :=
  Finset.sup_le fun _ member => Nat.add_le_add (Finset.le_sup member) (Finset.le_sup member)

/-- If two additive gauges are never nonzero together at the sample times,
their combined peak is the greater individual peak. -/
public theorem sampledPeak_add_of_disjoint_support (times : Finset Time)
    (left right : Time → ℕ)
    (separate : Disjoint (Function.support left ∩ ↑times) (Function.support right ∩ ↑times)) :
    sampledPeak times (left + right) = max (sampledPeak times left) (sampledPeak times right) := by
  change times.sup (left + right) = times.sup left ⊔ times.sup right
  rw [← Finset.sup_sup]
  refine Finset.sup_congr rfl fun time sampled => ?_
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

/-- A point is included exactly when an occurrence intersects the slot. -/
public theorem mem_samples (points : Array Point) (offset start width : Nat) (p : Point) :
    p ∈ samples points offset start width ↔ Overlaps points.toList offset start width p := by
  classical
  rw [samples, Finset.mem_filter, List.mem_toFinset]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨before, after, eq, _⟩ := h
  exact List.mem_iff_append.mpr ⟨before, after, eq⟩

/-- For a positive slot fully covered by consecutive positive intervals,
alignment gives the sampled peak of the supplied point values, including
absence if a required value is unavailable. This describes recorded values
only. It does not bound physical demand between readings. -/
public theorem estimate_eq_observeSampledPeak (points : Array Point)
    (value : Point → Option Nat) (offset start width : Nat)
    (positive : 0 < width) (left : offset ≤ start)
    (durations : ∀ p ∈ points, 0 < p.runningUsec)
    (right : start + width ≤ offset + (points.toList.map Point.runningUsec).sum) :
    estimate points value offset start width =
      observeSampledPeak (samples points offset start width) value := by
  apply Option.ext
  intro v
  rw [estimate_eq_some_iff, observeSampledPeak_eq_some_iff,
    and_iff_right positive, and_iff_right left, and_iff_right durations, and_iff_right right]
  simp only [mem_samples]

end Hydra.Usage.PhaseProjection

/-!
At one physical cut, execution may be in any of several phases. A phase can
represent delayed start, staging, continuing work, or frozen work with memory
still charged. Given an enforced bound per phase, the envelope is the least
pointwise bound obtained from the possible phases of each allocation. This
construction does not infer phase coverage or enforce resource bounds.
-/

namespace Hydra.PhaseEnvelope

variable {Allocation Phase Resource Quantity : Type*}

/-- At one cut, consider every possible phase's charge for this resource. -/
public def envelope [SemilatticeSup Quantity] [OrderBot Quantity]
    (possible : Allocation → Finset Phase) (charge : Allocation → Phase → Resource → Quantity)
    (allocation : Allocation) (resource : Resource) : Quantity :=
  (possible allocation).sup (fun phase => charge allocation phase resource)

/-- A checked envelope bound transfers to actual simultaneous load when the
phase of every counted allocation is covered and every charge obeys its bound. -/
public theorem withinCapacity_of_envelope [AddCommMonoid Quantity] [SemilatticeSup Quantity]
    [OrderBot Quantity] [AddLeftMono Quantity] (limit : Resource → Quantity)
    (possible : Allocation → Finset Phase) (charge : Allocation → Phase → Resource → Quantity)
    (counted : Finset Allocation) (phaseAtCut : Allocation → Phase)
    (actual : Allocation → Resource → Quantity)
    (covered : ∀ allocation ∈ counted, phaseAtCut allocation ∈ possible allocation)
    (regulated : ∀ allocation ∈ counted, ∀ resource,
      actual allocation resource ≤ charge allocation (phaseAtCut allocation) resource)
    (fits : Capacity.withinCapacity limit (envelope possible charge) counted) :
    Capacity.withinCapacity limit actual counted := fun resource =>
  (Finset.sum_le_sum fun allocation member =>
    (regulated allocation member resource).trans
      (Finset.le_sup (f := fun phase => charge allocation phase resource)
        (covered allocation member))).trans (fits resource)

/-- For independent phase choices, some assignment attains the envelope's
sum of phase bounds in each coordinate. Choice is needed only for counted
allocations. -/
public theorem envelope_iff_independent_phases [AddCommMonoid Quantity] [LinearOrder Quantity]
    [OrderBot Quantity] [AddLeftMono Quantity] (limit : Resource → Quantity)
    (possible : Allocation → Finset Phase) (charge : Allocation → Phase → Resource → Quantity)
    (counted : Finset Allocation)
    (feasible : ∀ allocation ∈ counted, (possible allocation).Nonempty) :
    Capacity.withinCapacity limit (envelope possible charge) counted ↔
      ∀ selection : ↥counted → Phase,
        (∀ allocation : ↥counted, selection allocation ∈ possible allocation) →
        Capacity.withinCapacity limit
          (fun (allocation : ↥counted) resource => charge allocation (selection allocation) resource) counted.attach := by
  constructor
  · intro fits selection admissible resource
    calc
      Capacity.load (fun (allocation : ↥counted) dimension => charge allocation (selection allocation) dimension)
          counted.attach resource ≤
          ∑ allocation ∈ counted.attach, envelope possible charge allocation resource :=
        Finset.sum_le_sum fun allocation _ =>
          Finset.le_sup (f := fun phase => charge allocation phase resource) (admissible allocation)
      _ = Capacity.load (envelope possible charge) counted resource :=
        Finset.sum_attach counted (fun allocation => envelope possible charge allocation resource)
      _ ≤ limit resource := fits resource
  · intro all resource
    classical
    have attain (allocation : ↥counted) : ∃ phase ∈ possible allocation,
        envelope possible charge allocation resource = charge allocation phase resource :=
      Finset.exists_mem_eq_sup _ (feasible allocation allocation.property) _
    calc
      Capacity.load (envelope possible charge) counted resource =
          ∑ allocation ∈ counted.attach, envelope possible charge allocation resource :=
        (Finset.sum_attach counted (fun allocation => envelope possible charge allocation resource)).symm
      _ = Capacity.load (fun (allocation : ↥counted) dimension =>
          charge allocation (attain allocation).choose dimension) counted.attach resource :=
        Finset.sum_congr rfl fun allocation _ => (attain allocation).choose_spec.2
      _ ≤ limit resource := all (fun a => (attain a).choose) (fun a => (attain a).choose_spec.1) resource

/-- If two allocations can burst but can never burst together, the exact
marginal phase sets can overstate the joint simultaneous load. -/
public theorem correlated_phases_can_fit :
    let counted : Finset Bool := {false, true}
    let phases (_ : Bool) : Finset Bool := {false, true}
    let charge (_ : Bool) (burst : Bool) (_ : Unit) : ℕ := if burst then 3 else 1
    let limit (_ : Unit) : ℕ := 4
    let allowed (assignment : Bool → Bool) : Prop := assignment false ≠ assignment true
    (∀ assignment, allowed assignment →
      Capacity.withinCapacity limit (fun allocation resource => charge allocation (assignment allocation) resource)
        counted) ∧
    (∀ allocation phase, ∃ assignment, allowed assignment ∧ assignment allocation = phase) ∧
    ¬ Capacity.withinCapacity limit (envelope phases charge) counted := by
  dsimp only
  refine ⟨fun assignment compatible _ => ?_, fun allocation phase => ?_, fun fits => ?_⟩
  · cases left : assignment false <;> cases right : assignment true <;> simp_all [Capacity.load]
  · refine ⟨fun other => if other = allocation then phase else !phase, ?_, by simp⟩
    cases allocation <;> cases phase <;> decide
  · have bound := fits ()
    simp [Capacity.load, envelope, Finset.sup_insert] at bound

end Hydra.PhaseEnvelope
