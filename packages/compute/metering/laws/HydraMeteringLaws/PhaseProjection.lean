module

public import HydraMetering.PhaseAlignment
public import HydraMetering.EvaluationCost
import all HydraMetering.PhaseAlignment
import HydraMeteringLaws.EvaluationCost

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
  rw [estimate_eq_some_iff, observeSampledPeak_eq_some_iff]
  rw [and_iff_right positive, and_iff_right left, and_iff_right durations, and_iff_right right]
  simp only [mem_samples]

end Hydra.Usage.PhaseProjection
