module

public import HydraMetering.PhaseAlignment
import all HydraMetering.PhaseAlignment

/-! Correctness of `PhaseAlignment.sweepSeries` against independent per-slot
`estimateSeries` projection, including zero-duration points at slot boundaries,
`assumeFinished`, and per-cell `Except String` errors. -/

namespace Hydra.Usage.PhaseAlignment

/-- Every cell returned by `sweepSeries` equals independent `estimateSeries`
projection at that grid index, with no preconditions on `width` or point durations. -/
public theorem sweepSeries_eq_map (points : Array PhaseProfile.Point)
    (value : PhaseProfile.Point → Option Nat) (width slots : Nat)
    (assumeFinished : Bool)
    (pastEndError : String := "slot extends past the tracked profile")
    (missingError : String := "profile point has no usable reading") :
    sweepSeries points value width slots assumeFinished pastEndError missingError =
      (Array.range slots).map
        (fun i => estimateSeries points value width (i * width) assumeFinished pastEndError missingError) := by
  unfold sweepSeries
  apply Array.toList_inj.mp
  rw [Array.toList_map, Array.toList_range, List.range_eq_range',
    scanWith_correct (points := points.toList) (offset := 0)]
  · simp [estimateSeries]
  · exact fun _ _ _ => rfl

end Hydra.Usage.PhaseAlignment
