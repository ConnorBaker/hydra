module

public import HydraMetering.PhaseAlignment
import all HydraMetering.PhaseAlignment

/-! Correctness of `PhaseAlignment.sweepSeries` against independent per-slot
`estimateSeries` projection, including zero-duration points at slot boundaries,
`assumeFinished`, and per-cell `Except String` errors. -/

namespace Hydra.Usage.PhaseAlignment

private theorem collectSeries_past_end (value : PhaseProfile.Point → Option Nat)
    (missingError : String) (s t : Nat) (ps : List PhaseProfile.Point) (left : Nat)
    (h : t ≤ left) (acc : Except String Nat) :
    collectSeries value missingError s t ps left acc = acc := by
  induction ps generalizing left with
  | nil => rfl
  | cons p ps ih =>
    have hno : pointIntersects s t left p = false := by
      unfold pointIntersects
      split <;> simp <;> omega
    simp only [collectSeries, hno, Bool.false_eq_true, ite_false]
    exact ih _ (by omega)

private theorem splitSeriesAt_correct (value : PhaseProfile.Point → Option Nat)
    (missingError : String) (s t : Nat) (ps : List PhaseProfile.Point) (left : Nat)
    (acc : Except String Nat) :
    let r := splitSeriesAt value missingError s t ps left acc
    r.1 = collectSeries value missingError s t ps left acc ∧
      ∀ a b, t ≤ a →
        collectSeries value missingError a b r.2.2 r.2.1 (.ok 0) =
        collectSeries value missingError a b ps left (.ok 0) := by
  induction ps generalizing left acc with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | cons p ps ih =>
    simp only [splitSeriesAt]
    by_cases drop : (left + p.runningUsec < t || (0 < p.runningUsec && left + p.runningUsec == t)) = true
    · simp only [drop, ite_true]
      have hdrop : left + p.runningUsec < t ∨ (0 < p.runningUsec ∧ left + p.runningUsec = t) := by
        simpa only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] using drop
      refine ⟨by rw [collectSeries]; exact (ih _ _).1, fun a b hab => ?_⟩
      rw [collectSeries]
      have hno : pointIntersects a b left p = false := by
        unfold pointIntersects
        split
        · rename_i hz
          have hp0 : p.runningUsec = 0 := beq_iff_eq.mp hz
          have hlt : left < a := by rcases hdrop with h | ⟨hpos, _⟩ <;> omega
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact Or.inl (by omega)
        · rename_i hnz
          have hppos : 0 < p.runningUsec := by
            have : p.runningUsec ≠ 0 := by simpa using hnz
            omega
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact Or.inr (by rcases hdrop with hlt | ⟨_, heq⟩ <;> omega)
      simp only [hno, Bool.false_eq_true, ite_false]
      exact (ih _ _).2 a b hab
    · simp only [drop, Bool.false_eq_true, ite_false]
      by_cases hlt : left < t
      · simp only [hlt, ite_true]
        have htail : t ≤ left + p.runningUsec := by
          by_cases hz : p.runningUsec = 0
          · simp [hz] at drop; omega
          · have : ¬ left + p.runningUsec < t := fun h => drop (by simp [h])
            omega
        exact ⟨by rw [collectSeries, collectSeries_past_end value missingError s t ps _ htail _],
          fun _ _ _ => trivial⟩
      · simp only [hlt, ite_false]
        have hno : pointIntersects s t left p = false := by
          unfold pointIntersects
          split <;> simp <;> omega
        refine ⟨?_, fun _ _ _ => trivial⟩
        rw [collectSeries]
        simp only [hno, Bool.false_eq_true, ite_false]
        exact (collectSeries_past_end value missingError s t ps _ (by omega) acc).symm

private theorem scanSeries_correct (points : Array PhaseProfile.Point)
    (value : PhaseProfile.Point → Option Nat) (width : Nat)
    (assumeFinished : Bool) (pastEndError missingError : String)
    (count i left : Nat) (ps : List PhaseProfile.Point) (acc : Array (Except String Nat))
    (rest : ∀ a b, i * width ≤ a →
      collectSeries value missingError a b ps left (.ok 0) =
      collectSeries value missingError a b points.toList 0 (.ok 0)) :
    (scanSeries value (points.toList.map PhaseProfile.Point.runningUsec).sum
      width assumeFinished pastEndError missingError count i left ps acc).toList =
    acc.toList ++ (List.range' i count).map
      (fun j => estimateSeries points value width (j * width) assumeFinished pastEndError missingError) := by
  induction count generalizing i left ps acc with
  | zero => simp [scanSeries]
  | succ count ih =>
    have step := splitSeriesAt_correct value missingError (i * width) (i * width + width) ps left (.ok 0)
    rw [scanSeries, List.range'_succ, List.map_cons]
    simp only
    rw [ih]
    · rw [Array.toList_push, List.append_assoc, List.singleton_append, step.1, rest _ _ (Nat.le_refl _)]
      simp [estimateSeries]
    · intro a b h
      rw [Nat.succ_mul] at h
      exact (step.2 a b h).trans (rest a b (by omega))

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
  rw [Array.toList_map, Array.toList_range, List.range_eq_range', scanSeries_correct]
  · rfl
  · exact fun _ _ _ => rfl

end Hydra.Usage.PhaseAlignment
