module

import all Init.Data.Array.Subarray
import all Init.Data.Stream
public import HydraPlanning.RecordingForecast.Coverage
import all HydraPlanning.RecordingForecast.Coverage
import all HydraPlanningFiles.RecordingForecast
import all HydraSystemLaws.Placement.RecordingForecast.Selection
import all HydraPlacement.CommonDimensions
import HydraMetering.PhaseAlignment

/-! A partial first interval cannot supply an advisory reading. -/

namespace Hydra.Scheduler.RecordingForecast

open Hydra.Usage.PhaseRecording (Recording)
open Hydra.Usage.PhaseAlignment
open PhaseTelemetry (Grid Series)
variable {offer : Offer} {grid : Grid} {r : Recording} {acq : Nat}

/-- Every local cell, including a measured zero, starts at or after the
first aligned reading. Nonlocal structural zeros are not measurements. -/
public theorem Offer.aligned {series : Series} {i n : Nat}
    (locality : series.worker = offer.selection.worker)
    (measured : (offer.recordedCharges grid r acq series)[i]? = some (.ok n)) :
    offer.offsetUsec + r.offsetUsec ≤ i * grid.slotUsec := by
  simp only [Offer.recordedCharges, seriesCharges, locality, bne_self_eq_false, Bool.false_eq_true,
    ite_false] at measured
  generalize PhaseTelemetry.checkMeasurement _ _ _ _ = check at measured
  cases check with
  | error => simp [Array.getElem?_replicate] at measured
  | ok =>
    simp only [sweep_eq_map, Array.getElem?_map, Array.getElem?_range] at measured
    split at measured
    · simp only [Option.map_some] at measured
      split at measured
      · rename_i eq
        exact ((estimate_eq_some_iff ..).mp eq).2.1
      · cases measured
    · contradiction

private def columns (xs : Array Series) : Array Column :=
  xs.flatMap fun series => series.held.mapIdx fun i x => ⟨series, i, x⟩

private theorem layout (offer : Offer) (grid : Grid) (r : Recording) (acq : Nat) (xs : Array Series) :
    let values := xs.flatMap (offer.recordedCharges grid r acq)
    (columns xs).size = values.size ∧
    ∀ (i : Nat) (col : Column) (n : Nat), (columns xs)[i]? = some col → col.series.worker = offer.selection.worker →
      values[i]? = some (.ok n) → offer.offsetUsec + r.offsetUsec ≤ col.slot * grid.slotUsec := by
  rw [← xs.toArray_toList]
  generalize xs.toList = ys
  induction ys using List.reverseRecOn with
  | nil => simp [columns]
  | append_singleton ys series ih =>
    rw [show (ys ++ [series]).toArray = ys.toArray.push series by simp]
    let xs := ys.toArray
    dsimp only [columns] at *
    rw [Array.flatMap_push, Array.flatMap_push]
    constructor
    · simp only [Array.size_append, Array.size_mapIdx, ih.1, Offer.recordedCharges, seriesCharges]
      split <;> simp [sweep_eq_map]
      split <;> simp
    intro i col n found target value
    by_cases lt : i < (columns xs).size <;> dsimp only [columns, xs] at lt
    · rw [Array.getElem?_append_left lt] at found
      rw [Array.getElem?_append_left (ih.1 ▸ lt)] at value
      exact ih.2 i _ _ found target value
    have le := Nat.le_of_not_lt lt
    rw [Array.getElem?_append_right le, Array.getElem?_mapIdx] at found
    rw [Array.getElem?_append_right (ih.1 ▸ le), ← ih.1] at value
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact Offer.aligned target value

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
  obtain ⟨rfl, size, valid⟩ := prior
  simp only [Std.Stream.next?] at step
  split at step
  · cases step
    refine ⟨rfl, ?_, ?_⟩
    · rw [Array.size_push, ← size]
      rfl
    intro i n measured
    rw [Array.getElem?_push] at measured
    split at measured
    · rename_i same
      have bound := rest.stop_le_array_size
      rw [same, ← size, Array.getElem?_eq_getElem (by omega)]
      simp only [Except.toOption] at measured
      split at measured <;> simp_all
    · exact valid i n measured
  · contradiction

private def Supplied (values : Array (Except String Nat)) (rows : Array CommonDimensions.Row) : Prop :=
  ∃ row ∈ rows, ∀ (i n : Nat), row[i]? = some (some n) → values[i]? = some (.ok n)

private theorem Supplied.push {values rows row} (used : Supplied values rows) :
    Supplied values (rows.push row) := by
  obtain ⟨_, mem, ok⟩ := used
  exact ⟨_, Array.mem_push.mpr (.inl mem), ok⟩

private theorem supported {workers : Array String} {rows : Array CommonDimensions.Row}
    (used : Supplied (grid.series.flatMap (offer.recordedCharges grid r acq)) rows)
    (dest : offer.selection.worker ∈ workers)
    {i : Nat} {col : Column} (found : (columns grid.series)[i]? = some col)
    (kept : i ∈ CommonDimensions.keep workers ((columns grid.series).map Column.dimension) rows) :
    offer.offsetUsec + r.offsetUsec ≤ col.slot * grid.slotUsec := by
  obtain ⟨w, key, ⟨⟨_, first⟩, _⟩, peers⟩ := CommonDimensions.peer_kept _ _ kept
  obtain ⟨j, _, ⟨_, other⟩, known⟩ := peers _ dest
  obtain ⟨row, mem, cells⟩ := used
  obtain ⟨n, read⟩ := known _ mem
  rw [Array.getElem?_map, found] at first
  rw [Array.getElem?_map] at other
  obtain ⟨target, atTarget, same⟩ := Option.map_eq_some_iff.mp other
  have toWorker : target.series.worker = offer.selection.worker := congrArg Prod.fst same
  have slot : target.slot = col.slot := by
    have eq := (congrArg (fun d => d.2.1) same).trans
      (congrArg (fun d => d.2.1) (Option.some.inj first)).symm
    exact congrArg (fun k => k.2.1) eq
  rw [← slot]
  exact (layout ..).2 j target n atTarget toWorker (cells _ _ read)

variable {cfg : Config} {history : Array Recording} {out : Report}

/-- Each retained resource comes from a slot beginning at or after this
offer’s first aligned reading. If that reading is late,
a nonempty projection contains fewer columns than the original grid. -/
public theorem project_alignment
    (member : offer ∈ cfg.offers) (chosen : offer.selection.select history cfg.cutMs = .ok r)
    (done : project cfg history acq = .ok out) :
    (∀ res ∈ out.report.resources, ∃ series ∈ cfg.grid.series, ∃ i < series.held.size,
      res.name = PhaseTelemetry.name series.worker series.metric i ∧
      offer.offsetUsec + r.offsetUsec ≤ i * cfg.grid.slotUsec) ∧
    (0 < offer.offsetUsec + r.offsetUsec → out.report.resources ≠ #[] →
      out.report.resources.size < (cfg.grid.series.toList.map fun s => s.held.size).sum) := by
  unfold project at done
  obtain ⟨_, _, loop⟩ := bind_ok done
  obtain ⟨rows, filled, finish⟩ := bind_ok loop
  let values := cfg.grid.series.flatMap (offer.recordedCharges cfg.grid r acq)
  have used : Supplied values rows.1 := by
    suffices all : offer ∈ cfg.offers.toList.reverse → Supplied values rows.1 from all (by simpa)
    refine loop_inv (fun past z => offer ∈ past → Supplied values z.1) (by simp) ?_ filled
    intro x _ u v past one prior
    dsimp only at one
    cases selected : x.selection.select history cfg.cutMs with
    | error msg =>
      rw [selected] at one
      cases one
      intro mem
      rcases List.mem_cons.mp mem with rfl | h
      · rw [chosen] at selected; contradiction
      · exact (prior h).push
    | ok found =>
      rw [selected] at one
      obtain ⟨_, ret, one⟩ := bind_ok one
      cases ret
      split at one <;> obtain ⟨state, built, last⟩ := bind_ok one <;> cases last
      all_goals
        intro mem
        rcases List.mem_cons.mp mem with rfl | h
        · rw [chosen] at selected
          cases selected
          have copied : Copied values state.2.1 state.2.2 := by
            refine loop_inv (fun _ z => Copied values z.2.1 z.2.2) (empty _) ?_ built
            intro col _ a b _ step old
            split at step
            · cases step; exact old
            · rename_i value tail read
              split at step <;> cases step <;> exact copy old read
          exact ⟨_, Array.mem_push.mpr (.inr rfl), copied.2.2⟩
        · exact (prior h).push
  obtain ⟨base, built, final⟩ := bind_ok finish
  let Valid := fun (res : Snapshot.Resource) =>
    ∃ series ∈ cfg.grid.series, ∃ i < series.held.size,
      res.name = PhaseTelemetry.name series.worker series.metric i ∧
      offer.offsetUsec + r.offsetUsec ≤ i * cfg.grid.slotUsec
  let offset := offer.offsetUsec + r.offsetUsec
  let Inv (past : List (Column × Nat)) (rs : Array Snapshot.Resource) :=
    (∀ res ∈ rs, Valid res) ∧ rs.size ≤ past.length ∧
      (rs.size = past.length → ∀ p ∈ past, offset ≤ p.1.slot * cfg.grid.slotUsec)
  have ok : Inv (columns cfg.grid.series).zipIdx.toList.reverse base.2 := by
    refine loop_inv (fun past z => Inv past z.2) (by simp [Inv]) ?_ built
    rintro ⟨col, i⟩ mem a b past step old
    dsimp only at step
    split at step
    · rename_i kept
      simp only [Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList,
        List.contains_iff_mem, Array.mem_toList_iff] at kept
      split at step
      · cases step
        have idx := Array.mem_zipIdx mem
        have found : (columns cfg.grid.series)[i]? = some col := by
          rw [Array.getElem?_eq_getElem (by simpa [columns] using idx.2.1)]
          exact congrArg some idx.2.2.symm
        have aligned := supported used
          (Array.mem_map_of_mem (f := fun o : Offer => o.selection.worker) member) found kept
        refine ⟨?_, by simpa using old.2.1, ?_⟩
        · intro res got
          rcases Array.mem_push.mp got with prev | rfl
          · exact old.1 _ prev
          obtain ⟨series, present, hit⟩ := Array.mem_flatMap.mp
            (show col ∈ columns cfg.grid.series from Array.mem_iff_getElem?.mpr ⟨i, found⟩)
          obtain ⟨slot, bound, rfl⟩ := Array.mem_mapIdx.mp hit
          exact ⟨_, present, slot, bound, rfl, aligned⟩
        · intro eq p prev
          rcases List.mem_cons.mp prev with rfl | present
          · exact aligned
          · exact old.2.2 (by simpa using eq) p present
      · cases step
    · cases step
      refine ⟨old.1, Nat.le_succ_of_le old.2.1, fun eq => ?_⟩
      exact absurd eq (Nat.ne_of_lt (Nat.lt_succ_of_le old.2.1))
  have short (late : 0 < offset) (nonempty : base.2 ≠ #[]) :
      base.2.size < (cfg.grid.series.toList.map fun s => s.held.size).sum := by
    have length : (columns cfg.grid.series).zipIdx.toList.reverse.length =
        (cfg.grid.series.toList.map fun s => s.held.size).sum := by
      simp [columns]
    rw [← length]
    apply Nat.lt_of_le_of_ne ok.2.1
    intro eq
    obtain ⟨res, member⟩ := List.exists_mem_of_ne_nil base.2.toList (by simpa using nonempty)
    obtain ⟨series, hs, i, hi, _⟩ := ok.1 res (Array.mem_toList_iff.mp member)
    have pos : 0 < series.held.size := Nat.zero_lt_of_lt hi
    let first : Column := ⟨series, 0, series.held[0]⟩
    have mem : first ∈ columns cfg.grid.series :=
      Array.mem_flatMap.mpr ⟨series, hs, Array.mem_mapIdx.mpr ⟨0, pos, rfl⟩⟩
    obtain ⟨k, atK⟩ := Array.getElem?_of_mem mem
    have kept : (first, k) ∈ (columns cfg.grid.series).zipIdx.toList.reverse := by
      rw [List.mem_reverse, Array.mem_toList_iff]
      exact Array.mem_iff_getElem?.mpr ⟨k, by simp [Array.getElem?_zipIdx, atK]⟩
    have impossible := ok.2.2 eq _ kept
    simp [first] at impossible
    exact Nat.not_lt_zero _ (impossible ▸ late)
  dsimp only at final
  split at final
  · cases final; exact ⟨ok.1, short⟩
  · obtain ⟨_, _, ret⟩ := bind_ok final
    cases ret
    exact ⟨ok.1, short⟩

/-- When every original grid column is required, late alignment alone
blocks complete coverage. Series for unused workers can reduce the
required count and are outside this counting argument. -/
public theorem complete_refused
    (member : offer ∈ cfg.offers) (chosen : offer.selection.select history cfg.cutMs = .ok r)
    (done : project cfg history acq = .ok out)
    (late : 0 < offer.offsetUsec + r.offsetUsec)
    (required : out.report.resources ≠ #[] →
      out.required.size = (cfg.grid.series.toList.map fun s => s.held.size).sum) :
    ∃ reason, out.checkCoverage .complete = .error reason := by
  cases check : out.checkCoverage .complete with
  | error reason => exact ⟨reason, rfl⟩
  | ok _ =>
    obtain ⟨present, names⟩ := (out.checkCoverage_iff _).mp check
    have lt := (project_alignment member chosen done).2 late present
    rw [← required present, ← names rfl, Array.size_map] at lt
    exact absurd lt (Nat.lt_irrefl _)

/-- If every series has at most one slot, a late offer leaves
nothing for either mode, independently of held load and counter values. -/
public theorem single_refused
    (member : offer ∈ cfg.offers) (chosen : offer.selection.select history cfg.cutMs = .ok r)
    (done : project cfg history acq = .ok out)
    (late : 0 < offer.offsetUsec + r.offsetUsec)
    (single : ∀ s ∈ cfg.grid.series, s.held.size ≤ 1) (mode : Coverage) :
    out.checkCoverage mode = .error .noCommon := by
  have empty : out.report.resources = #[] := by
    apply Array.eq_empty_iff_forall_not_mem.mpr
    intro res present
    obtain ⟨s, hs, i, hi, _, aligned⟩ := (project_alignment member chosen done).1 res present
    have zero : i = 0 := Nat.eq_zero_of_le_zero <| Nat.le_of_lt_succ (hi.trans_le (single s hs))
    simp [zero] at aligned
    omega
  simp [Report.checkCoverage, empty]

end Hydra.Scheduler.RecordingForecast
