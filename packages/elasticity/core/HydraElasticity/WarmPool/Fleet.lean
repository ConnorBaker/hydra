module

public import HydraElasticity.WarmPool.Pressure
public import Batteries.Data.List.Basic
import Mathlib.Data.List.SplitLengths
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Assign the enrolled roster to stable serial lanes once, before polling.
The provider and optional pressure link travel with their configured worker. -/

namespace Hydra.Controller.WarmPool.Fleet

/-- One configured worker and its private provider state. -/
public structure Descriptor where
  /-- Stable identity and warm floor. -/
  worker : Worker
  /-- Display name used in progress reports. -/
  name : String
  /-- Conditional writer for this worker. -/
  provider : Provider
  /-- Optional prewarming input for this worker. -/
  link : Option Pressure.Rule

/-- Per-worker state carried between successive turns. -/
public structure State where
  /-- Stable assignment for this process. -/
  descriptor : Descriptor
  /-- Idle evidence since the last uninterrupted interval began. -/
  idle : Option Idle := none
  /-- Elapsed end time of the last consumed pressure sample. -/
  seen : Nat := 0

private def widths (size count : Nat) : List Nat :=
  let extra := size % count
  List.replicate extra (size / count + 1) ++ List.replicate (count - extra) (size / count)

/-- Split the roster in order. Give one extra worker to each of the first
few lanes when the workers cannot be divided evenly. The caller requires
positive parallelism. A zero limit creates no lanes. -/
public def lanes (parallelism : Nat) (roster : Array Descriptor) : Array (Array State) :=
  if parallelism = 0 then #[] else
    let sizes := widths roster.size (min parallelism roster.size)
    let states := roster.toList.map fun d => ({ descriptor := d } : State)
    ((sizes.splitLengths states).map List.toArray).toArray

private theorem widths_sum (size : Nat) {limit : Nat} (positive : 0 < limit) :
    (widths size (min limit size)).sum = size := by
  by_cases zero : size = 0
  · simp [widths, zero]
  have smaller := Nat.mod_lt size (show 0 < min limit size by omega)
  simp only [widths, List.sum_append, List.sum_const_nat, Nat.mul_add, Nat.mul_one, Nat.sub_mul]
  have le := Nat.mul_le_mul_right (size / min limit size) smaller.le
  have total := Nat.mod_add_div size (min limit size)
  omega

/-- The parallelism limit and roster size both bound the number of lanes. -/
public theorem lanes_count (parallelism : Nat) (roster : Array Descriptor) :
    (lanes parallelism roster).size = min parallelism roster.size := by
  by_cases zero : parallelism = 0
  · simp [lanes, zero]
  by_cases empty : roster.size = 0
  · simp [lanes, widths, zero, empty]
  have smaller := Nat.mod_lt roster.size (show 0 < min parallelism roster.size by omega)
  simp only [lanes, zero, ↓reduceIte, List.size_toArray, List.length_map, List.length_splitLengths,
    widths, List.length_append, List.length_replicate]
  omega

variable {parallelism : Nat}

/-- Concatenating the lanes recovers the ordered roster, each with its
original provider and pressure rule and no prior observations. -/
public theorem lanes_preserve (positive : 0 < parallelism) (roster : Array Descriptor) :
    ((lanes parallelism roster).toList.map Array.toList).flatten =
      roster.toList.map fun d => ({ descriptor := d } : State) := by
  simp [lanes, Nat.ne_of_gt positive, Function.comp_def]
  apply List.flatten_splitLengths
  simp [widths_sum roster.size positive]

/-- Distinct configured claimants stay distinct within and across lanes. -/
public theorem lanes_disjoint (positive : 0 < parallelism) {roster : Array Descriptor}
    (unique : (roster.toList.map (·.worker.claimant)).Nodup) :
    let groups := (lanes parallelism roster).toList.map fun lane =>
      lane.toList.map (·.descriptor.worker.claimant)
    (∀ group ∈ groups, group.Nodup) ∧ groups.Pairwise List.Disjoint := by
  have all := congrArg (List.map fun s : State => s.descriptor.worker.claimant)
    (lanes_preserve positive roster)
  rw [List.map_flatten, List.map_map, List.map_map] at all
  apply List.nodup_flatten.mp
  erw [all]
  exact unique

/-- The lanes are nonempty and differ by at most one worker. -/
public theorem lanes_balanced (positive : 0 < parallelism) (roster : Array Descriptor)
    (lane : Array State) (member : lane ∈ lanes parallelism roster) :
    let count := min parallelism roster.size
    0 < lane.size ∧ (lane.size = roster.size / count ∨ lane.size = roster.size / count + 1) := by
  have sizes : (lanes parallelism roster).toList.map Array.size =
      widths roster.size (min parallelism roster.size) := by
    simp only [lanes, Nat.ne_of_gt positive, ↓reduceIte, List.toList_toArray, List.map_map,
      Function.comp_def, List.size_toArray]
    apply List.map_splitLengths_length
    simp [widths_sum roster.size positive]
  have width := List.mem_map_of_mem (f := Array.size)
    (show lane ∈ (lanes parallelism roster).toList by simpa using member)
  rw [sizes] at width
  simp only [widths, List.mem_append, List.mem_replicate] at width
  have present : 0 < roster.size := by
    by_contra! empty
    simp [Nat.eq_zero_of_le_zero empty] at width
  have lower := Nat.div_pos (min_le_right parallelism roster.size) (by omega)
  omega

/-- Reconcile one configured worker. A failed pressure check supplies no
signal or new watermark. Reconciliation errors discard idle evidence but
retain any watermark already returned by the check. -/
public def turn (ledger : Ledger) (graceMs : Nat)
    (check : Pressure.Rule → Worker → Nat → IO (Nat × Option Nat))
    (state : State) : IO (State × Option Nat × Except IO.Error Action) := do
  let worker := state.descriptor.worker
  let pressure := match state.descriptor.link with
    | some rule => check rule worker state.seen
    | none => pure (state.seen, none)
  let (seen, signal) ← try pressure catch _ => pure (state.seen, none)
  let effective := Pressure.effective worker signal
  match ← (reconcile ledger state.descriptor.provider graceMs IO.monoMsNow effective state.idle).toBaseIO with
  | .error error => return ({ state with idle := none, seen }, signal, .error error)
  | .ok (idle, action) => return ({ state with idle, seen }, signal, .ok action)

end Hydra.Controller.WarmPool.Fleet
