module

public import HydraElasticity.WarmPool.Fleet
import all HydraElasticity.WarmPool.Fleet
import Mathlib.Data.List.SplitLengths
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Balance, preservation, and disjointness laws for warm-pool fleet lanes. -/

namespace Hydra.Controller.WarmPool.Fleet

private theorem splitLengths_eq {α : Type} (ns : List Nat) (xs : List α) :
    splitLengths ns xs = ns.splitLengths xs := by
  induction ns generalizing xs with
  | nil => simp [splitLengths, List.splitLengths]
  | cons n ns ih =>
    simp [splitLengths, List.splitLengths, List.splitAt_eq, ih]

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
  · simp [lanes, widths, zero, empty, splitLengths]
  have smaller := Nat.mod_lt roster.size (show 0 < min parallelism roster.size by omega)
  simp only [lanes, zero, ↓reduceIte, List.size_toArray, List.length_map, splitLengths_eq,
    List.length_splitLengths, widths, List.length_append, List.length_replicate]
  omega

variable {parallelism : Nat}

/-- Concatenating the lanes recovers the ordered roster, each with its
original provider and pressure rule and no prior observations. -/
public theorem lanes_preserve (positive : 0 < parallelism) (roster : Array Descriptor) :
    ((lanes parallelism roster).toList.map Array.toList).flatten =
      roster.toList.map fun d => ({ descriptor := d } : State) := by
  simp [lanes, Nat.ne_of_gt positive, Function.comp_def, splitLengths_eq]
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
      Function.comp_def, List.size_toArray, splitLengths_eq]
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
