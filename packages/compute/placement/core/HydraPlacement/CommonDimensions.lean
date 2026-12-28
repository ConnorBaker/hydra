module

public import Std.Data.HashSet.Lemmas

/-!
Compare a partial forecast using exactly the coordinates available on every
offered destination. Keys identify comparable measurements (metric, slot and relevant basis).
Repeated worker/key columns retain their own availability and position.
The same worker can occur in several offer rows. A known zero, including a
justified structural zero for an unrelated worker, is different from a gap.
These are advisory columns only. Hard resources remain with the planner.
-/

namespace Hydra.Scheduler.CommonDimensions

/-- Worker, common measurement key and optional held load, in grid order. -/
public abbrev Dimension (α : Type) := String × α × Option Nat

/-- One alternative's estimates in the original grid order. -/
public abbrev Row := Array (Option Nat)

/-- Lookup recovers the entire subsequence, including duplicates, in source order. -/
public theorem group_eq_filter {α β : Type} [BEq β] [Hashable β] [LawfulBEq β]
    (xs : List α) (key : α → β) (k : β) :
    (xs.groupByKey key)[k]?.getD [] = xs.filter (key · == k) := by
  unfold List.groupByKey
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases e : key x = k <;> simp [Std.HashMap.getElem?_alter, e, ih]

/-- Offered destinations and the columns supported across them, in grid order. -/
public structure Support where
  offered : Std.HashSet String
  mask : Array Bool

/-- One decision per column serves both ordered projection and omission diagnostics. -/
public def Support.indices (s : Support) : Array Nat :=
  (Array.range s.mask.size).filter fun i => s.mask[i]?.getD false

public theorem Support.mem_indices_iff (s : Support) (i : Nat) :
    i ∈ s.indices ↔ s.mask[i]?.getD false = true := by
  simp only [indices, Array.mem_filter, Array.mem_range]
  by_cases h : i < s.mask.size <;> simp [*]

variable {α : Type} (dimensions : Array (Dimension α)) (charges : Array Row)

/-- A column at its original position has the stated worker and key, a
known held load and a known value for each alternative. -/
@[expose] public def Supported (i : Nat) (worker : String) (key : α) : Prop :=
  (∃ held, dimensions[i]? = some (worker, key, some held)) ∧
    ∀ row ∈ charges, ∃ n, row[i]? = some (some n)

private def labels (offered : Std.HashSet String) :=
  dimensions.mapIdx fun i (worker, key, held) =>
    if held.isSome && offered.contains worker && charges.all (fun row => row[i]?.join.isSome)
    then some (worker, key) else none

private theorem label_eq (workers : Array String) (i : Nat) (worker : String) (key : α) :
    (labels dimensions charges (.ofArray workers))[i]?.join = some (worker, key) ↔
      Supported dimensions charges i worker key ∧ worker ∈ workers := by
  cases e : dimensions[i]? with
  | none => simp [labels, Supported, Array.getElem?_mapIdx, e]
  | some d =>
    obtain ⟨w, k, _ | held⟩ := d <;>
      simp [labels, Supported, Array.getElem?_mapIdx, e, Std.HashSet.ofArray_eq_ofList,
        Option.isSome_iff_exists, Option.join_eq_some_iff, Array.forall_mem_iff_forall_getElem] <;> grind

private def covers (offered : Std.HashSet String) (group : List (String × α)) : Bool :=
  Std.HashSet.ofList (group.map Prod.fst) == offered

/-- Keep complete columns for offered workers only, requiring the same key
on every destination. Compare sets once per key, not once per column;
duplicates cannot fill a gap. Malformed counts or widths disable comparison. -/
public def keep [BEq α] [Hashable α] [LawfulBEq α] (workers : Array String)
    (dimensions : Array (Dimension α)) (charges : Array Row) : Support :=
  let offered := Std.HashSet.ofArray workers
  ⟨offered, if workers.size == charges.size && charges.all (fun row => row.size == dimensions.size) then
    let cells := labels dimensions charges offered
    let peers := ((cells.toList.filterMap id).groupByKey Prod.snd).map fun _ => covers offered
    let empty := covers (α := α) offered []
    cells.map fun cell => cell.any fun (_, key) => peers[key]?.getD empty
  else #[]⟩

/-- Project a row using the same indices as the baseline, failing on any
missing coordinate. Each position reads its indicated original cell. -/
public def project? (indices : Array Nat) (row : Row) : Option (Array Nat) :=
  indices.mapM fun i => row[i]?.join

variable [BEq α] [Hashable α] [LawfulBEq α]

public theorem mem_offered_iff (workers : Array String) (w : String) :
    w ∈ (keep workers dimensions charges).offered ↔ w ∈ workers := by
  simp [keep, Std.HashSet.ofArray_eq_ofList]

/-- The complete intersection. An index survives precisely when the
matrix has the required shape and this offered worker's supported key is
also supported for every offered worker, including repeated destinations. -/
public theorem mem_keep_iff (workers : Array String) (i : Nat) :
    i ∈ (keep workers dimensions charges).indices ↔
      workers.size = charges.size ∧ (∀ row ∈ charges, row.size = dimensions.size) ∧
      ∃ worker key, Supported dimensions charges i worker key ∧ worker ∈ workers ∧
        ∀ w ∈ workers, ∃ j, Supported dimensions charges j w key := by
  simp only [Support.mem_indices_iff, keep, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem]
  split
  · rename_i shape
    have groups (w : String) (k : α) :
        (w, k) ∈ (labels dimensions charges (.ofArray workers)).toList.filterMap id ↔
          ∃ j, Supported dimensions charges j w k ∧ w ∈ workers := by
      simp only [List.mem_filterMap, id_eq, Array.mem_toList_iff, exists_eq_right,
        Array.mem_iff_getElem?, ← Option.join_eq_some_iff, label_eq]
    have access (f : String × α → Bool) (x : Option (Option (String × α))) :
        (x.map (·.any f)).getD false = x.join.any f := by cases x <;> rfl
    simp only [Array.getElem?_map, access, Option.any_eq_true, Prod.exists,
      Std.HashMap.getElem?_map, Option.getD_map, group_eq_filter, label_eq]
    simp only [covers, Std.HashSet.beq_iff_equiv, Std.HashSet.equiv_iff_forall_mem_iff,
      Std.HashSet.ofArray_eq_ofList, Std.HashSet.mem_ofList, List.contains_iff_mem,
      Array.mem_toList_iff, List.mem_map, Prod.exists, List.mem_filter, beq_iff_eq] at groups ⊢
    simp only [groups, exists_and_right, and_assoc]
    grind
  · rename_i bad; exact iff_of_false (by simp) fun h => bad ⟨h.1, h.2.1⟩

/-- Projection keeps the original column order without repeating an index. -/
public theorem keep_strict (workers : Array String) :
    (keep workers dimensions charges).indices.toList.Pairwise (· < ·) := by
  rw [Support.indices, Array.toList_filter, Array.toList_range]
  exact List.pairwise_lt_range.filter _

/-- Every surviving key has a surviving column at each offered destination. -/
public theorem peer_kept {workers : Array String} {i : Nat}
    (kept : i ∈ (keep workers dimensions charges).indices) :
    ∃ worker key, Supported dimensions charges i worker key ∧
      ∀ w ∈ workers, ∃ j ∈ (keep workers dimensions charges).indices,
        Supported dimensions charges j w key := by
  obtain ⟨count, widths, worker, key, good, _, peers⟩ := (mem_keep_iff ..).mp kept
  refine ⟨worker, key, good, ?_⟩
  intro w offered
  obtain ⟨j, supported⟩ := peers w offered
  exact ⟨j, (mem_keep_iff ..).mpr ⟨count, widths, w, key, supported, offered, peers⟩, supported⟩

private theorem project_spec (indices : Array Nat) (row : Row) :
    match project? indices row with
    | some values => values.map some = indices.map (fun i => row[i]?.join)
    | none => ¬indices.all (fun i => row[i]?.join.isSome) := by
  let f := fun i : Nat => row[i]?.join
  have spec (xs : List Nat) : match xs.mapM f with
      | some values => values.map some = xs.map f
      | none => ¬xs.all (fun i => (f i).isSome) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : f x <;> cases k : xs.mapM f <;> simp_all [List.mapM_cons]
  rw [project?, Array.mapM_eq_mapM_toList]
  have h := spec indices.toList
  cases k : indices.toList.mapM f <;> simp [k, ← Array.toList_inj, f] at h ⊢
  all_goals exact h

/-- Projection succeeds for the held load and every original offer row
when using the retained indices, even if only an empty grid remains. -/
public theorem project_keep (workers : Array String) (row : Row)
    (present : row = dimensions.map (·.2.2) ∨ row ∈ charges) :
    ∃ values, project? (keep workers dimensions charges).indices row = some values := by
  have known : (keep workers dimensions charges).indices.all (fun i => row[i]?.join.isSome) = true := by
    rw [Array.all_eq_true_iff_forall_mem]
    intro i member
    obtain ⟨_, _, worker, key, ⟨⟨held, found⟩, cells⟩, _, _⟩ := (mem_keep_iff ..).mp member
    rcases present with rfl | included
    · simp [Array.getElem?_map, found]
    · obtain ⟨n, h⟩ := cells row included
      simp [h]
  have spec := project_spec (keep workers dimensions charges).indices row
  cases h : project? (keep workers dimensions charges).indices row <;> simp_all

/-- Every projected position carries exactly the known value in its
original cell. Zero must already have been present in the input. -/
public theorem project_exact {indices : Array Nat} {row : Row} {values : Array Nat}
    (ok : project? indices row = some values) :
    values.size = indices.size ∧
      ∀ j (hj : j < indices.size), ∃ n, values[j]? = some n ∧ row[indices[j]]? = some (some n) := by
  have spec := project_spec indices row
  rw [ok] at spec
  have size : values.size = indices.size := by simpa using congrArg Array.size spec
  refine ⟨size, fun j hj => ?_⟩
  have within : j < values.size := size.symm ▸ hj
  refine ⟨values[j], Array.getElem?_eq_getElem within, Option.join_eq_some_iff.mp ?_⟩
  simpa [Array.getElem?_map, within, hj] using congrArg (·[j]?) spec.symm

end Hydra.Scheduler.CommonDimensions
