module

public import Std.Data.HashSet.Lemmas

/-!
Compare a partial forecast using exactly the coordinates available on every
offered destination. The caller supplies distinct worker/key pairs and keys
that identify comparable measurements (metric, slot and relevant basis).
The same worker can occur in several offer rows. A known zero, including a
justified structural zero for an unrelated worker, is different from a gap.
These are advisory columns only. Hard resources remain with the planner.
-/

namespace Hydra.Scheduler.CommonDimensions

/-- Worker, common measurement key and optional held load, in grid order. -/
public abbrev Dimension (α : Type) := String × α × Option Nat

/-- One alternative's estimates in the original grid order. -/
public abbrev Row := Array (Option Nat)

variable {α : Type} (dimensions : Array (Dimension α)) (charges : Array Row)

private def label (i : Nat) : Option (String × α) :=
  dimensions[i]?.bind fun (worker, key, held) => held.map fun _ => (worker, key)

/-- Indices with both a held load and a known value in every offer row,
before checking peer coverage. -/
public def completeColumns : Array Nat :=
  (Array.range dimensions.size).filter fun i =>
    (label dimensions i).isSome && charges.all fun row => row[i]?.join.isSome

/-- Offered destinations and the columns supported across them, in grid order. -/
public structure Support where
  offered : Std.HashSet String
  indices : Array Nat

/-- Keep complete columns for offered workers only, requiring the same key
on every destination. Malformed row counts or widths disable comparison.
No retained columns means no usable comparison. -/
public def keep [BEq α] [Hashable α] [LawfulBEq α] (workers : Array String)
    (dimensions : Array (Dimension α)) (charges : Array Row) : Support :=
  let offered := Std.HashSet.ofList workers.toList
  ⟨offered, if workers.size == charges.size && charges.all (fun row => row.size == dimensions.size) then
    let indices := completeColumns dimensions charges
    let available := Std.HashSet.ofList (indices.toList.filterMap (label dimensions))
    indices.filter fun i => (label dimensions i).any fun (worker, key) =>
      offered.contains worker && offered.all fun w => available.contains (w, key)
  else #[]⟩

/-- Project a row using the same indices as the baseline, failing on any
missing coordinate. Each position reads its indicated original cell. -/
public def project? (indices : Array Nat) (row : Row) : Option (Array Nat) :=
  indices.mapM fun i => row[i]?.join

/-- A column at its original position has the stated worker and key, a
known held load and a known value for each alternative. -/
@[expose] public def Supported (i : Nat) (worker : String) (key : α) : Prop :=
  (∃ held, dimensions[i]? = some (worker, key, some held)) ∧
    ∀ row ∈ charges, ∃ n, row[i]? = some (some n)

private theorem label_eq (i : Nat) (worker : String) (key : α) :
    label dimensions i = some (worker, key) ↔
      ∃ held, dimensions[i]? = some (worker, key, some held) := by
  cases h : dimensions[i]? with
  | none => simp [label, h]
  | some d =>
    obtain ⟨owner, metric, load⟩ := d
    cases load <;> simp [label, h]

private theorem mem_complete_label (i : Nat) (worker : String) (key : α) :
    i ∈ completeColumns dimensions charges ∧ label dimensions i = some (worker, key) ↔
      Supported dimensions charges i worker key := by
  rw [completeColumns, Array.mem_filter, Array.mem_range, Bool.and_eq_true,
    Array.all_eq_true_iff_forall_mem]
  simp only [Option.isSome_iff_exists, Option.join_eq_some_iff]
  constructor
  · rintro ⟨⟨_, _, known⟩, name⟩
    exact ⟨(label_eq ..).mp name, known⟩
  · rintro ⟨held, known⟩
    have name := (label_eq ..).mpr held
    obtain ⟨n, found⟩ := held
    exact ⟨⟨(Array.getElem?_eq_some_iff.mp found).choose, ⟨_, name⟩, known⟩, name⟩

variable [BEq α] [Hashable α] [LawfulBEq α]

/-- The complete intersection. An index survives precisely when the
matrix has the required shape and this offered worker's supported key is
also supported for every offered worker, including repeated destinations. -/
public theorem mem_keep_iff (workers : Array String) (i : Nat) :
    i ∈ (keep workers dimensions charges).indices ↔
      workers.size = charges.size ∧ (∀ row ∈ charges, row.size = dimensions.size) ∧
      ∃ worker key, Supported dimensions charges i worker key ∧ worker ∈ workers ∧
        ∀ w ∈ workers, ∃ j, Supported dimensions charges j w key := by
  simp only [keep]
  split
  · rename_i sizes
    simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at sizes
    simp only [Array.mem_filter, Option.any_eq_true, Prod.exists, Bool.and_eq_true,
      Std.HashSet.all_eq_true_iff_forall_mem, Std.HashSet.contains_iff_mem,
      Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_filterMap, Array.mem_toList_iff,
      mem_complete_label]
    constructor
    · rintro ⟨present, worker, key, name, offered, peers⟩
      exact ⟨sizes.1, sizes.2, worker, key, (mem_complete_label ..).mp ⟨present, name⟩, offered, peers⟩
    · rintro ⟨_, _, worker, key, supported, offered, peers⟩
      obtain ⟨present, name⟩ := (mem_complete_label ..).mpr supported
      exact ⟨present, worker, key, name, offered, peers⟩
  · rename_i bad
    simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at bad
    exact iff_of_false (by simp) fun h => bad ⟨h.1, h.2.1⟩

/-- Projection keeps the original column order without repeating an index. -/
public theorem keep_strict (workers : Array String) :
    (keep workers dimensions charges).indices.toList.Pairwise (· < ·) := by
  simp only [keep]
  split
  · simp only [completeColumns, Array.toList_filter, Array.toList_range]
    exact (List.pairwise_lt_range.filter _).filter _
  · simp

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
