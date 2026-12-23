module

public import HydraFoundation.Distinct
public import Std.Data.HashSet
import Std.Data.HashSet.Lemmas

/-! Equivalence between linear-time `HashSet`-backed uniqueness checks
(`allDistinct`, `allDistinctBy`) and `List.Nodup`. -/

public section

private theorem Array.allDistinctByGo_eq_true_iff {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : Array α) (key : α → β) (i : Nat) (seen : Std.HashSet β) :
    Array.allDistinctByGo xs key i seen = true ↔
      ((xs.toList.drop i).map key).Nodup ∧
        ∀ x ∈ (xs.toList.drop i).map key, x ∉ seen := by
  fun_induction Array.allDistinctByGo xs key i seen with
  | case1 i seen h k hmem =>
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      have h' : i < xs.toList.length := by simpa using h
      simpa using List.drop_eq_getElem_cons h'
    constructor
    · intro hfalse; cases hfalse
    · rintro ⟨_, hnotmem⟩
      exfalso
      apply hnotmem k _ (Std.HashSet.mem_iff_contains.mpr hmem)
      rw [hdrop, List.map_cons]
      exact .head _
  | case2 i seen h k hmem ih =>
    rw [ih]
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      have h' : i < xs.toList.length := by simpa using h
      simpa using List.drop_eq_getElem_cons h'
    rw [hdrop, List.map_cons, List.nodup_cons]
    simp only [List.mem_cons, forall_eq_or_imp, Std.HashSet.mem_insert, beq_iff_eq, not_or]
    have hk : k ∉ seen := by
      intro hm
      have hc := Std.HashSet.mem_iff_contains.mp hm
      simp [hmem] at hc
    constructor
    · rintro ⟨hnodup, hnotmem⟩
      refine ⟨⟨fun hm => (hnotmem k hm).1 rfl, hnodup⟩, hk, fun x hx => (hnotmem x hx).2⟩
    · rintro ⟨⟨hkm, hnodup⟩, _, hnotmem⟩
      refine ⟨hnodup, fun x hx => ⟨fun heq => hkm ?_, hnotmem x hx⟩⟩
      rw [← heq] at hx
      exact hx
  | case3 i seen h =>
    have hlen : xs.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
    simp [List.drop_eq_nil_of_le hlen]

/-- `Array.allDistinctBy` holds iff the mapped keys form a duplicate-free list. -/
private theorem Array.allDistinctBy_eq_true_iff_nodup {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : Array α) (key : α → β) :
    xs.allDistinctBy key = true ↔ (xs.toList.map key).Nodup := by
  unfold Array.allDistinctBy
  rw [Array.allDistinctByGo_eq_true_iff]
  simp [Std.HashSet.mem_iff_contains, Std.HashSet.contains_emptyWithCapacity]

/-- `Array.allDistinct` holds iff `xs.toList` has no duplicates. -/
theorem Array.allDistinct_eq_true_iff_nodup {α : Type u}
    [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (xs : Array α) :
    xs.allDistinct = true ↔ xs.toList.Nodup := by
  simpa [Array.allDistinct] using Array.allDistinctBy_eq_true_iff_nodup xs id

private theorem List.allDistinctByGo_eq_true_iff {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (key : α → β) (xs : List α) (seen : Std.HashSet β) :
    List.allDistinctByGo key xs seen = true ↔
      (xs.map key).Nodup ∧ ∀ x ∈ xs.map key, x ∉ seen := by
  fun_induction List.allDistinctByGo key xs seen with
  | case1 seen => simp
  | case2 x rest seen k hmem =>
    constructor
    · intro hfalse; cases hfalse
    · rintro ⟨_, hnotmem⟩
      exact absurd (Std.HashSet.mem_iff_contains.mpr hmem) (hnotmem k (by simp [k]))
  | case3 x rest seen k hmem ih =>
    rw [ih]
    rw [List.map_cons, List.nodup_cons]
    simp only [List.mem_cons, forall_eq_or_imp, Std.HashSet.mem_insert, beq_iff_eq, not_or]
    have hk : k ∉ seen := by
      intro hm
      have hc := Std.HashSet.mem_iff_contains.mp hm
      simp [hmem] at hc
    constructor
    · rintro ⟨hnodup, hnotmem⟩
      refine ⟨⟨fun hm => (hnotmem k hm).1 rfl, hnodup⟩, hk, fun y hy => (hnotmem y hy).2⟩
    · rintro ⟨⟨hkm, hnodup⟩, _, hnotmem⟩
      refine ⟨hnodup, fun y hy => ⟨fun heq => hkm ?_, hnotmem y hy⟩⟩
      rw [← heq] at hy
      exact hy

/-- `List.allDistinctBy` holds iff the mapped keys form a duplicate-free list. -/
private theorem List.allDistinctBy_eq_true_iff_nodup {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : List α) (key : α → β) :
    xs.allDistinctBy key = true ↔ (xs.map key).Nodup := by
  unfold List.allDistinctBy
  rw [List.allDistinctByGo_eq_true_iff]
  simp [Std.HashSet.mem_iff_contains, Std.HashSet.contains_emptyWithCapacity]

/-- `List.allDistinct` holds iff `xs` has no duplicates. -/
theorem List.allDistinct_eq_true_iff_nodup {α : Type u}
    [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (xs : List α) :
    xs.allDistinct = true ↔ xs.Nodup := by
  simpa [List.allDistinct] using List.allDistinctBy_eq_true_iff_nodup xs id

private theorem mem_distinctByGo {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (xs : Array α) (i : Nat) (seen : Std.HashSet α) (acc : Array α) (y : α) :
    y ∈ Array.distinctByGo xs id i seen acc ↔ y ∈ acc ∨ (y ∈ xs.toList.drop i ∧ y ∉ seen) := by
  fun_induction Array.distinctByGo xs id i seen acc with
  | case1 i seen acc h x k hmem ih =>
    have hdrop : xs.toList.drop i = x :: xs.toList.drop (i + 1) := by
      have h' : i < xs.toList.length := by simpa using h
      simpa [x] using List.drop_eq_getElem_cons h'
    rw [ih, hdrop, List.mem_cons]
    have hkin : x ∈ seen := Std.HashSet.mem_iff_contains.mpr (by simpa [k] using hmem)
    constructor
    · rintro (ha | ⟨hd, hs⟩)
      · exact .inl ha
      · exact .inr ⟨.inr hd, hs⟩
    · rintro (ha | ⟨rfl | hd, hs⟩)
      · exact .inl ha
      · exact False.elim (hs hkin)
      · exact .inr ⟨hd, hs⟩
  | case2 i seen acc h x k hmem ih =>
    have hdrop : xs.toList.drop i = x :: xs.toList.drop (i + 1) := by
      have h' : i < xs.toList.length := by simpa using h
      simpa [x] using List.drop_eq_getElem_cons h'
    rw [ih, hdrop, List.mem_cons, Array.mem_push, Std.HashSet.mem_insert, beq_iff_eq, not_or]
    have hk : x ∉ seen := fun hm => hmem (by simpa [k] using Std.HashSet.mem_iff_contains.mp hm)
    constructor
    · rintro ((ha | rfl) | ⟨hd, hne, hs⟩)
      · exact .inl ha
      · exact .inr ⟨.inl rfl, hk⟩
      · exact .inr ⟨.inr hd, hs⟩
    · rintro (ha | ⟨rfl | hd, hs⟩)
      · exact .inl (.inl ha)
      · exact .inl (.inr rfl)
      · by_cases heq : y = x
        · exact .inl (.inr heq)
        · exact .inr ⟨hd, fun h => heq (by simpa [k] using h.symm), hs⟩
  | case3 i seen acc h =>
    have hlen : xs.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
    simp [List.drop_eq_nil_of_le hlen]

/-- Membership in `xs.distinct` coincides with membership in `xs`. -/
theorem List.mem_distinct {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (xs : List α) (y : α) : y ∈ xs.distinct ↔ y ∈ xs := by
  simp only [List.distinct, Array.distinct, Array.distinctBy, Array.mem_toList_iff, mem_distinctByGo]
  simp [Std.HashSet.mem_iff_contains, Std.HashSet.contains_emptyWithCapacity]
