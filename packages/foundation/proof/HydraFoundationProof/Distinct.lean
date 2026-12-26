module

public import HydraFoundation.Distinct
public import Std.Data.HashSet
import Std.Data.HashSet.Lemmas

/-! Equivalence between linear-time `HashSet`-backed uniqueness checks
(`allDistinct`, `allDistinctBy`) and `List.Nodup`. -/

public section

private theorem Array.allDistinctByGo_eq_list {α : Type u} {β : Type v}
    [BEq β] [Hashable β]
    (xs : Array α) (key : α → β) (i : Nat) (seen : Std.HashSet β) :
    Array.allDistinctByGo xs key i seen =
      List.allDistinctByGo key (xs.toList.drop i) seen := by
  fun_induction Array.allDistinctByGo xs key i seen with
  | case1 i seen h k hmem =>
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      have h' : i < xs.toList.length := by simpa using h
      simpa using List.drop_eq_getElem_cons h'
    simp [hdrop, List.allDistinctByGo, k, hmem]
  | case2 i seen h k hmem ih =>
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      have h' : i < xs.toList.length := by simpa using h
      simpa using List.drop_eq_getElem_cons h'
    simp [hdrop, List.allDistinctByGo, k, hmem, ih]
  | case3 i seen h =>
    have hlen : xs.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
    simp [List.drop_eq_nil_of_le hlen, List.allDistinctByGo]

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
theorem List.allDistinctBy_eq_true_iff_nodup {α : Type u} {β : Type v}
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

/-- `Array.allDistinctBy` holds iff the mapped keys form a duplicate-free list. -/
theorem Array.allDistinctBy_eq_true_iff_nodup {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : Array α) (key : α → β) :
    xs.allDistinctBy key = true ↔ (xs.toList.map key).Nodup := by
  have heq : xs.allDistinctBy key = xs.toList.allDistinctBy key := by
    unfold Array.allDistinctBy List.allDistinctBy
    simpa [Array.length_toList] using
      Array.allDistinctByGo_eq_list xs key 0 (Std.HashSet.emptyWithCapacity xs.size)
  rw [heq]
  exact List.allDistinctBy_eq_true_iff_nodup xs.toList key

/-- `Array.allDistinct` holds iff `xs.toList` has no duplicates. -/
theorem Array.allDistinct_eq_true_iff_nodup {α : Type u}
    [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (xs : Array α) :
    xs.allDistinct = true ↔ xs.toList.Nodup := by
  simpa [Array.allDistinct] using Array.allDistinctBy_eq_true_iff_nodup xs id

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

/-! ## `StrictSortedBy` laws -/

namespace StrictSortedBy

/-- Membership in a `StrictSortedBy` produced by `ofArray` coincides with membership in `xs`. -/
theorem ofArray_mem_iff {α : Type u} {β : Type v} {key : α → β}
    [LT β] [LE β] [DecidableLT β] [DecidableLE β]
    {lt_trans : ∀ {x y z : β}, x < y → y < z → x < z}
    {lt_irrefl : ∀ x : β, ¬ (x < x)} {errMsg : String}
    {xs : Array α} {r : StrictSortedBy key}
    (h : StrictSortedBy.ofArray key lt_trans lt_irrefl errMsg xs = .ok r) (x : α) :
    x ∈ r.entries ↔ x ∈ xs := by
  simpa only [Array.mem_toList_iff] using (StrictSortedBy.ofArray_perm h).mem_iff

/-- A `StrictSortedBy` produced by `ofArray` preserves element count. -/
theorem ofArray_size_eq {α : Type u} {β : Type v} {key : α → β}
    [LT β] [LE β] [DecidableLT β] [DecidableLE β]
    {lt_trans : ∀ {x y z : β}, x < y → y < z → x < z}
    {lt_irrefl : ∀ x : β, ¬ (x < x)} {errMsg : String}
    {xs : Array α} {r : StrictSortedBy key}
    (h : StrictSortedBy.ofArray key lt_trans lt_irrefl errMsg xs = .ok r) :
    r.size = xs.size := by
  have hp := (StrictSortedBy.ofArray_perm h).length_eq
  simpa [StrictSortedBy.size] using hp

/-- `r.size` equals `r.entries.size`. -/
theorem size_eq {α : Type u} {β : Type v} {key : α → β} [LT β]
    (r : StrictSortedBy key) : r.size = r.entries.size := rfl

end StrictSortedBy

/-! ## `CanonicalRoster` laws -/

namespace CanonicalRoster

/-- `r.contains x = true` iff `x ∈ r.claimants`. -/
theorem mem_iff (r : CanonicalRoster) (x : UInt64) :
    r.contains x = true ↔ x ∈ r.claimants := by
  simp [CanonicalRoster.contains]

/-- `r.size` equals the length of `r.claimants`. -/
theorem size_eq (r : CanonicalRoster) : r.size = r.claimants.size := rfl

/-- Membership in a roster produced by `ofArray xs` coincides with membership in `xs`. -/
theorem ofArray_mem_iff {xs : Array UInt64} {r : CanonicalRoster}
    (h : CanonicalRoster.ofArray xs = .ok r) (x : UInt64) :
    x ∈ r.claimants ↔ x ∈ xs := by
  simpa only [Array.mem_toList_iff] using (ofArray_perm h).mem_iff

/-- A roster produced by `ofArray xs` has the same size as `xs`. -/
theorem ofArray_size_eq {xs : Array UInt64} {r : CanonicalRoster}
    (h : CanonicalRoster.ofArray xs = .ok r) :
    r.size = xs.size := by
  have hp := (ofArray_perm h).length_eq
  simpa [CanonicalRoster.size, StrictSortedBy.size, CanonicalRoster.claimants] using hp

/-- Membership in `expand existing additions` is the union of both rosters. -/
theorem expand_mem_iff {existing additions r : CanonicalRoster}
    (h : CanonicalRoster.expand existing additions = .ok r) (x : UInt64) :
    x ∈ r.claimants ↔ x ∈ existing.claimants ∨ x ∈ additions.claimants := by
  simpa [Array.mem_append] using ofArray_mem_iff h x

/-- Successful `expand` adds sizes without losing or duplicating elements. -/
theorem expand_size_eq {existing additions r : CanonicalRoster}
    (h : CanonicalRoster.expand existing additions = .ok r) :
    r.size = existing.size + additions.size := by
  simpa [CanonicalRoster.size, StrictSortedBy.size, CanonicalRoster.claimants, Array.size_append]
    using ofArray_size_eq h

/-- A roster produced by `expand` has no duplicate claimants. -/
theorem expand_nodup {existing additions r : CanonicalRoster}
    (_h : CanonicalRoster.expand existing additions = .ok r) :
    r.claimants.toList.Nodup :=
  r.nodup

end CanonicalRoster
