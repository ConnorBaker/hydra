module

public import HydraFoundation.Distinct
public import Std.Data.HashSet
import Std.Data.HashSet.Lemmas

/-! Equivalence between linear-time `HashSet`-backed uniqueness checks
(`allDistinct`, `allDistinctBy`) and `List.Nodup`. -/

public section

/-- `Array.allDistinctBy` holds iff the mapped keys form a duplicate-free list. -/
theorem Array.allDistinctBy_eq_true_iff_nodup {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : Array α) (key : α → β) :
    xs.allDistinctBy key = true ↔ (xs.toList.map key).Nodup := by
  simpa [Array.allDistinctBy, List.allDistinctBy] using List.allDistinctBy_eq_true_iff_nodup xs.toList key

/-- `Array.allDistinct` holds iff `xs.toList` has no duplicates. -/
theorem Array.allDistinct_eq_true_iff_nodup {α : Type u}
    [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (xs : Array α) :
    xs.allDistinct = true ↔ xs.toList.Nodup := by
  simpa [Array.allDistinct] using Array.allDistinctBy_eq_true_iff_nodup xs id

private theorem mem_fresh {β : Type} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : List β) (st : Std.HashSet β × Array β) (y : β) :
    y ∈ (forIn (m := Id) xs st (fun row z => if row ∈ z.1 then pure (ForInStep.yield (z.1, z.2))
        else pure (ForInStep.yield (z.1.insert row, z.2.push row)))).run.snd ↔
    y ∈ st.2 ∨ (y ∈ xs ∧ y ∉ st.1) := by
  induction xs generalizing st with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forIn_cons, List.mem_cons]
    split <;> simp only [pure_bind, ih, Array.mem_push, Std.HashSet.mem_insert, beq_iff_eq] <;> grind

/-- Membership in `xs.distinct` coincides with membership in `xs`. -/
theorem List.mem_distinct {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (xs : List α) (y : α) : y ∈ xs.distinct ↔ y ∈ xs := by
  simp [List.distinct, Array.distinct, Array.distinctBy, mem_fresh]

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
