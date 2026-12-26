module

public import Std.Data.HashSet
public import Init.Data.List.Sort

/-! Linear-time uniqueness checks, order-preserving deduplication backed by
`Std.HashSet`, and canonical strictly-sorted claimant rosters. JSON-free. -/

@[expose] public section

def Array.allDistinctByGo {α : Type u} {β : Type v} [BEq β] [Hashable β]
    (xs : Array α) (key : α → β) (i : Nat) (seen : Std.HashSet β) : Bool :=
  if h : i < xs.size then
    let k := key xs[i]
    if seen.contains k then false
    else Array.allDistinctByGo xs key (i + 1) (seen.insert k)
  else true
termination_by xs.size - i

/-- Check in linear time whether `key` maps every element of `xs` to a distinct
value, stopping at the first duplicate. -/
def Array.allDistinctBy {α : Type u} {β : Type v} [BEq β] [Hashable β]
    (xs : Array α) (key : α → β) : Bool :=
  Array.allDistinctByGo xs key 0 (Std.HashSet.emptyWithCapacity xs.size)

/-- Check in linear time whether all elements of `xs` are distinct. -/
def Array.allDistinct {α : Type u} [BEq α] [Hashable α] (xs : Array α) : Bool :=
  xs.allDistinctBy id

def List.allDistinctByGo {α : Type u} {β : Type v} [BEq β] [Hashable β]
    (key : α → β) : List α → Std.HashSet β → Bool
  | [], _ => true
  | x :: rest, seen =>
    let k := key x
    if seen.contains k then false
    else List.allDistinctByGo key rest (seen.insert k)

/-- Check in linear time whether `key` maps every element of `xs` to a distinct
value, stopping at the first duplicate. -/
def List.allDistinctBy {α : Type u} {β : Type v} [BEq β] [Hashable β]
    (xs : List α) (key : α → β) : Bool :=
  List.allDistinctByGo key xs (Std.HashSet.emptyWithCapacity xs.length)

/-- Check in linear time whether all elements of `xs` are distinct. -/
def List.allDistinct {α : Type u} [BEq α] [Hashable α] (xs : List α) : Bool :=
  xs.allDistinctBy id

def Array.distinctByGo {α : Type u} {β : Type v} [BEq β] [Hashable β]
    (xs : Array α) (key : α → β) (i : Nat) (seen : Std.HashSet β) (acc : Array α) : Array α :=
  if h : i < xs.size then
    let x := xs[i]
    let k := key x
    if seen.contains k then Array.distinctByGo xs key (i + 1) seen acc
    else Array.distinctByGo xs key (i + 1) (seen.insert k) (acc.push x)
  else acc
termination_by xs.size - i

/-- Deduplicate `xs` in linear time by `key`, preserving first-occurrence order. -/
def Array.distinctBy {α : Type u} {β : Type v} [BEq β] [Hashable β]
    (xs : Array α) (key : α → β) : Array α :=
  Array.distinctByGo xs key 0 (Std.HashSet.emptyWithCapacity xs.size) (Array.emptyWithCapacity xs.size)

/-- Deduplicate `xs` in linear time, preserving first-occurrence order. -/
def Array.distinct {α : Type u} [BEq α] [Hashable α] (xs : Array α) : Array α :=
  xs.distinctBy id

/-- Deduplicate `xs` in linear time, preserving first-occurrence order. -/
def List.distinct {α : Type u} [BEq α] [Hashable α] (xs : List α) : List α :=
  (xs.toArray.distinct).toList

end

/-! ## Canonical strictly-sorted claimant roster -/

private def isStrictlySortedUInt64 : List UInt64 → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && isStrictlySortedUInt64 (b :: rest)

private theorem pairwise_lt_of_isStrictlySortedUInt64 :
    ∀ {l : List UInt64}, isStrictlySortedUInt64 l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlySortedUInt64, Bool.and_eq_true, decide_eq_true_eq] at h
    have hab : a < b := h.1
    have htail := pairwise_lt_of_isStrictlySortedUInt64 h.2
    refine List.Pairwise.cons ?_ htail
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hab
    · have hbc : b < c := List.rel_of_pairwise_cons htail hc'
      rw [UInt64.lt_iff_toNat_lt] at hab hbc ⊢
      exact Nat.lt_trans hab hbc

public section

/-- Non-empty canonical strictly-sorted array of unique `UInt64` claimant IDs. -/
structure CanonicalRoster where
  private mk ::
  claimants : Array UInt64
  nonempty : 0 < claimants.size
  sorted : claimants.toList.Pairwise (· < ·)
  deriving DecidableEq, Repr

namespace CanonicalRoster

/-- Validate and sort `xs` into a non-empty strictly-sorted `CanonicalRoster`,
rejecting empty arrays and duplicate claimant IDs. -/
def ofArray (xs : Array UInt64) : Except String CanonicalRoster :=
  let sortedList := xs.toList.mergeSort (· ≤ ·)
  let sortedArr := sortedList.toArray
  if hne : 0 < sortedArr.size then
    if hsort : isStrictlySortedUInt64 sortedList = true then
      .ok ⟨sortedArr, hne, pairwise_lt_of_isStrictlySortedUInt64 (by simpa [sortedArr] using hsort)⟩
    else
      .error "roster contains duplicate claimants"
  else
    .error "roster must not be empty"

/-- A roster produced by `ofArray xs` is a permutation of `xs`. -/
theorem ofArray_perm {xs : Array UInt64} {r : CanonicalRoster}
    (h : ofArray xs = .ok r) :
    r.claimants.toList.Perm xs.toList := by
  unfold ofArray at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      simpa using List.mergeSort_perm xs.toList (· ≤ ·)
    · cases h
  · cases h

/-- Number of claimants in the roster. -/
@[expose] def size (r : CanonicalRoster) : Nat := r.claimants.size

/-- Whether `id` appears in the roster. -/
@[expose] def contains (r : CanonicalRoster) (id : UInt64) : Bool :=
  r.claimants.contains id

/-- Every claimant in a `CanonicalRoster` is unique. -/
theorem nodup (r : CanonicalRoster) : r.claimants.toList.Nodup :=
  r.sorted.imp fun h => by
    intro heq
    subst heq
    exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp h)

/-- Expand an existing roster with a disjoint non-empty roster of additions,
returning the combined canonical strictly-sorted roster. -/
@[expose] def expand (existing additions : CanonicalRoster) : Except String CanonicalRoster :=
  ofArray (existing.claimants ++ additions.claimants)

end CanonicalRoster

end
