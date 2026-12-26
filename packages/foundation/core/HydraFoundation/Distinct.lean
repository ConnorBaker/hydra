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

/-! ## Canonical strictly-sorted arrays -/

public section

/-- Canonical strictly-sorted array of elements ordered by `key`. Strict order
implies key uniqueness (and element uniqueness) for any irreflexive `<`. -/
structure StrictSortedBy {α : Type u} {β : Type v} (key : α → β) [LT β] where
  private mk ::
  /-- Elements in strictly ascending order of `key`. -/
  entries : Array α
  /-- Proof that `key` strictly increases along `entries`. -/
  sorted : entries.toList.Pairwise (fun a b => key a < key b)
  deriving DecidableEq

/-- Validate in linear time that `key` strictly increases along `xs`, given a
transitive strict order `<`. -/
def checkStrictPairwise {α : Type u} {β : Type v} (key : α → β) [LT β] [DecidableLT β]
    (lt_trans : ∀ {x y z : β}, x < y → y < z → x < z) :
    (xs : List α) → Option (PLift (xs.Pairwise (fun a b => key a < key b)))
  | [] => some ⟨.nil⟩
  | [_] => some ⟨.cons (by simp) .nil⟩
  | a :: b :: rest =>
    if hab : key a < key b then
      match checkStrictPairwise key lt_trans (b :: rest) with
      | some ⟨hrest⟩ =>
        some ⟨.cons (by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hcre
          · exact hab
          · exact lt_trans hab ((List.pairwise_cons.mp hrest).1 c hcre)) hrest⟩
      | none => none
    else none

namespace StrictSortedBy

/-- Check in linear time that `xs` is already in strictly ascending order of `key`,
without re-sorting, returning `errMsg` if out-of-order or duplicate keys appear. -/
def checkArray {α : Type u} {β : Type v} (key : α → β)
    [LT β] [DecidableLT β]
    (lt_trans : ∀ {x y z : β}, x < y → y < z → x < z)
    (_lt_irrefl : ∀ x : β, ¬ (x < x))
    (errMsg : String) (xs : Array α) : Except String (StrictSortedBy key) :=
  match checkStrictPairwise key lt_trans xs.toList with
  | some ⟨hsorted⟩ => .ok ⟨xs, hsorted⟩
  | none => .error errMsg

/-- Sort `xs` by `key` using `mergeSort` and verify strict ascending key order,
returning `errMsg` if duplicate (or incomparable) keys remain. -/
def ofArray {α : Type u} {β : Type v} (key : α → β)
    [LT β] [LE β] [DecidableLT β] [DecidableLE β]
    (lt_trans : ∀ {x y z : β}, x < y → y < z → x < z)
    (_lt_irrefl : ∀ x : β, ¬ (x < x))
    (errMsg : String) (xs : Array α) : Except String (StrictSortedBy key) :=
  let sortedList := xs.toList.mergeSort (fun a b => decide (key a ≤ key b))
  let entries := sortedList.toArray
  match checkStrictPairwise key lt_trans entries.toList with
  | some ⟨hsorted⟩ => .ok ⟨entries, hsorted⟩
  | none => .error errMsg

/-- An array produced by `ofArray` is a permutation of its input. -/
theorem ofArray_perm {α : Type u} {β : Type v} {key : α → β}
    [LT β] [LE β] [DecidableLT β] [DecidableLE β]
    {lt_trans : ∀ {x y z : β}, x < y → y < z → x < z}
    {lt_irrefl : ∀ x : β, ¬ (x < x)} {errMsg : String}
    {xs : Array α} {r : StrictSortedBy key}
    (h : ofArray key lt_trans lt_irrefl errMsg xs = .ok r) :
    r.entries.toList.Perm xs.toList := by
  unfold ofArray at h
  dsimp only at h
  split at h
  · cases h
    simpa using List.mergeSort_perm xs.toList (fun a b => decide (key a ≤ key b))
  · cases h

/-- Number of entries in a `StrictSortedBy` array. -/
@[expose] def size {α : Type u} {β : Type v} {key : α → β} [LT β]
    (r : StrictSortedBy key) : Nat := r.entries.size

/-- Strict ascending order implies all keys are distinct. -/
theorem keys_nodup {α : Type u} {β : Type v} {key : α → β} [LT β]
    (lt_irrefl : ∀ x : β, ¬ (x < x)) (r : StrictSortedBy key) :
    (r.entries.toList.map key).Nodup :=
  List.pairwise_map.mpr (r.sorted.imp fun {a b} h heq => by
    change key a = key b at heq
    rw [heq] at h
    exact lt_irrefl _ h)

/-- Strict ascending order implies all entries are distinct. -/
theorem nodup {α : Type u} {β : Type v} {key : α → β} [LT β]
    (lt_irrefl : ∀ x : β, ¬ (x < x)) (r : StrictSortedBy key) :
    r.entries.toList.Nodup :=
  r.sorted.imp fun {a b} h heq => by
    have hk : key a = key b := congrArg key heq
    rw [hk] at h
    exact lt_irrefl _ h

end StrictSortedBy

/-! ## Canonical strictly-sorted claimant roster -/

private theorem uint64_lt_trans {a b c : UInt64} (hab : a < b) (hbc : b < c) : a < c := by
  rw [UInt64.lt_iff_toNat_lt] at hab hbc ⊢
  exact Nat.lt_trans hab hbc

private theorem uint64_lt_irrefl (a : UInt64) : ¬ (a < a) :=
  fun h => Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp h)

/-- Non-empty canonical strictly-sorted array of unique `UInt64` claimant IDs. -/
structure CanonicalRoster where
  private mk ::
  /-- Underlying strictly-sorted array of claimant IDs. -/
  inner : StrictSortedBy (id : UInt64 → UInt64)
  /-- Proof that the roster contains at least one claimant. -/
  nonempty : 0 < inner.entries.size
  deriving DecidableEq

namespace CanonicalRoster

/-- Claimant IDs in strictly ascending order. -/
@[expose] def claimants (r : CanonicalRoster) : Array UInt64 := r.inner.entries

/-- Strict ascending order of claimant IDs. -/
theorem sorted (r : CanonicalRoster) : r.claimants.toList.Pairwise (· < ·) := r.inner.sorted

instance : Repr CanonicalRoster where
  reprPrec r p := reprPrec r.claimants p

/-- Validate and sort `xs` into a non-empty strictly-sorted `CanonicalRoster`,
rejecting empty arrays and duplicate claimant IDs. -/
def ofArray (xs : Array UInt64) : Except String CanonicalRoster :=
  if _hne : 0 < xs.size then
    match StrictSortedBy.ofArray id uint64_lt_trans uint64_lt_irrefl "roster contains duplicate claimants" xs with
    | .error msg => .error msg
    | .ok inner =>
      if hne' : 0 < inner.entries.size then
        .ok ⟨inner, hne'⟩
      else
        .error "roster must not be empty"
  else
    .error "roster must not be empty"

/-- A roster produced by `ofArray xs` is a permutation of `xs`. -/
theorem ofArray_perm {xs : Array UInt64} {r : CanonicalRoster}
    (h : ofArray xs = .ok r) :
    r.claimants.toList.Perm xs.toList := by
  unfold ofArray at h
  split at h
  · split at h
    · cases h
    · rename_i inner hok
      split at h
      · cases h
        exact StrictSortedBy.ofArray_perm hok
      · cases h
  · cases h

/-- Number of claimants in the roster. -/
@[expose] def size (r : CanonicalRoster) : Nat := r.inner.size

/-- Whether `id` appears in the roster. -/
@[expose] def contains (r : CanonicalRoster) (id : UInt64) : Bool :=
  r.claimants.contains id

/-- Every claimant in a `CanonicalRoster` is unique. -/
theorem nodup (r : CanonicalRoster) : r.claimants.toList.Nodup :=
  r.inner.nodup uint64_lt_irrefl

/-- Expand an existing roster with a disjoint non-empty roster of additions,
returning the combined canonical strictly-sorted roster. -/
@[expose] def expand (existing additions : CanonicalRoster) : Except String CanonicalRoster :=
  ofArray (existing.claimants ++ additions.claimants)

end CanonicalRoster

end
