module

public import Init.Data.List.Sort
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas

/-! Uniqueness, stable first occurrences and checked rosters. Hash bounds are
expected costs, excluding key computation and comparison. JSON-free. -/

@[expose] public section

/-- Lookup recovers the entire subsequence, including duplicates, in source order. -/
theorem List.getElem?_groupByKey {α β : Type} [BEq β] [Hashable β] [LawfulBEq β]
    (xs : List α) (key : α → β) (k : β) :
    (xs.groupByKey key)[k]?.getD [] = xs.filter (key · == k) := by
  unfold List.groupByKey
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases e : key x = k <;> simp [Std.HashMap.getElem?_alter, e, ih]

/-- An array bucket is the full ordered subsequence, including duplicates. -/
theorem Array.getElem?_groupByKey {α Key : Type} [BEq Key] [Hashable Key] [LawfulBEq Key]
    (xs : Array α) (key : α → Key) (k : Key) :
    (xs.groupByKey key)[k]?.getD #[] = xs.filter (key · == k) := by
  simp only [Array.groupByKey, Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [← Array.map_id (xs.filter (key · == k)), Array.map_filter_eq_foldl]
  apply Array.foldl_rel (r := fun m a => m[k]?.getD #[] = a) (by simp)
  intro a _ m _ ih; subst_vars
  by_cases e : key a = k <;> simp [Std.HashMap.getElem?_alter, e]

/-- A universal test on the occupied groups suffices when omitted keys pass. -/
theorem List.all_groupByKey_iff {α β : Type} [BEq β] [Hashable β] [LawfulBEq β]
    {xs : List α} {key : α → β} {check : β → List α → Bool} (empty : ∀ k, check k [] = true) :
    (xs.groupByKey key).all check ↔ ∀ k, check k (xs.filter (key · == k)) := by
  rw [Std.HashMap.all_eq_true_iff_forall_mem_getElem]
  simp only [← getElem?_groupByKey]
  constructor
  · intro h k
    by_cases e : k ∈ xs.groupByKey key
    · rw [Std.HashMap.getElem?_eq_some_getElem e]; exact h k e
    · rw [Std.HashMap.getElem?_eq_none e]; exact empty k
  · intro h k e
    simpa only [Std.HashMap.getElem?_eq_some_getElem e, Option.getD_some] using h k

/-- Index repeated lookups by first occurrence, even if a key appears more than once. -/
@[inline] def Array.firstByKey {α : Type u} {β : Type v} [BEq β] [Hashable β]
    (xs : Array α) (key : α → β) : Std.HashMap β α :=
  xs.foldr (fun x m => m.insert (key x) x) (.emptyWithCapacity xs.size)

theorem Array.getElem?_firstByKey {α : Type u} {β : Type v} [BEq β] [Hashable β]
    [EquivBEq β] [LawfulHashable β] (xs : Array α) (key : α → β) (k : β) :
    (xs.firstByKey key)[k]? = xs.find? (fun x => key x == k) := by
  rw [firstByKey, ← Array.foldr_toList, ← Array.find?_toList]
  induction xs.toList with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons, ih]
    cases key x == k <;> rfl

/-- A prepared first-match lookup. Store the index as data: a function-valued
result can be eta-expanded, rebuilding the table on every query. -/
inductive Array.KeyLookup (β : Type v) (α : Type u) [BEq β] [Hashable β] where
  | scan (find : β → Option α)
  | index (values : Std.HashMap β α)
  | staged (front : Std.HashMap β α) (rest : Thunk (Std.HashMap β α))

variable {α : Type u} {β : Type v} [BEq β] [Hashable β]

/-- For few queries or a tiny input, skip the table. Otherwise pay for one
expected linear pass and retain one entry per distinct key. For sparse probes
index only a prefix until the first miss; a hit there always takes precedence. -/
@[inline] def Array.lookupByKey (xs : Array α) (key : α → β) (queries : Nat) : Array.KeyLookup β α :=
  if queries ≤ 16 || xs.size ≤ 8 then
    .scan (fun k => xs.find? (fun x => key x == k))
  else if 4 * queries < xs.size then
    .staged ((xs.extract 0 queries).firstByKey key)
      (Thunk.mk fun _ => (xs.extract queries xs.size).firstByKey key)
  else .index (xs.firstByKey key)

@[inline] def Array.KeyLookup.get (lookup : Array.KeyLookup β α) (k : β) : Option α :=
  match lookup with
  | .scan find => find k
  | .index values => values[k]?
  | .staged front rest => front[k]? <|> rest.get[k]?

theorem Array.lookupByKey_eq [EquivBEq β] [LawfulHashable β] (xs : Array α) (key : α → β) (queries : Nat) :
    (xs.lookupByKey key queries).get = fun k => xs.find? (fun x => key x == k) := by
  funext k; unfold lookupByKey; split
  · rfl
  split
  · rename_i h
    change (((xs.extract 0 queries).firstByKey key)[k]? <|> ((xs.extract queries xs.size).firstByKey key)[k]?) = _
    rw [getElem?_firstByKey, getElem?_firstByKey]
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or]
    rw [← Array.find?_append, Array.extract_append_extract]
    simp [Nat.max_eq_right (show queries ≤ xs.size by omega)]
  · exact getElem?_firstByKey _ _ _

/-- Cache first positions, with indices bounded by this array's size. -/
@[inline] def Array.positionsBy {α : Type u} (xs : Array α) (key : α → β) (queries : Nat) :
    Array.KeyLookup β (Fin xs.size) :=
  (Array.finRange xs.size).lookupByKey (fun i => key xs[i]) queries

theorem Array.positionsBy_eq [EquivBEq β] [LawfulHashable β] {α : Type u} (xs : Array α) (key : α → β)
    (queries : Nat) (k : β) :
    ((xs.positionsBy key queries).get k).map Fin.val = xs.findIdx? (fun x => key x == k) := by
  have zip : xs.zipIdx = (Array.finRange xs.size).map fun i => (xs[i], i.val) := by
    ext <;> simp
  simp only [positionsBy, lookupByKey_eq, findIdx?_eq_fst_find?_zipIdx,
    zip, find?_map, Option.map_map, Function.comp_def]

/-- Prepare one membership test for a batch. Scan when either dimension
is bounded; otherwise retain one representative per distinct key. -/
@[inline] def Array.withMembership (xs : Array α) [BEq α] [Hashable α] (queries : Nat)
    (use : (α → Bool) → γ) : γ :=
  if queries ≤ 8 || xs.size ≤ 8 then use xs.contains
  else use (Std.HashSet.ofArray xs).contains

theorem Array.withMembership_eq [BEq α] [Hashable α] [LawfulBEq α] (xs : Array α) (queries : Nat)
    (use : (α → Bool) → γ) : xs.withMembership queries use = use xs.contains := by
  have h : (Std.HashSet.ofArray xs).contains = xs.contains := by
    funext x; simp [Std.HashSet.ofArray_eq_ofList, Std.HashSet.contains_ofList]
  simp only [withMembership, h, ite_self]

/-- Keep left occurrences in order, testing membership (or absence) without
repeatedly scanning a large right operand. -/
@[inline] def Array.filterMembership (xs ys : Array α) [BEq α] [Hashable α] (present : Bool) : Array α :=
  ys.withMembership xs.size fun hit => xs.filter (fun x => hit x == present)

theorem Array.filterMembership_eq [BEq α] [Hashable α] [LawfulBEq α] (xs ys : Array α) (present : Bool) :
    xs.filterMembership ys present = xs.filter (fun x => ys.contains x == present) := by
  rw [Array.filterMembership, Array.withMembership_eq]

/-- Abort a uniqueness fold on the first occupied key. -/
@[inline] def Array.insertFresh (key : α → β) (seen : Std.HashSet β) (x : α) : Option (Std.HashSet β) :=
  let (present, next) := seen.containsThenInsert (key x)
  if present then none else some next

/-- Stop on the first duplicate, otherwise use the occupied keys without another scan. -/
@[inline] def Array.checkDistinctBy (xs : Array α) (key : α → β) (check : (β → Bool) → Bool) : Bool :=
  (xs.foldlM (Array.insertFresh key) (.emptyWithCapacity xs.size)).any fun seen => check seen.contains

/-- Test distinct keys, stopping at the first duplicate. -/
def Array.allDistinctBy (xs : Array α) (key : α → β) : Bool :=
  xs.checkDistinctBy key fun _ => true

/-- Test distinct keys, stopping at the first duplicate. -/
def List.allDistinctBy (xs : List α) (key : α → β) : Bool :=
  (xs.foldlM (Array.insertFresh key) (.emptyWithCapacity xs.length)).isSome

/-- Test array uniqueness in encounter order. -/
def Array.allDistinct [BEq α] [Hashable α] (xs : Array α) : Bool := xs.allDistinctBy id

/-- Test list uniqueness in encounter order. -/
def List.allDistinct [BEq α] [Hashable α] (xs : List α) : Bool := xs.allDistinctBy id

/-- Keep the first row of each key. A replay returns the two accumulators
unchanged instead of allocating a new result pair for every duplicate. -/
@[inline] def Array.distinctBy (xs : Array α) (key : α → β) : Array α := (Id.run.{max u v} do
  let mut seen : Std.HashSet β := Std.HashSet.emptyWithCapacity xs.size
  let mut out : Array α := Array.emptyWithCapacity xs.size
  for row in xs do
    let k := key row
    unless seen.contains k do
      seen := seen.insert k
      out := out.push row
  return (seen, out)).2

/-- Deduplicate `xs`, preserving first-occurrence order. -/
def Array.distinct {α : Type u} [BEq α] [Hashable α] (xs : Array α) : Array α :=
  xs.distinctBy id

/-- Deduplicate `xs`, preserving first-occurrence order. -/
def List.distinct {α : Type u} [BEq α] [Hashable α] (xs : List α) : List α :=
  (xs.toArray.distinct).toList

end

public section

private theorem List.fresh_iff {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : List α) (key : α → β) (seen : Std.HashSet β) (check : (β → Bool) → Bool) :
    (xs.foldlM (Array.insertFresh key) seen).any (fun s => check s.contains) ↔
    (xs.map key).Nodup ∧ (∀ x ∈ xs.map key, x ∉ seen) ∧
      check (fun k => seen.contains k || (xs.map key).contains k) := by
  induction xs generalizing seen with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldlM_cons, Array.insertFresh, Std.HashSet.containsThenInsert_fst,
      Std.HashSet.containsThenInsert_snd, Std.HashSet.contains_iff_mem, List.map_cons, List.nodup_cons]
    split
    · simp_all
    · simp only [Option.bind_eq_bind, Option.bind_some, ih, Std.HashSet.mem_insert, beq_iff_eq, not_or,
        List.forall_mem_cons]
      have e : (fun k => (seen.insert (key a)).contains k || (xs.map key).contains k) =
          (fun k => seen.contains k || (key a :: xs.map key).contains k) := by
        funext k; apply Bool.eq_iff_iff.mpr; simp; grind
      rw [e]; grind

/-- `List.allDistinctBy` holds iff the mapped keys form a duplicate-free list. -/
theorem List.allDistinctBy_eq_true_iff_nodup {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : List α) (key : α → β) :
    xs.allDistinctBy key = true ↔ (xs.map key).Nodup := by
  simpa [List.allDistinctBy] using List.fresh_iff xs key (.emptyWithCapacity xs.length) (fun _ => true)

/-- The successful index contains exactly the original keys. -/
theorem Array.checkDistinctBy_iff {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : Array α) (key : α → β) (check : (β → Bool) → Bool) :
    xs.checkDistinctBy key check ↔ (xs.toList.map key).Nodup ∧ check (xs.map key).contains := by
  rw [show (xs.map key).contains = fun k => decide (k ∈ xs.toList.map key) by funext; simp]
  simpa [Array.checkDistinctBy] using List.fresh_iff xs.toList key (.emptyWithCapacity xs.size) check

/-- `Array.allDistinctBy` holds iff the mapped keys form a duplicate-free list. -/
theorem Array.allDistinctBy_eq_true_iff_nodup {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : Array α) (key : α → β) :
    xs.allDistinctBy key = true ↔ (xs.toList.map key).Nodup := by
  simp [Array.allDistinctBy, Array.checkDistinctBy_iff]

/-- Hashing tests exactly injectivity on positions, without requiring an
ordering or discarding repeated rows before checking them. -/
theorem Array.allDistinctBy_iff_injective {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β] (xs : Array α) (key : α → β) :
    xs.allDistinctBy key = true ↔ ∀ i j : Fin xs.size, key xs[i] = key xs[j] → i = j := by
  rw [allDistinctBy_eq_true_iff_nodup, List.nodup_iff_eq_of_getElem_eq]
  simp only [List.length_map, Array.length_toList, List.getElem_map, Array.getElem_toList]
  constructor
  · exact fun h i j e => Fin.ext (h i j i.isLt j.isLt e)
  · exact fun h i j hi hj e => congrArg Fin.val (h ⟨i, hi⟩ ⟨j, hj⟩ e)

/-- `List.allDistinct` holds iff `xs` has no duplicates. -/
theorem List.allDistinct_eq_true_iff_nodup {α : Type u}
    [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (xs : List α) :
    xs.allDistinct = true ↔ xs.Nodup := by
  simpa [List.allDistinct] using List.allDistinctBy_eq_true_iff_nodup xs id

/-- Equal keys can reorder a stable sort. For keys
injective on the input, the output depends only on the permutation class. -/
theorem List.Perm.mergeSort_by {α β : Type u} [LE β] [DecidableLE β] [Std.IsLinearOrder β]
    {xs ys : List α} (perm : xs.Perm ys) (key : α → β)
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, key a = key b → a = b) :
    xs.mergeSort (fun a b => decide (key a ≤ key b)) = ys.mergeSort (fun a b => decide (key a ≤ key b)) := by
  let le (a b : α) := decide (key a ≤ key b)
  have sorted (l : List α) := List.pairwise_mergeSort (le := le)
    (fun _ _ _ a b => decide_eq_true (Std.le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
    (fun a b => by simp [le, Std.le_total]) l
  have left := List.mergeSort_perm xs le
  have right := List.mergeSort_perm ys le
  refine List.Perm.eq_of_pairwise ?_ (sorted _) (sorted _) (left.trans (perm.trans right.symm))
  exact fun a b ha hb ab ba => unique a (left.mem_iff.mp ha) b (perm.mem_iff.mpr (right.mem_iff.mp hb))
    (Std.le_antisymm (of_decide_eq_true ab) (of_decide_eq_true ba))

/-! ## Canonical strictly-sorted arrays -/

/-- Canonical strictly-sorted array of elements ordered by `key`. Strict order
implies key uniqueness (and element uniqueness) for any irreflexive `<`. -/
structure StrictSortedBy {α : Type u} {β : Type v} (key : α → β) [LT β] where
  private mk ::
  /-- Elements in strictly ascending order of `key`. -/
  entries : Array α
  /-- Proof that `key` strictly increases along `entries`. -/
  sorted : entries.toList.Pairwise (fun a b => key a < key b)
  deriving DecidableEq

/-- Compare successive entries without enumerating all pairs. -/
def List.adjacent {α : Type u} (r : α → α → Prop) [DecidableRel r] : List α → Bool
  | a :: b :: rest => decide (r a b) && adjacent r (b :: rest)
  | [] | [_] => true

/-- When this relation is transitive we decide precisely pairwise agreement. -/
theorem List.adjacent_iff {α : Type u} (r : α → α → Prop) [DecidableRel r]
    (trans : ∀ {x y z}, r x y → r y z → r x z) (xs : List α) : xs.adjacent r ↔ xs.Pairwise r := by
  induction xs using List.adjacent.induct with
  | case1 a b rest ih =>
    rw [adjacent, Bool.and_eq_true, decide_eq_true_eq, ih, pairwise_cons (a := a)]
    exact ⟨fun ⟨ab, tail⟩ => ⟨fun c h => (mem_cons.mp h).elim (fun e => e ▸ ab)
      (fun hc => trans ab ((pairwise_cons.mp tail).1 c hc)), tail⟩,
      fun ⟨all, tail⟩ => ⟨all b mem_cons_self, tail⟩⟩
  | case2 | case3 => simp [adjacent]

namespace StrictSortedBy

/-- Check in linear time that `xs` is already in strictly ascending order of `key`,
without re-sorting, returning `errMsg` if out-of-order or duplicate keys appear. -/
def checkArray {α : Type u} {β : Type v} (key : α → β)
    [LT β] [DecidableLT β]
    (lt_trans : ∀ {x y z : β}, x < y → y < z → x < z)
    (_lt_irrefl : ∀ x : β, ¬ (x < x))
    (errMsg : String) (xs : Array α) : Except String (StrictSortedBy key) :=
  if h : xs.toList.adjacent (fun a b => key a < key b) then
    .ok ⟨xs, (List.adjacent_iff (fun a b => key a < key b) (fun x y => lt_trans x y) _).mp h⟩
  else .error errMsg

/-- Sort `xs` by `key` using `mergeSort` and verify strict ascending key order,
returning `errMsg` if duplicate (or incomparable) keys remain. -/
def ofArray {α : Type u} {β : Type v} (key : α → β)
    [LT β] [LE β] [DecidableLT β] [DecidableLE β]
    (lt_trans : ∀ {x y z : β}, x < y → y < z → x < z)
    (_lt_irrefl : ∀ x : β, ¬ (x < x))
    (errMsg : String) (xs : Array α) : Except String (StrictSortedBy key) :=
  checkArray key lt_trans _lt_irrefl errMsg (xs.mergeSort (fun a b => decide (key a ≤ key b)))

/-- An array produced by `ofArray` is a permutation of its input. -/
theorem ofArray_perm {α : Type u} {β : Type v} {key : α → β}
    [LT β] [LE β] [DecidableLT β] [DecidableLE β]
    {lt_trans : ∀ {x y z : β}, x < y → y < z → x < z}
    {lt_irrefl : ∀ x : β, ¬ (x < x)} {errMsg : String}
    {xs : Array α} {r : StrictSortedBy key}
    (h : ofArray key lt_trans lt_irrefl errMsg xs = .ok r) :
    r.entries.toList.Perm xs.toList := by
  unfold ofArray checkArray at h
  split at h
  · cases h
    exact Array.perm_iff_toList_perm.mp Array.mergeSort_perm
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
    match StrictSortedBy.ofArray id UInt64.lt_trans UInt64.lt_irrefl "roster contains duplicate claimants" xs with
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
  r.inner.nodup UInt64.lt_irrefl

/-- Expand an existing roster with a disjoint non-empty roster of additions,
returning the combined canonical strictly-sorted roster. -/
@[expose] def expand (existing additions : CanonicalRoster) : Except String CanonicalRoster :=
  ofArray (existing.claimants ++ additions.claimants)

end CanonicalRoster

end
