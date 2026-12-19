module

public import Std.Data.HashSet

/-! Linear-time uniqueness checks and order-preserving deduplication backed by
`Std.HashSet`, replacing quadratic `List.eraseDups` checks in runtime validation
and deduplication paths. -/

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
