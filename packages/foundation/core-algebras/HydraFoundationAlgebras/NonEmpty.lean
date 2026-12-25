module

/-! Reusable zero-dependency non-empty list carrier for ordered selections
and policies that must contain at least one element. -/

public section

namespace Hydra

/-- A non-empty ordered sequence carrying its leading element separately from
the remaining tail. -/
structure NonEmpty (α : Type u) where
  /-- Leading element. -/
  first : α
  /-- Remaining elements in order. -/
  remaining : List α
  deriving BEq, DecidableEq, Repr

namespace NonEmpty

/-- Convert to a standard `List`, guaranteed non-empty. -/
@[expose] def toList {α : Type u} (xs : NonEmpty α) : List α :=
  xs.first :: xs.remaining

/-- Convert to an `Array`, guaranteed non-empty. -/
@[expose] def toArray {α : Type u} (xs : NonEmpty α) : Array α :=
  xs.toList.toArray

/-- Transform every element while preserving non-emptiness and order. -/
@[expose] def map {α : Type u} {β : Type v} (f : α → β) (xs : NonEmpty α) : NonEmpty β :=
  ⟨f xs.first, xs.remaining.map f⟩

/-- Effectfully transform every element in order while preserving non-emptiness. -/
@[expose] def mapM {m : Type v → Type w} [Monad m] {α : Type u} {β : Type v}
    (f : α → m β) (xs : NonEmpty α) : m (NonEmpty β) := do
  let first ← f xs.first
  let remaining ← xs.remaining.mapM f
  return ⟨first, remaining⟩

/-- True iff every element satisfies `p`. -/
@[expose] def all {α : Type u} (p : α → Bool) (xs : NonEmpty α) : Bool :=
  p xs.first && xs.remaining.all p

/-- True iff some element satisfies `p`. -/
@[expose] def any {α : Type u} (p : α → Bool) (xs : NonEmpty α) : Bool :=
  p xs.first || xs.remaining.any p

/-- Total number of elements (always `≥ 1`). -/
@[expose] def length {α : Type u} (xs : NonEmpty α) : Nat :=
  1 + xs.remaining.length

theorem toList_ne_nil {α : Type u} (xs : NonEmpty α) : xs.toList ≠ [] :=
  List.cons_ne_nil xs.first xs.remaining

end NonEmpty

end Hydra
