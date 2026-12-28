module

public import Init.System.IO

namespace Hydra.Semantics.KeysetScan

section Ordered
universe u v
variable {Row : Type u} {Key : Type v} [LT Key] [DecidableLT Key]

/-- The retained rows strictly after a cursor. -/
@[expose] public def pending (key : Row → Key) (after : Key) (history : List Row) : List Row :=
  history.filter fun row => decide (after < key row)

/-- An exact keyset page from a single ordered snapshot. -/
@[expose] public def page (key : Row → Key) (after : Key) (limit : Nat) (visible : List Row) : List Row :=
  (pending key after visible).take limit

/-- Advance to the last confirmed key, or keep the cursor if no row was confirmed. -/
@[expose] public def advance (key : Row → Key) (after : Key) (confirmed : List Row) : Key :=
  (confirmed.getLast?.map key).getD after

end Ordered

/-- The last displayed row supplies the exclusive anchor. A provider can
suppress a continuation when it knows this page is final. An empty page
never produces an anchor, even if the provider has not established finality. -/
@[inline, expose, reducible] public def continuation {Row Token : Type} (rows : Array Row)
    (encode : Row → Token) (more := true) : Option Token :=
  if more then rows.back?.map encode else none

/-- Visit a page of a changing inventory. A saved position pairs an exclusive
anchor with the inclusive cut for its round. Only an empty *successful* suffix
permits observing a fresh cut. There is at most one such restart per visit;
a marker always names its last row and cut, never an empty page. The observer is
responsible for fencing each read, and the caller for committing the marker. -/
@[expose] public def readRound {m : Type → Type} [Monad m] {Anchor Row Token : Type}
    (after : Option Token) (decode : Token → m (UInt64 × Anchor))
    (latest : m (Option UInt64))
    (page : UInt64 → Option Anchor → m (Array Row)) (encode : UInt64 → Row → Token)
    (minimum : UInt64) : m (Array Row × Option Token) := do
  let read := fun cut anchor => do
    let rows ← page cut anchor
    return (rows, continuation rows (encode cut))
  if let some saved := after then
    let (cut, anchor) ← decode saved
    let suffix ← read cut (some anchor)
    unless suffix.1.isEmpty do return suffix
  let some cut ← latest | return (#[], none)
  if cut < minimum then return (#[], none)
  read cut none

end Hydra.Semantics.KeysetScan
