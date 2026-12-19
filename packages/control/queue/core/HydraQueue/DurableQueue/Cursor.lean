module

public import Init.System.IO

namespace Hydra.Controller.DurableQueue

/-- One consideration cursor observation in an arbitrary effect monad. Advancing
compares with the exact observed revision, even when an intervening scan has
returned to this anchor. -/
public structure WindowCursorM (m : Type → Type) where
  /-- Start the next scan strictly after this generation identifier. -/
  after : Option String
  /-- Advance from this observation. A newer revision leaves the cursor unchanged. -/
  advance : String → m Bool
  /-- Visit requests in their supplied order when the source is an indexed page. -/
  orderedPage : Bool := false

/-- Translate the advance callback of a `WindowCursorM` along a monad map. -/
@[expose] public def WindowCursorM.map {m n : Type → Type} (f : ∀ {α}, m α → n α)
    (c : WindowCursorM m) : WindowCursorM n where
  after := c.after
  advance := fun token => f (c.advance token)
  orderedPage := c.orderedPage

/-- One consideration cursor observation. Advancing compares with the exact
observed revision, even when an intervening scan has returned to this anchor. -/
public structure WindowCursor where
  /-- Start the next scan strictly after this generation identifier. -/
  after : Option String
  /-- Advance from this observation. A newer revision leaves the cursor unchanged. -/
  advance : String → IO Bool
  /-- Visit requests in their supplied order when the source is an indexed page. -/
  orderedPage : Bool := false

/-- Embed an `IO` `WindowCursor` into `WindowCursorM IO`. -/
@[expose] public def WindowCursor.toM (c : WindowCursor) : WindowCursorM IO where
  after := c.after
  advance := c.advance
  orderedPage := c.orderedPage

/-- Read one bounded page at the observed anchor in an arbitrary monad `m`. -/
@[expose] public def WindowCursorM.withPageM {m : Type → Type} [Monad m] {α β : Type}
    (observe : m (WindowCursorM m))
    (read : Option String → m (Array α × Option String))
    (visit : Array α → (m β → m β) → m β) : m β := do
  let cursor ← observe
  let (rows, marker) ← read cursor.after
  visit rows fun next => do
    if let some token := marker then discard <| cursor.advance token
    next

/-- Read one bounded page at the observed anchor. The caller decides when
consideration has finished, including any required verification. The supplied
continuation attempts the revision check before running the final action.
No marker means no write. A lost comparison needs no retry on this page,
since a newer cursor has already won. Transport failures still propagate. -/
@[expose] public def WindowCursor.withPage {α β : Type} (observe : IO WindowCursor)
    (read : Option String → IO (Array α × Option String))
    (visit : Array α → (IO β → IO β) → IO β) : IO β := do
  let cursor ← observe
  let (rows, marker) ← read cursor.after
  visit rows fun next => do
    if let some token := marker then discard <| cursor.advance token
    next

end Hydra.Controller.DurableQueue
