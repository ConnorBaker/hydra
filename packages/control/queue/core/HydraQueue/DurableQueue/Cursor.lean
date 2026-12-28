module

public import Init.System.IO

namespace Hydra.Controller.DurableQueue

/-- One consideration cursor observation in an arbitrary effect monad. Advancing
compares with the exact observed revision, even when an intervening scan has
returned to this anchor. -/
public structure WindowCursor (m : Type → Type := IO) where
  /-- Start the next scan strictly after this generation identifier. -/
  after : Option String
  /-- Advance from this observation. A newer revision leaves the cursor unchanged. -/
  advance : String → m Bool
  /-- Visit requests in their supplied order when the source is an indexed page. -/
  orderedPage : Bool := false

/-- Translate the advance callback of a `WindowCursor` along a monad map. -/
@[expose] public def WindowCursor.map {m n : Type → Type} (f : ∀ {α}, m α → n α)
    (c : WindowCursor m) : WindowCursor n where
  after := c.after
  advance := fun token => f (c.advance token)
  orderedPage := c.orderedPage

/-- Read one bounded page at the observed anchor. The caller decides when
consideration has finished, including any required verification. The supplied
continuation attempts the revision check before running the final action.
No marker means no write. A lost comparison needs no retry on this page,
since a newer cursor has already won. Transport failures still propagate. -/
@[expose] public def WindowCursor.withPage {m : Type → Type} [Monad m] {α β : Type}
    (observe : m (WindowCursor m))
    (read : Option String → m (Array α × Option String))
    (visit : Array α → (m β → m β) → m β) : m β := do
  let cursor ← observe
  let (rows, marker) ← read cursor.after
  visit rows fun next => do
    if let some token := marker then discard <| cursor.advance token
    next

end Hydra.Controller.DurableQueue
