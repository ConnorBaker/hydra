module

public import Init.System.IO

namespace Hydra.Controller.DurableQueue

/-- One consideration cursor observation. Advancing compares with the exact
observed revision, even when an intervening scan has returned to this anchor. -/
public structure WindowCursor where
  /-- Start the next scan strictly after this generation identifier. -/
  after : Option String
  /-- Advance from this observation. A newer revision leaves the cursor unchanged. -/
  advance : String → IO Bool
  /-- Visit requests in their supplied order when the source is an indexed page. -/
  orderedPage : Bool := false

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
