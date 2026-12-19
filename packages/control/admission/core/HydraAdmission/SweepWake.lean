module

import Init.System.ST

/-! Optional coalesced hints between serial polling passes. A hint can only
remove a delay. No requests, cursors or decisions travel through this interface. -/

public section

namespace Hydra.Controller.SweepWake

variable {α : Type} [BEq α]

/-- Only samples the comparator distinguishes can skip a delay, and
the pass immediately following any shortcut must keep its delay. -/
@[expose] def skip (previous : Bool) (before after : Option α) : Bool :=
  match previous, before, after with
  | false, some a, some b => a != b
  | _, _, _ => false

/-- Return the next cooldown flag after applying a delay to this pass.
The result only affects the wait, never the contents of the next pass. -/
@[expose] def pause (delay : BaseIO Unit) (previous : Bool)
    (before after : Option α) : BaseIO Bool := do
  let bypass := skip previous before after
  unless bypass do delay
  return bypass

/-- Count omitted delays over the observed pass boundaries. -/
@[expose] def skipped (previous : Bool) : List (Option α × Option α) → Nat
  | [] => 0
  | (before, after) :: rest =>
    let bypass := skip previous before after
    bypass.toNat + skipped bypass rest

/-- Use one instance per serial driver. Arm before observing the inventory.
At the normal wait boundary call wait once, including after a failed pass. -/
structure Gate where
  /-- Remember the pass's first observation. -/
  arm : BaseIO Unit
  /-- Apply the supplied delay unless this pass consumed a hint. -/
  wait : BaseIO Unit → BaseIO Unit

/-- Ordinary polling, with no additional observations. -/
def disabled : Gate := ⟨pure (), id⟩

/-- A bounded, observational callback is required. Failure means no hint.
A change after the last sample cannot interrupt an already started sleep.
An immediate repeat neither samples the source nor omits another delay. -/
def watch (sample : IO α) : BaseIO Gate := do
  let read : BaseIO (Option α) := do return (← sample.toBaseIO).toOption
  let previous ← IO.mkRef false
  let baseline ← IO.mkRef (none : Option (Option α))
  let arm := do
    unless (← previous.get) || (← baseline.get).isSome do
      baseline.set (some (← read))
  let wait := fun (delay : BaseIO Unit) => do
    let before := (← baseline.swap none).join
    let after ← if before.isSome then read else pure none
    previous.set (← pause delay (← previous.get) before after)
  return ⟨arm, wait⟩

/-- Observe the modification stamp of a local registration file. A
coarse timestamp, unrelated writer or replacement can hide or invent hints.
Durable reads, validation and the ordinary polling cycle remain necessary. -/
def file (path : System.FilePath) : BaseIO Gate :=
  watch (do return (← path.metadata).modified)

end Hydra.Controller.SweepWake
