module

public import Std.Sync.Mutex

/-! Idle-first bounded slot scheduler shared by persistent SQL connection pools.
Prefers slots with zero active callers (keeping per-connection caches warm and
open connection counts minimal when uncontended) and overflows round-robin under
contention. -/

namespace Hydra.Sql

/-- Active-caller counts and round-robin overflow cursor for a fixed slot array. -/
public structure SlotTracker where
  active : Array Nat
  nextOverflow : Nat := 0

/-- Create a new idle-first slot tracker for `count` slots. -/
public def SlotTracker.new (count : Nat) : IO (Std.Mutex SlotTracker) :=
  Std.Mutex.new { active := Array.replicate count 0 }

/-- Acquire a slot preferring idle slots, run `k`, and release the slot on exit. -/
public def SlotTracker.withSlot {α β : Type} (slots : Array α)
    (tracker : Std.Mutex SlotTracker) (label : String)
    (k : α → IO β) : IO β := do
  if slots.isEmpty then
    throw (IO.userError s!"{label} pool is empty")
  let idx ← tracker.atomically do
    let st ← get
    if st.active.size < slots.size then
      throw (IO.userError s!"{label} slot tracker size mismatch")
    let idle? := (List.range slots.size).find? fun i => st.active.getD i 0 == 0
    let (idx, nextOverflow) := match idle? with
      | some i => (i, st.nextOverflow)
      | none => (st.nextOverflow % slots.size, st.nextOverflow + 1)
    let updated := st.active.set! idx (st.active.getD idx 0 + 1)
    set ({ active := updated, nextOverflow } : SlotTracker)
    return idx
  let slot ← if h : idx < slots.size then
    pure slots[idx]
  else
    tracker.atomically (modify fun st =>
      { st with active := st.active.set! idx (st.active.getD idx 0 - 1) })
    throw (IO.userError s!"{label} pool index out of bounds")
  try
    k slot
  finally
    tracker.atomically (modify fun st =>
      { st with active := st.active.set! idx (st.active.getD idx 0 - 1) })

end Hydra.Sql
