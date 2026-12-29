module

public import Std.Sync.Mutex

/-! Idle-first bounded slot scheduler and reconnecting single-handle lifecycle
shared by persistent SQL connection pools and FFI clients. Prefers slots with
zero active callers (keeping per-connection caches warm and open connection
counts minimal when uncontended) and overflows round-robin under contention. -/

namespace Hydra.Sql

/-- Active-caller counts and round-robin overflow cursor for a fixed slot array. -/
private structure SlotStateCounts where
  active : Array Nat
  nextOverflow : Nat := 0

/-- Fixed array of pooled slots paired with its idle-first tracker and closer. -/
public structure TrackedSlots (α : Type) where
  private mk ::
  private slots : Array α
  private tracker : Std.Mutex SlotStateCounts
  private label : String
  private closeSlot : α → IO Unit

namespace TrackedSlots

/-- Open `count` slots with `openAt i`, closing already-opened slots on error. -/
public def init {α : Type} (label : String) (count : Nat)
    (openAt : Nat → IO α) (closeSlot : α → IO Unit) : IO (TrackedSlots α) := do
  let opened ← IO.mkRef (#[] : Array α)
  try
    for i in [:count] do
      let slot ← openAt i
      opened.modify (·.push slot)
  catch err =>
    for slot in (← opened.get) do
      try closeSlot slot catch _ => pure ()
    throw err
  let slots ← opened.get
  return { slots, tracker := ← Std.Mutex.new { active := Array.replicate slots.size 0 }, label, closeSlot }

/-- Acquire a slot preferring idle slots, run `k`, and release the slot on exit. -/
public def withSlot {α β : Type} (pool : TrackedSlots α) (k : α → IO β) : IO β := do
  if pool.slots.isEmpty then
    throw (IO.userError s!"{pool.label} pool is empty")
  let idx ← pool.tracker.atomically do
    let some idx ← modifyGet fun st =>
      if st.active.size < pool.slots.size then (none, st) else
      let idle := (st.active.findIdx? (· == 0)).filter (· < pool.slots.size)
      let (idx, nextOverflow) := match idle with
        | some i => (i, st.nextOverflow)
        | none => (st.nextOverflow % pool.slots.size, st.nextOverflow + 1)
      (some idx, { active := st.active.modify idx (· + 1), nextOverflow })
      | throw (IO.userError s!"{pool.label} slot tracker size mismatch")
    return idx
  let release := pool.tracker.atomically (modify fun st =>
    { st with active := st.active.modify idx (· - 1) })
  let slot ← if h : idx < pool.slots.size then
    pure pool.slots[idx]
  else
    release
    throw (IO.userError s!"{pool.label} pool index out of bounds")
  try
    k slot
  finally
    release

/-- Close every slot, ignoring individual close errors. -/
public def closeAll {α : Type} (pool : TrackedSlots α) : IO Unit := do
  for slot in pool.slots do
    try pool.closeSlot slot catch _ => pure ()

end TrackedSlots

/-- Mutex-guarded single connection slot state for reconnecting FFI clients. -/
public structure SlotState (α : Type) where
  conn : Option α := none
  closed : Bool := false

/-- Close any cached connection inside `st` (ignoring close errors) and clear it. -/
public def SlotState.drop {α : Type} (close : α → IO Unit)
    (st : SlotState α) : IO (SlotState α) := do
  if let some conn := st.conn then
    try close conn catch _ => pure ()
  return { st with conn := none }

/-- Return the cached connection if `isValid` holds; otherwise drop it and open a fresh one. -/
public def SlotState.acquire {α : Type} (label : String) (close : α → IO Unit)
    (isValid : α → IO Bool) (openConn : IO α) :
    Std.AtomicT (SlotState α) IO α := do
  let st ← get
  if st.closed then
    throw (IO.userError s!"{label} persistent client is closed")
  if let some conn := st.conn then
    if ← isValid conn then
      return conn
    set (← st.drop close)
  let conn ← openConn
  set { (← get) with conn := some conn }
  return conn

/-- Serialize acquisition and use. Acquisition owns pre-body failure policy
(e.g. a reconnect before `BEGIN`); after entry, only cleanup may run on
failure. In particular `act` is never retried. -/
@[inline] public def SlotState.run (state : Std.Mutex (SlotState α))
    (acquire : Std.AtomicT (SlotState α) IO α)
    (cleanup : α → Std.AtomicT (SlotState α) IO Unit)
    (act : α → Std.AtomicT (SlotState α) IO β) : IO β :=
  state.atomically do
    let conn ← acquire
    try act conn catch err =>
      cleanup conn
      throw err

/-- Drop the cached connection if `isValid` no longer holds. -/
public def SlotState.cleanup {α : Type} (close : α → IO Unit)
    (isValid : α → IO Bool) (conn : α) : Std.AtomicT (SlotState α) IO Unit := do
  unless ← isValid conn do
    try close conn catch _ => pure ()
    modify fun st => { st with conn := none }

/-- Close any cached connection and permanently mark the slot closed. -/
public def SlotState.close {α : Type} (closeFn : α → IO Unit)
    (state : Std.Mutex (SlotState α)) : IO Unit :=
  state.atomically do
    let st ← (← get).drop closeFn
    set { st with closed := true }

/-- Test a predicate on the cached connection, returning `false` if closed, absent, or throwing. -/
public def SlotState.check {α : Type} (state : Std.Mutex (SlotState α))
    (pred : α → IO Bool) : IO Bool :=
  state.atomically do
    let st ← get
    if st.closed then return false
    let some conn := st.conn | return false
    try pred conn catch _ => pure false

end Hydra.Sql
