module

public import Std.Sync.Mutex

/-! Idle-first bounded slot scheduler and reconnecting single-handle lifecycle
shared by persistent SQL connection pools and FFI clients. -/

namespace Hydra.Sql

/-- One flag per slot, shared by ordinary and deadline-bounded checkouts.
The lowest idle index keeps sequential calls on the same warm connection. -/
public structure TrackedSlots (α : Type) where
  private mk ::
  private slots : Array α
  private idle : Std.Mutex (Vector Bool slots.size)
  private available : Std.Condvar
  private label : String
  private closeSlot : α → IO Unit

namespace TrackedSlots

private def closeSlots (slots : Array α) (closeSlot : α → IO Unit) : IO Unit := do
  for slot in slots do
    try closeSlot slot catch _ => pure ()

/-- Open `count` slots with `openAt i`, closing already-opened slots on error. -/
public def init {α : Type} (label : String) (count : Nat)
    (openAt : Nat → IO α) (closeSlot : α → IO Unit) : IO (TrackedSlots α) := do
  let mut slots := #[]
  for i in [:count] do
    let slot ← try openAt i catch err =>
      closeSlots slots closeSlot
      throw err
    slots := slots.push slot
  return { slots, idle := ← Std.Mutex.new (Vector.replicate slots.size true),
           available := ← Std.Condvar.new, label, closeSlot }

private def claim (idle : Vector Bool n) : Option (Fin n) × Vector Bool n :=
  match idle.findFinIdx? id with
  | none => (none, idle)
  | some i => (some i, idle.set i false)

/-- Exact first-idle selection for the update inside the tracker mutex. -/
private theorem claim_spec {n : Nat} (idle : Vector Bool n) (i : Fin n) :
    (claim idle).1 = some i ↔ (idle[i] = true ∧ ∀ j : Fin n, j < i → idle[j] ≠ true) := by
  rcases idle with ⟨a, rfl⟩
  have fst : (claim a.toVector).1 = a.findFinIdx? id := by
    simp only [claim, Vector.findFinIdx?, Fin.cast_refl, Option.map_id_fun, id_eq]
    cases a.findFinIdx? id <;> rfl
  exact (congrArg (· = some i) fst).to_iff.trans Array.findFinIdx?_eq_some_iff

private def checkout (pool : TrackedSlots α) (until? : Option (Nat × IO.Error)) :
    IO (Fin pool.slots.size) := do
  let isFalse nonempty := decEq pool.slots.size 0 |
    throw (IO.userError s!"{pool.label} pool is empty")
  letI : NeZero pool.slots.size := ⟨nonempty⟩
  match until? with
  | none => pool.idle.atomically do
    repeat
      if let some i ← modifyGet claim then return i
      pool.available.wait pool.idle
  | some (deadline, expired) => do
    -- Condvar has no timed wait. An async timer's continuations may need the
    -- very worker blocked in libpq. Sleep on the caller, outside the mutex.
    let mut delay := 1
    repeat
      let attempt ← pool.idle.tryAtomically do
        if (← IO.monoMsNow) ≥ deadline then throw expired
        modifyGet claim
      if let some (some i) := attempt then return i
      let now ← IO.monoMsNow
      if now ≥ deadline then throw expired
      IO.sleep (min delay (deadline - now)).toUInt32
      delay := min 8 (2 * delay)

/-- Lease the lowest idle slot, waiting for any release. An optional absolute
`IO.monoMsNow` deadline bounds admission, not the caller's action. -/
public def withSlot {α β : Type} (pool : TrackedSlots α) (k : α → IO β)
    (until? : Option (Nat × IO.Error) := none) : IO β := do
  let i ← pool.checkout until?
  try
    k pool.slots[i]
  finally
    pool.idle.atomically (modify (·.set i true))
    pool.available.notifyOne

/-- Close every slot, ignoring individual close errors. -/
public def closeAll {α : Type} (pool : TrackedSlots α) : IO Unit :=
  closeSlots pool.slots pool.closeSlot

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
