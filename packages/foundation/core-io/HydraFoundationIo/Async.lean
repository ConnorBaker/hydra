module

public import Std.Data.HashMap
public import Std.Sync.Mutex

/-! Lightweight concurrency primitives: `lazyOnce`, `Singleflight`,
`BoundedCache`, and `supervise`. JSON-free. -/

namespace Hydra.Async

/-- Thread-safe lazy initializer that can be cleared so the next caller reloads. -/
public structure ResettableLazy (α : Type) where
  /-- Return the cached value, or execute `load` while holding the mutex. -/
  get : IO α
  /-- Clear the cached value so the next `get` reloads. -/
  reset : BaseIO Unit

/-- Build a thread-safe resettable lazy initializer backed by `Std.Mutex`.
A failing attempt leaves the cache empty so a later caller may retry.
`load` executes while holding the mutex, so it must not re-enter this initializer. -/
public def resettableLazy {α : Type} (load : IO α) : IO (ResettableLazy α) := do
  let slot ← Std.Mutex.new (none : Option α)
  return {
    get := slot.atomically do
      if let some value ← get then return value
      let value ← load
      set (some value)
      return value
    reset := slot.atomically (set (none : Option α))
  }

/-- Build a thread-safe lazy initializer backed by `Std.Mutex`.
A failing attempt leaves the cache empty so a later caller may retry.
`load` executes while holding the mutex, so it must not re-enter this initializer. -/
public def lazyOnce {α : Type} (load : IO α) : IO (IO α) :=
  (·.get) <$> resettableLazy load

/-- Per-key in-flight call deduplicator. Concurrent callers sharing a key wait
on the same `IO.Promise` instead of launching duplicate work. -/
public structure Singleflight (κ α : Type) [BEq κ] [Hashable κ] where
  private inflight : Std.Mutex (Std.HashMap κ (IO.Promise (Except IO.Error α)))

namespace Singleflight

/-- Create an empty `Singleflight` coordinator. -/
public def new {κ α : Type} [BEq κ] [Hashable κ] : IO (Singleflight κ α) :=
  return ⟨← Std.Mutex.new {}⟩

private def acquire {κ α : Type} [BEq κ] [Hashable κ] (sf : Singleflight κ α) (key : κ) :
    IO (Bool × IO.Promise (Except IO.Error α)) :=
  sf.inflight.atomically do
    let map ← get
    if let some existing := map[key]? then
      return (false, existing)
    let p ← IO.Promise.new
    set (map.insert key p)
    return (true, p)

private def complete {κ α : Type} [BEq κ] [Hashable κ] (sf : Singleflight κ α)
    (key : κ) (promise : IO.Promise (Except IO.Error α)) (load : IO α) :
    BaseIO (Except IO.Error α) := do
  let outcome ← load.toBaseIO
  sf.inflight.atomically do
    modify (·.erase key)
  promise.resolve outcome
  return outcome

/-- Execute `load` for `key` if no call for `key` is currently in flight, or
await the in-flight call's outcome otherwise. -/
public def run {κ α : Type} [BEq κ] [Hashable κ] (sf : Singleflight κ α)
    (key : κ) (load : IO α) : IO α := do
  let (leader, promise) ← sf.acquire key
  if !leader then
    let some outcome ← IO.wait promise.result?
      | throw (IO.userError "singleflight promise dropped without resolving")
    IO.ofExcept outcome
  else
    IO.ofExcept (← sf.complete key promise load)

/-- Start `load` for `key` on a dedicated task if no call for `key` is currently
in flight, returning the shared `IO.Promise` immediately without blocking. -/
public def start {κ α : Type} [BEq κ] [Hashable κ] (sf : Singleflight κ α)
    (key : κ) (load : IO α) : IO (IO.Promise (Except IO.Error α)) := do
  let (leader, promise) ← sf.acquire key
  if leader then
    discard <| IO.asTask (prio := .dedicated) do
      discard <| sf.complete key promise load
  return promise

/-- Non-blocking poll for a `Singleflight` promise returned by `start`.
Returns `none` if the call is still in flight. -/
public def tryPoll {α : Type} (promise : IO.Promise (Except IO.Error α)) :
    BaseIO (Option (Except IO.Error α)) := do
  if ← promise.isResolved then
    return ← IO.wait promise.result?
  return none

end Singleflight

/-- Bounded mutex-guarded cache with FIFO insertion-order eviction. -/
public structure BoundedCache (κ α : Type) [BEq κ] [Hashable κ] where
  private capacity : Nat
  private state : Std.Mutex (Std.HashMap κ α × Array κ)

namespace BoundedCache

/-- Create an empty `BoundedCache` retaining at most `capacity` entries. -/
public def new {κ α : Type} [BEq κ] [Hashable κ] (capacity : Nat) :
    IO (BoundedCache κ α) :=
  return ⟨capacity, ← Std.Mutex.new ({}, #[])⟩

/-- Look up `key` if present. -/
public def get? {κ α : Type} [BEq κ] [Hashable κ] (cache : BoundedCache κ α)
    (key : κ) : BaseIO (Option α) :=
  cache.state.atomically do
    return (← get).1[key]?

/-- Insert or replace `key` with `value`, evicting the oldest entry if over capacity. -/
public def insert {κ α : Type} [BEq κ] [Hashable κ] (cache : BoundedCache κ α)
    (key : κ) (value : α) : BaseIO Unit :=
  cache.state.atomically do
    if cache.capacity == 0 then return
    let (map, order) ← get
    if map.contains key then
      set (map.insert key value, order)
    else
      let mut m := map.insert key value
      let mut o := order.push key
      while o.size > cache.capacity do
        let some evicted := o[0]? | break
        o := o.extract 1 o.size
        m := m.erase evicted
      set (m, o)

/-- Return the cached value for `key` if present, otherwise invoke `load`,
cache its result, and return it. -/
public def getOrLoad {κ α : Type} [BEq κ] [Hashable κ] (cache : BoundedCache κ α)
    (key : κ) (load : IO α) : IO α := do
  if let some hit ← cache.get? key then return hit
  let value ← load
  cache.insert key value
  return value

/-- Remove `key` from the cache if present. -/
public def erase {κ α : Type} [BEq κ] [Hashable κ] (cache : BoundedCache κ α)
    (key : κ) : BaseIO Unit :=
  cache.state.atomically do
    let (map, order) ← get
    set (map.erase key, order.filter (· != key))

/-- Number of entries currently stored in the cache. -/
public def size {κ α : Type} [BEq κ] [Hashable κ] (cache : BoundedCache κ α) :
    BaseIO Nat :=
  cache.state.atomically do
    return (← get).1.size

end BoundedCache

/-- Run `jobs` concurrently on dedicated tasks. If any job fails or exits
unexpectedly, or the caller is canceled, cancel and join all started tasks.
Supervised jobs must cooperate with cancellation for `finally` to return. -/
public def supervise (jobs : Array (IO Unit)) (pollMs : Nat := 100)
    (unexpectedExitMessage : String := "supervised task exited unexpectedly") : IO Unit := do
  let sleepMs := (max 1 (min pollMs 2147483647)).toUInt32
  let running ← IO.mkRef (#[] : Array (Task (Except IO.Error Unit)))
  try
    for job in jobs do
      if ← IO.checkCanceled then return
      let task ← IO.asTask job .dedicated
      running.modify (·.push task)
    let tasks ← running.get
    while !(← IO.checkCanceled) do
      for task in tasks do
        if ← IO.hasFinished task then
          match ← IO.wait task with
          | .error error => throw error
          | .ok () => throw (IO.userError unexpectedExitMessage)
      IO.sleep sleepMs
  finally
    let tasks ← running.get
    for task in tasks do IO.cancel task
    for task in tasks do discard <| IO.wait task

end Hydra.Async