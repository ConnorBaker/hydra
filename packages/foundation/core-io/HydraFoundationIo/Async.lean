module

public import Std.Sync.Mutex

/-! Lightweight concurrency primitives: `lazyOnce` and `supervise`. JSON-free. -/

namespace Hydra.Async

/-- Build a thread-safe lazy initializer backed by `Std.Mutex`.
A failing attempt leaves the cache empty so a later caller may retry.
`load` executes while holding the mutex, so it must not re-enter this initializer. -/
public def lazyOnce {α : Type} (load : IO α) : IO (IO α) := do
  let slot ← Std.Mutex.new (none : Option α)
  return slot.atomically do
    if let some value ← get then return value
    let value ← load
    set (some value)
    return value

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