module

public import Std.Data.HashMap
public import Std.Sync.Mutex

/-! Thread-safe process-wide keyed resource pool with lock-free opens and
racing-open loser cleanup. New entries are opened outside the cache mutex; if
two callers race to populate the same key, the loser's entry is closed outside
the mutex and the winner's entry is returned. -/

namespace Hydra.Sql

/-- Thread-safe map of lazily populated resource entries keyed by `Key`. -/
public structure KeyedResourcePool (Key : Type) (Entry : Type) [BEq Key] [Hashable Key] where
  private mk ::
  private cache : Std.Mutex (Std.HashMap Key Entry)
  private closeEntry : Entry → IO Unit

public instance {Key Entry : Type} [BEq Key] [Hashable Key] :
    Nonempty (KeyedResourcePool Key Entry) :=
  let ⟨mutex⟩ := (inferInstance : Nonempty (Std.Mutex (Std.HashMap Key Entry)))
  ⟨⟨mutex, fun _ => pure ()⟩⟩

namespace KeyedResourcePool

/-- Create an empty keyed resource pool using `closeEntry` to release displaced
or evicted entries outside the pool mutex. -/
public def new {Key Entry : Type} [BEq Key] [Hashable Key]
    (closeEntry : Entry → IO Unit) : IO (KeyedResourcePool Key Entry) := do
  let cache ← Std.Mutex.new ({} : Std.HashMap Key Entry)
  return { cache, closeEntry }

/-- Look up `key` or call `openEntry` outside the cache mutex. If another caller
populates `key` concurrently, close the duplicate entry outside the mutex and
return the winning entry. -/
public def getOrOpen {Key Entry : Type} [BEq Key] [Hashable Key]
    (pool : KeyedResourcePool Key Entry) (key : Key)
    (openEntry : IO Entry) : IO Entry := do
  if let some entry ← pool.cache.atomically (return (← get)[key]?) then
    return entry
  let fresh ← openEntry
  let (chosen, duplicate?) ← pool.cache.atomically do
    let map ← get
    if let some winner := map[key]? then
      return (winner, some fresh)
    set (map.insert key fresh)
    return (fresh, none)
  if let some dup := duplicate? then
    pool.closeEntry dup
  return chosen

/-- Atomically drain all cached entries from the pool and close them outside
the cache mutex. Attempts to close every entry even if one fails, rethrowing
the first error afterward. -/
public def closeAll {Key Entry : Type} [BEq Key] [Hashable Key]
    (pool : KeyedResourcePool Key Entry) : IO Unit := do
  let entries ← pool.cache.atomically do
    let map ← get
    set ({} : Std.HashMap Key Entry)
    return map.values
  let mut firstError : Option IO.Error := none
  for entry in entries do
    try
      pool.closeEntry entry
    catch err =>
      if firstError.isNone then firstError := some err
  if let some err := firstError then
    throw err

end KeyedResourcePool

end Hydra.Sql
