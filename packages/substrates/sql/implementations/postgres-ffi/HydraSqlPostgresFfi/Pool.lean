module

public import HydraSqlApi.KeyedPool
public import HydraSqlApi.SlotTracker
public import HydraSqlPostgresFfi.Persistent

/-! Process-wide connection cache for persistent `libpq` clients keyed by
`(serviceFile, serviceName)`. Avoids per-transaction `psql` fork/exec and
TCP/TLS reconnect overhead while reusing idle connections first (keeping
prepared-statement caches warm and connection counts minimal when uncontended)
and scaling up to 4 concurrent writers / 8 concurrent readers. Overflow
waits for any idle slot. New connections are opened outside the global
cache mutex. -/

namespace Hydra.Sql.PostgresFfi.Pool

private abbrev Key := String × String

private structure PoolEntry where
  writers : Hydra.Sql.TrackedSlots PersistentClient
  readers : Hydra.Sql.TrackedSlots PersistentClient

initialize cache : Hydra.Sql.KeyedResourcePool Key PoolEntry ←
  Hydra.Sql.KeyedResourcePool.new fun entry => do
    entry.writers.closeAll
    entry.readers.closeAll

private def openEntry (config : ClientConfig) : IO PoolEntry := do
  let openOne (_ : Nat) := PersistentClient.open config (eager := false)
  let writers ← TrackedSlots.init "PostgreSQL writer" 4 openOne (·.close)
  try
    let readers ← TrackedSlots.init "PostgreSQL reader" 8 openOne (·.close)
    return { writers, readers }
  catch err =>
    writers.closeAll
    throw err

private def selectPool (serviceFile : System.FilePath) (service : String)
    (readOnly : Bool) : IO (TrackedSlots PersistentClient) := do
  validateService serviceFile service
  let entry ← cache.getOrOpen (serviceFile.toString, service) (openEntry { serviceFile, service })
  return if readOnly then entry.readers else entry.writers

private def withTransaction (serviceFile : System.FilePath) (service : String)
    (readOnly repeatableReadOnReadOnly : Bool) (act : Connection → IO α) : IO α := do
  (← selectPool serviceFile service readOnly).withSlot fun client =>
    client.withTransaction act readOnly (readOnly && repeatableReadOnReadOnly)

/-- Execute trusted adapter SQL through the cached persistent `libpq` client
for `(serviceFile, service)`. Read-only transactions use the reader pool; writes
use the writer pool, reusing idle connections first and waiting for any release
under contention. When `repeatableReadOnReadOnly` is true, read-only
transactions run at `REPEATABLE READ READ ONLY`. -/
public def pooledTransaction (serviceFile : System.FilePath) (service : String)
    (repeatableReadOnReadOnly : Bool := false) : Transaction :=
  fun statement readOnly =>
    withTransaction serviceFile service readOnly repeatableReadOnReadOnly (·.queryLines statement)

/-- Execute multiple typed prepared-statement queries inside one pooled
transaction using the selected connection's 64-slot LRU prepared statement
cache. Each query returns one `Array String` entry per result row. -/
public def pooledTransactionPrepared {α : Type} (serviceFile : System.FilePath)
    (service : String)
    (run : (String → Array Param → IO (Array String)) → IO α)
    (readOnly : Bool := false)
    (repeatableReadOnReadOnly : Bool := false) : IO α :=
  withTransaction serviceFile service readOnly repeatableReadOnReadOnly fun c => run c.queryRowsPrepared

/-- Execute an interactive null-preserving prepared-statement transaction
through the cached persistent `libpq` pool. -/
public def pooledTransactionCells {α : Type} (serviceFile : System.FilePath)
    (service : String)
    (run : (String → Array Param → IO (Array (Array (Option String)))) → (String → IO Unit) → IO α)
    (readOnly : Bool := false)
    (repeatableReadOnReadOnly : Bool := false) : IO α :=
  withTransaction serviceFile service readOnly repeatableReadOnReadOnly fun c =>
    run c.queryCellsPrepared c.exec

/-- Execute trusted read-only SQL before `deadline` (`IO.monoMsNow`) through
the cached persistent `libpq` reader pool, including the wait for a slot. -/
public def pooledReadUntil (serviceFile : System.FilePath) (service : String)
    (deadline : Nat) (sql : String) : IO String := do
  (← selectPool serviceFile service true).withSlot (·.readUntil deadline sql)
    (some (deadline, PersistentClient.readExpired))

/-- Close and evict all cached persistent clients. -/
public def closeAll : IO Unit :=
  cache.closeAll

end Hydra.Sql.PostgresFfi.Pool
