module

public import HydraSqlApi.KeyedPool
public import HydraSqlApi.SlotTracker
public import HydraSqlPostgresFfi.Persistent
public import Std.Sync.Mutex

/-! Process-wide connection cache for persistent `libpq` clients keyed by
`(serviceFile, serviceName)`. Avoids per-transaction `psql` fork/exec and
TCP/TLS reconnect overhead while reusing idle connections first (keeping
prepared-statement caches warm and connection counts minimal when uncontended)
and scaling up to 4 concurrent writers / 8 concurrent readers with overflow
round-robin under contention. New connections are opened outside the global
cache mutex. -/

namespace Hydra.Sql.PostgresFfi.Pool

private abbrev Key := String × String

private structure PoolEntry where
  writers : Array PersistentClient
  writerTracker : Std.Mutex Hydra.Sql.SlotTracker
  readers : Array PersistentClient
  readerTracker : Std.Mutex Hydra.Sql.SlotTracker

private def defaultWriterCount : Nat := 4
private def defaultReaderCount : Nat := 8

private def closeEntry (entry : PoolEntry) : IO Unit := do
  for writer in entry.writers do
    try writer.close catch _ => pure ()
  for reader in entry.readers do
    try reader.close catch _ => pure ()

initialize cache : Hydra.Sql.KeyedResourcePool Key PoolEntry ←
  Hydra.Sql.KeyedResourcePool.new closeEntry

private def openEntry (serviceFile : System.FilePath) (service : String)
    (connectTimeoutSec : UInt32) : IO PoolEntry := do
  let openedWriters ← IO.mkRef (#[] : Array PersistentClient)
  let openedReaders ← IO.mkRef (#[] : Array PersistentClient)
  try
    for _ in [:defaultWriterCount] do
      let writer ← PersistentClient.openLazy serviceFile service connectTimeoutSec
      openedWriters.modify (·.push writer)
    for _ in [:defaultReaderCount] do
      let reader ← PersistentClient.openLazy serviceFile service connectTimeoutSec
      openedReaders.modify (·.push reader)
    let writers ← openedWriters.get
    let readers ← openedReaders.get
    let writerTracker ← Hydra.Sql.SlotTracker.new defaultWriterCount
    let readerTracker ← Hydra.Sql.SlotTracker.new defaultReaderCount
    return { writers, writerTracker, readers, readerTracker }
  catch err =>
    for reader in (← openedReaders.get) do
      try reader.close catch _ => pure ()
    for writer in (← openedWriters.get) do
      try writer.close catch _ => pure ()
    throw err

private def getOrOpenEntry (serviceFile : System.FilePath) (service : String)
    (connectTimeoutSec : UInt32 := 5) : IO PoolEntry := do
  validateService serviceFile service
  let key : Key := (serviceFile.toString, service)
  cache.getOrOpen key (openEntry serviceFile service connectTimeoutSec)

private def withClient {α : Type} (entry : PoolEntry) (readOnly : Bool)
    (k : PersistentClient → IO α) : IO α :=
  if readOnly then
    Hydra.Sql.SlotTracker.withSlot entry.readers entry.readerTracker "PostgreSQL reader" k
  else
    Hydra.Sql.SlotTracker.withSlot entry.writers entry.writerTracker "PostgreSQL writer" k

/-- Execute trusted adapter SQL through the cached persistent `libpq` client
for `(serviceFile, service)`. Read-only transactions use the reader pool; writes
use the writer pool, reusing idle connections first and overflowing round-robin
under contention. When `repeatableReadOnReadOnly` is true, read-only
transactions run at `REPEATABLE READ READ ONLY`. -/
public def pooledTransaction (serviceFile : System.FilePath) (service : String)
    (repeatableReadOnReadOnly : Bool := false) : Transaction :=
  fun statement readOnly => do
    let entry ← getOrOpenEntry serviceFile service
    withClient entry readOnly fun client =>
      client.withTransaction
        (readOnly := readOnly)
        (repeatableRead := readOnly && repeatableReadOnReadOnly)
        fun c => c.queryLines statement

/-- Execute multiple typed prepared-statement queries inside one pooled
transaction using the selected connection's 64-slot LRU prepared statement
cache. Each query returns one `Array String` entry per result row. -/
public def pooledTransactionPrepared {α : Type} (serviceFile : System.FilePath)
    (service : String)
    (run : (String → Array Param → IO (Array String)) → IO α)
    (readOnly : Bool := false)
    (repeatableReadOnReadOnly : Bool := false) : IO α := do
  let entry ← getOrOpenEntry serviceFile service
  withClient entry readOnly fun client =>
    client.transactionPrepared run
      (readOnly := readOnly)
      (repeatableRead := readOnly && repeatableReadOnReadOnly)

/-- Execute an interactive null-preserving prepared-statement transaction
through the cached persistent `libpq` pool. -/
public def pooledTransactionCells {α : Type} (serviceFile : System.FilePath)
    (service : String)
    (run : (String → Array Param → IO (Array (Array (Option String)))) → (String → IO Unit) → IO α)
    (readOnly : Bool := false)
    (repeatableReadOnReadOnly : Bool := false) : IO α := do
  let entry ← getOrOpenEntry serviceFile service
  withClient entry readOnly fun client =>
    client.transactionCells run
      (readOnly := readOnly)
      (repeatableRead := readOnly && repeatableReadOnReadOnly)

/-- Execute trusted read-only SQL before `deadline` (`IO.monoMsNow`) through
the cached persistent `libpq` reader pool for `(serviceFile, service)`. -/
public def pooledReadUntil (serviceFile : System.FilePath) (service : String)
    (deadline : Nat) (sql : String) : IO String := do
  let entry ← getOrOpenEntry serviceFile service
  withClient entry true fun client =>
    client.readUntil deadline sql

/-- Close and evict all cached persistent clients. -/
public def closeAll : IO Unit :=
  cache.closeAll

end Hydra.Sql.PostgresFfi.Pool
