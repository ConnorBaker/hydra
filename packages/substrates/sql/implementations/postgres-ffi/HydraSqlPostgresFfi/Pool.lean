module

public import HydraSqlPostgresFfi.Persistent
public import Std.Data.HashMap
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

private structure SlotTracker where
  active : Array Nat
  nextOverflow : Nat := 0

private structure PoolEntry where
  writers : Array PersistentClient
  writerTracker : Std.Mutex SlotTracker
  readers : Array PersistentClient
  readerTracker : Std.Mutex SlotTracker

private def defaultWriterCount : Nat := 4
private def defaultReaderCount : Nat := 8

initialize cache : Std.Mutex (Std.HashMap Key PoolEntry) ←
  Std.Mutex.new {}

private def closeEntry (entry : PoolEntry) : IO Unit := do
  for writer in entry.writers do
    try writer.close catch _ => pure ()
  for reader in entry.readers do
    try reader.close catch _ => pure ()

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
    let writerTracker ← Std.Mutex.new { active := Array.replicate defaultWriterCount 0 }
    let readerTracker ← Std.Mutex.new { active := Array.replicate defaultReaderCount 0 }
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
  if let some entry ← cache.atomically (return (← get)[key]?) then
    return entry
  let fresh ← openEntry serviceFile service connectTimeoutSec
  let (chosen, duplicate?) ← cache.atomically do
    let map ← get
    if let some winner := map[key]? then
      return (winner, some fresh)
    set (map.insert key fresh)
    return (fresh, none)
  if let some dup := duplicate? then
    closeEntry dup
  return chosen

private def withPooledClient {α : Type} (clients : Array PersistentClient)
    (tracker : Std.Mutex SlotTracker) (label : String)
    (k : PersistentClient → IO α) : IO α := do
  if clients.isEmpty then
    throw (IO.userError s!"PostgreSQL {label} pool is empty")
  let idx ← tracker.atomically do
    let st ← get
    let idle? := (List.range clients.size).find? fun i => st.active.getD i 0 == 0
    let (idx, nextOverflow) := match idle? with
      | some i => (i, st.nextOverflow)
      | none => (st.nextOverflow % clients.size, st.nextOverflow + 1)
    let updated := st.active.set! idx (st.active.getD idx 0 + 1)
    set ({ active := updated, nextOverflow } : SlotTracker)
    return idx
  let client ← if h : idx < clients.size then
    pure clients[idx]
  else
    tracker.atomically (modify fun st =>
      { st with active := st.active.set! idx (st.active.getD idx 0 - 1) })
    throw (IO.userError s!"PostgreSQL {label} pool index out of bounds")
  try
    k client
  finally
    tracker.atomically (modify fun st =>
      { st with active := st.active.set! idx (st.active.getD idx 0 - 1) })

private def withClient {α : Type} (entry : PoolEntry) (readOnly : Bool)
    (k : PersistentClient → IO α) : IO α :=
  if readOnly then
    withPooledClient entry.readers entry.readerTracker "reader" k
  else
    withPooledClient entry.writers entry.writerTracker "writer" k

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

/-- Execute trusted read-only SQL before `deadline` (`IO.monoMsNow`) through
the cached persistent `libpq` reader pool for `(serviceFile, service)`. -/
public def pooledReadUntil (serviceFile : System.FilePath) (service : String)
    (deadline : Nat) (sql : String) : IO String := do
  let entry ← getOrOpenEntry serviceFile service
  withClient entry true fun client =>
    client.readUntil deadline sql

/-- Close and evict all cached persistent clients. -/
public def closeAll : IO Unit := do
  let entries ← cache.atomically do
    let map ← get
    set ({} : Std.HashMap Key PoolEntry)
    return map.values
  for entry in entries do
    closeEntry entry

end Hydra.Sql.PostgresFfi.Pool
