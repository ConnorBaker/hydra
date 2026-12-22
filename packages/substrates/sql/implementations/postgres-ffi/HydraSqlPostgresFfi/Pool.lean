module

public import HydraSqlPostgresFfi.Persistent
public import Std.Data.HashMap
public import Std.Sync.Mutex

/-! Process-wide connection cache for persistent `libpq` clients keyed by
`(serviceFile, serviceName)`. Avoids per-transaction `psql` fork/exec and
TCP/TLS reconnect overhead while distributing writes across 4 lazy persistent
writers and reads across 8 lazy persistent readers via round-robin selection.
New connections are opened outside the global cache mutex. -/

namespace Hydra.Sql.PostgresFfi.Pool

private abbrev Key := String × String

private structure PoolEntry where
  writers : Array PersistentClient
  nextWriter : Std.Mutex Nat
  readers : Array PersistentClient
  nextReader : Std.Mutex Nat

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
    let nextWriter ← Std.Mutex.new 0
    let nextReader ← Std.Mutex.new 0
    return { writers, nextWriter, readers, nextReader }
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

private def pickFromPool (clients : Array PersistentClient) (nextIdx : Std.Mutex Nat)
    (label : String) : IO PersistentClient := do
  if clients.isEmpty then
    throw (IO.userError s!"PostgreSQL {label} pool is empty")
  let idx ← nextIdx.atomically do
    let current ← get
    let idx := current % clients.size
    set (idx + 1)
    return idx
  if h : idx < clients.size then
    return clients[idx]
  else
    throw (IO.userError s!"PostgreSQL {label} pool index out of bounds")

private def pickClient (entry : PoolEntry) (readOnly : Bool) : IO PersistentClient :=
  if readOnly then
    pickFromPool entry.readers entry.nextReader "reader"
  else
    pickFromPool entry.writers entry.nextWriter "writer"

/-- Execute trusted adapter SQL through the cached persistent `libpq` client
for `(serviceFile, service)`. Read-only transactions distribute across the
entry's reader pool; writes distribute across its writer pool. When
`repeatableReadOnReadOnly` is true, read-only transactions run at
`REPEATABLE READ READ ONLY`. -/
public def pooledTransaction (serviceFile : System.FilePath) (service : String)
    (repeatableReadOnReadOnly : Bool := false) : Transaction :=
  fun statement readOnly => do
    let entry ← getOrOpenEntry serviceFile service
    let client ← pickClient entry readOnly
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
  let client ← pickClient entry readOnly
  client.transactionPrepared run
    (readOnly := readOnly)
    (repeatableRead := readOnly && repeatableReadOnReadOnly)

/-- Execute trusted read-only SQL before `deadline` (`IO.monoMsNow`) through
the cached persistent `libpq` reader pool for `(serviceFile, service)`. -/
public def pooledReadUntil (serviceFile : System.FilePath) (service : String)
    (deadline : Nat) (sql : String) : IO String := do
  let entry ← getOrOpenEntry serviceFile service
  let client ← pickClient entry true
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
