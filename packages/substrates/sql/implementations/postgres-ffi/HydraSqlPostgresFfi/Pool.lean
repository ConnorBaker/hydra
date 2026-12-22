module

public import HydraSqlPostgresFfi.Persistent
public import Std.Data.HashMap
public import Std.Sync.Mutex

/-! Process-wide connection cache for persistent `libpq` clients keyed by
`(serviceFile, serviceName)`. Avoids per-transaction `psql` fork/exec and
TCP/TLS reconnect overhead while keeping one serialized writer alongside a
bounded round-robin pool of read-only clients so concurrent HTTP GET reads do
not block behind one `PGconn`. New connections are opened outside the global
cache mutex. -/

namespace Hydra.Sql.PostgresFfi.Pool

private abbrev Key := String × String

private structure PoolEntry where
  writer : PersistentClient
  readers : Array PersistentClient
  nextReader : Std.Mutex Nat

private def defaultReaderCount : Nat := 3

initialize cache : Std.Mutex (Std.HashMap Key PoolEntry) ←
  Std.Mutex.new {}

private def closeEntry (entry : PoolEntry) : IO Unit := do
  try entry.writer.close catch _ => pure ()
  for reader in entry.readers do
    try reader.close catch _ => pure ()

private def openEntry (serviceFile : System.FilePath) (service : String)
    (connectTimeoutSec : UInt32) : IO PoolEntry := do
  let writer ← PersistentClient.openLazy serviceFile service connectTimeoutSec
  let opened ← IO.mkRef (#[] : Array PersistentClient)
  try
    for _ in [:defaultReaderCount] do
      let reader ← PersistentClient.openLazy serviceFile service connectTimeoutSec
      opened.modify (·.push reader)
    let readers ← opened.get
    let nextReader ← Std.Mutex.new 0
    return { writer, readers, nextReader }
  catch err =>
    for reader in (← opened.get) do
      try reader.close catch _ => pure ()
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

private def pickClient (entry : PoolEntry) (readOnly : Bool) : IO PersistentClient := do
  unless readOnly && !entry.readers.isEmpty do
    return entry.writer
  let idx ← entry.nextReader.atomically do
    let current ← get
    let idx := current % entry.readers.size
    set (idx + 1)
    return idx
  return entry.readers[idx]?.getD entry.writer

/-- Execute trusted adapter SQL through the cached persistent `libpq` client
for `(serviceFile, service)`. Read-only transactions distribute across the
entry's reader pool; writes serialize on its writer handle. When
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
