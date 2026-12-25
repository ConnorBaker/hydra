module

public import HydraSqlApi.SlotTracker
public import HydraSqlSQLiteFfi.Persistent
public import Std.Data.HashMap
public import Std.Sync.Mutex

/-! Process-wide connection cache for persistent `libsqlite3` clients keyed by
`(canonicalPath, foreignKeys, readOnly, requireDeleteMode, busyMs)`.
Keeps writers serialized on one connection and `:memory:` databases strictly
1-connection, while scaling on-disk read-only entries up to 4 concurrent reader
connections via the shared idle-first `SlotTracker` (opening slot 0 eagerly and
slots 1..3 lazily under contention). Detects replaced or overwritten files via
`SQLITE_FCNTL_HAS_MOVED` and full `(st_dev, st_ino, mtime_sec, mtime_nsec,
st_size)` checks with generation-fenced eviction. -/

namespace Hydra.Sql.SQLiteFfi.Pool

private abbrev Key := String × Bool × Bool × Bool × UInt32

private def defaultReaderCount : Nat := 4

private structure PoolEntry where
  clients : Array PersistentClient
  tracker : Std.Mutex Hydra.Sql.SlotTracker

private structure CacheState where
  nextGen : Nat := 0
  entries : Std.HashMap Key (Nat × PoolEntry) := {}
  deriving Nonempty

initialize cache : Std.Mutex CacheState ←
  Std.Mutex.new {}

private def closeEntry (entry : PoolEntry) : IO Unit := do
  for client in entry.clients do
    try client.close catch _ => pure ()

private def entrySameFile (entry : PoolEntry) : IO Bool := do
  let mut sawOpen := false
  for client in entry.clients do
    if ← client.isOpen then
      sawOpen := true
      unless ← client.sameFile do
        return false
  return sawOpen

private def openEntry (path : System.FilePath) (create readOnly : Bool)
    (busyMs : UInt32) (foreignKeys requireDeleteMode : Bool) : IO PoolEntry := do
  let config : Config := { path, create, readOnly, busyMs, foreignKeys, requireDeleteMode }
  let first ← PersistentClient.open config
  let clients ← if readOnly then
    try
      let mut arr := #[first]
      for _ in [1:defaultReaderCount] do
        let extra ← PersistentClient.openLazy { config with create := false }
        arr := arr.push extra
      pure arr
    catch err =>
      try first.close catch _ => pure ()
      throw err
  else
    pure #[first]
  let tracker ← Hydra.Sql.SlotTracker.new clients.size
  return { clients, tracker }

private def getOrOpenEntry (path : System.FilePath) (create : Bool := false)
    (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO PoolEntry := do
  let key : Key := (path.toString, foreignKeys, readOnly, requireDeleteMode, busyMs)
  let existing? ← cache.atomically do
    let st ← get
    return st.entries[key]?
  if let some (gen, entry) := existing? then
    if ← entrySameFile entry then
      return entry
    let stale? ← cache.atomically do
      let st ← get
      match st.entries[key]? with
      | some (curGen, curEntry) =>
        if curGen == gen then
          set { st with entries := st.entries.erase key }
          return some curEntry
        else
          return none
      | none => return none
    if let some stale := stale? then
      closeEntry stale
  let fresh ← openEntry path create readOnly busyMs foreignKeys requireDeleteMode
  let (chosen, duplicate?) ← cache.atomically do
    let st ← get
    if let some (_, winner) := st.entries[key]? then
      return (winner, some fresh)
    let gen := st.nextGen
    set ({ nextGen := gen + 1, entries := st.entries.insert key (gen, fresh) } : CacheState)
    return (fresh, none)
  if let some dup := duplicate? then
    closeEntry dup
  return chosen

private def withPooled {α : Type} (database : System.FilePath)
    (create readOnly : Bool) (busyMs : UInt32) (foreignKeys requireDeleteMode : Bool)
    (k : PersistentClient → IO α) : IO α := do
  let path ← resolveConfigPath database
  if isInMemory path then
    let client ← PersistentClient.open { path, create, readOnly, busyMs, foreignKeys, requireDeleteMode }
    try
      k client
    finally
      try client.close catch _ => pure ()
  else
    let entry ← getOrOpenEntry path create readOnly busyMs foreignKeys requireDeleteMode
    let label := if readOnly then "SQLite reader" else "SQLite writer"
    Hydra.Sql.SlotTracker.withSlot entry.clients entry.tracker label k

/-- Execute a SQL batch through the cached persistent `libsqlite3` client.
Preserves `synchronous = EXTRA`, `foreign_keys`, `busy_timeout`, and
optional `DELETE` journal mode checks, and clears temp objects between batches. -/
public def pooledQueryLines (database : System.FilePath) (sql : String)
    (create : Bool := false) (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO String :=
  withPooled database create readOnly busyMs foreignKeys requireDeleteMode fun client =>
    client.queryLines sql

/-- Execute a SQL batch with `errorPrefix` context on failure, matching `queryStrict`. -/
public def pooledQueryStrict (database : System.FilePath) (sql errorPrefix : String)
    (create : Bool := false) (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO String := do
  try
    pooledQueryLines database sql (create := create) (readOnly := readOnly)
      (busyMs := busyMs) (foreignKeys := foreignKeys) (requireDeleteMode := requireDeleteMode)
  catch err =>
    throw (IO.userError s!"{errorPrefix}\n{err}")

/-- Execute a single parameterized SQL query through the cached persistent `libsqlite3` client.
Preserves `synchronous = EXTRA`, `foreign_keys`, `busy_timeout`, and
optional `DELETE` journal mode checks, and clears temp objects between batches. -/
public def pooledQueryLinesParams (database : System.FilePath) (sql : String)
    (params : Array Param)
    (create : Bool := false) (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO String :=
  withPooled database create readOnly busyMs foreignKeys requireDeleteMode fun client =>
    client.queryLinesParams sql params

/-- Execute a single parameterized SQL statement across `rows` through the cached
persistent `libsqlite3` client under one lock acquisition, optionally bracketed by
`beginSql` and `commitSql`. -/
public def pooledExecBatchParams (database : System.FilePath)
    (beginSql stmtSql : String) (rows : Array (Array Param)) (commitSql : String)
    (create : Bool := false) (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO String :=
  withPooled database create readOnly busyMs foreignKeys requireDeleteMode fun client =>
    client.execBatchParams beginSql stmtSql rows commitSql

/-- Close and evict all cached persistent clients. -/
public def closeAll : IO Unit := do
  let entries ← cache.atomically do
    let st ← get
    set ({ st with entries := {} } : CacheState)
    return st.entries.values.map (·.2)
  for entry in entries do
    closeEntry entry

end Hydra.Sql.SQLiteFfi.Pool
