module

public import HydraSqlApi.KeyedPool
public import HydraSqlApi.SlotTracker
public import HydraSqlSQLiteFfi.Persistent

/-! Process-wide connection cache for persistent `libsqlite3` clients keyed by
`(canonicalPath, foreignKeys, readOnly, requireDeleteMode, busyMs)`.
Keeps writers serialized on one connection and `:memory:` databases strictly
1-connection, while scaling on-disk read-only entries up to 4 concurrent reader
connections via the shared idle-first `TrackedSlots` (opening slot 0 eagerly and
slots 1..3 lazily under contention). Detects replaced or overwritten files via
`SQLITE_FCNTL_HAS_MOVED` and full `(st_dev, st_ino, mtime_sec, mtime_nsec,
st_size)` checks with generation-fenced eviction. -/

namespace Hydra.Sql.SQLiteFfi.Pool

private abbrev Key := String × Bool × Bool × Bool × UInt32

initialize cache : KeyedResourcePool Key (TrackedSlots PersistentClient) ←
  KeyedResourcePool.new (·.closeAll)

private def openEntry (config : Config) : IO (TrackedSlots PersistentClient) :=
  let (label, count) := if config.readOnly then ("SQLite reader", 4) else ("SQLite writer", 1)
  TrackedSlots.init label count (fun i => PersistentClient.open config (eager := i == 0)) (·.close)

/-- In-memory databases belong to one invocation. For files the create
permission is per invocation, not part of the cached connection identity. -/
private def withPooled (config : Config) (k : PersistentClient → IO α) : IO α := do
  let path ← resolveConfigPath config.path
  let config := { config with path }
  if isInMemory path then
    withHandle (PersistentClient.open config) (fun c => try c.close catch _ => pure ()) k
  else
    let key := (path.toString, config.foreignKeys, config.readOnly, config.requireDeleteMode, config.busyMs)
    let entry ← cache.getOrOpen key (openEntry config)
    entry.withSlot k

/-- Execute a SQL batch through the cached persistent `libsqlite3` client.
Preserves `synchronous = EXTRA`, `foreign_keys`, `busy_timeout`, and
optional `DELETE` journal mode checks, and clears temp objects between batches. -/
public def pooledQueryLines (database : System.FilePath) (sql : String)
    (create : Bool := false) (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO String :=
  withPooled ⟨database, create, readOnly, busyMs, foreignKeys, requireDeleteMode⟩ fun client =>
    client.queryLines sql (allowCreate := create && !readOnly)

/-- Execute a single parameterized SQL query through the cached persistent `libsqlite3` client.
Preserves `synchronous = EXTRA`, `foreign_keys`, `busy_timeout`, and
optional `DELETE` journal mode checks, and clears temp objects between batches. -/
public def pooledQueryLinesParams (database : System.FilePath) (sql : String)
    (params : Array Param)
    (create : Bool := false) (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO String :=
  withPooled ⟨database, create, readOnly, busyMs, foreignKeys, requireDeleteMode⟩ fun client =>
    client.queryLinesParams sql params (allowCreate := create && !readOnly)

/-- Execute an interactive transaction exposing null-preserving prepared queries
and raw DDL execution over the cached persistent `libsqlite3` connection pool. -/
public def pooledWithTransactionCells {α : Type} (database : System.FilePath)
    (run : (String → Array Param → IO (Array (Array (Option String)))) → (String → IO Unit) → IO α)
    (create : Bool := false) (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO α :=
  withPooled ⟨database, create, readOnly, busyMs, foreignKeys, requireDeleteMode⟩ fun client =>
    client.withTransaction (readOnly := readOnly) fun c => run c.queryCellsParams c.exec

/-- Execute a single parameterized SQL statement across `rows` through the cached
persistent `libsqlite3` client under one lock acquisition, optionally bracketed by
`beginSql` and `commitSql`. -/
public def pooledExecBatchParams (database : System.FilePath)
    (beginSql stmtSql : String) (rows : Array (Array Param)) (commitSql : String)
    (create : Bool := false) (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO String :=
  withPooled ⟨database, create, readOnly, busyMs, foreignKeys, requireDeleteMode⟩ fun client =>
    client.execBatchParams beginSql stmtSql rows commitSql (allowCreate := create && !readOnly)

/-- Close and evict all cached persistent clients. -/
public def closeAll : IO Unit :=
  cache.closeAll

end Hydra.Sql.SQLiteFfi.Pool
