module

public import HydraSqlSQLiteFfi.Persistent
public import Std.Data.HashMap
public import Std.Sync.Mutex

/-! Process-wide connection cache for persistent `libsqlite3` clients keyed by
`(canonicalPath, foreignKeys, readOnly, requireDeleteMode, busyMs)`. Detects replaced
or overwritten files via `SQLITE_FCNTL_HAS_MOVED` and full
`(st_dev, st_ino, mtime_sec, mtime_nsec, st_size)` checks so recreated or modified
databases at the same path transparently reopen without hitting an unlinked file
descriptor or stale cached pages. -/

namespace Hydra.Sql.SQLiteFfi.Pool

private abbrev Key := String × Bool × Bool × Bool × UInt32

private structure CacheState where
  nextGen : Nat := 0
  entries : Std.HashMap Key (Nat × PersistentClient) := {}
  deriving Nonempty

initialize cache : Std.Mutex CacheState ←
  Std.Mutex.new {}

private def isInMemory (path : System.FilePath) : Bool :=
  path.toString == ":memory:" || path.toString.startsWith "file::memory:"

private def canonicalPath (path : System.FilePath) : IO System.FilePath := do
  if isInMemory path || path.isAbsolute then return path
  return (← IO.currentDir) / path

private def getOrOpen (database : System.FilePath) (create : Bool := false)
    (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO PersistentClient := do
  let path ← canonicalPath database
  if isInMemory path then
    return ← PersistentClient.open { path, create, readOnly, busyMs, foreignKeys, requireDeleteMode }
  let key : Key := (path.toString, foreignKeys, readOnly, requireDeleteMode, busyMs)
  let existing? ← cache.atomically do
    let st ← get
    return st.entries[key]?
  if let some (gen, client) := existing? then
    if ← client.sameFile then
      return client
    let stale? ← cache.atomically do
      let st ← get
      match st.entries[key]? with
      | some (curGen, curClient) =>
        if curGen == gen then
          set { st with entries := st.entries.erase key }
          return some curClient
        else
          return none
      | none => return none
    if let some stale := stale? then
      try stale.close catch _ => pure ()
  let fresh ← PersistentClient.open { path, create, readOnly, busyMs, foreignKeys, requireDeleteMode }
  let (chosen, duplicate?) ← cache.atomically do
    let st ← get
    if let some (_, winner) := st.entries[key]? then
      return (winner, some fresh)
    let gen := st.nextGen
    set ({ nextGen := gen + 1, entries := st.entries.insert key (gen, fresh) } : CacheState)
    return (fresh, none)
  if let some dup := duplicate? then
    try dup.close catch _ => pure ()
  return chosen

/-- Execute a SQL batch through the cached persistent `libsqlite3` client.
Preserves `synchronous = EXTRA`, `foreign_keys`, `busy_timeout`, and
optional `DELETE` journal mode checks, and clears temp objects between batches. -/
public def pooledQueryLines (database : System.FilePath) (sql : String)
    (create : Bool := false) (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO String := do
  let client ← getOrOpen database (create := create) (readOnly := readOnly)
    (busyMs := busyMs) (foreignKeys := foreignKeys) (requireDeleteMode := requireDeleteMode)
  try
    client.queryLines sql
  finally
    if isInMemory database then
      try client.close catch _ => pure ()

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
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO String := do
  let client ← getOrOpen database (create := create) (readOnly := readOnly)
    (busyMs := busyMs) (foreignKeys := foreignKeys) (requireDeleteMode := requireDeleteMode)
  try
    client.queryLinesParams sql params
  finally
    if isInMemory database then
      try client.close catch _ => pure ()

/-- Execute a single parameterized SQL statement across `rows` through the cached
persistent `libsqlite3` client under one lock acquisition, optionally bracketed by
`beginSql` and `commitSql`. -/
public def pooledExecBatchParams (database : System.FilePath)
    (beginSql stmtSql : String) (rows : Array (Array Param)) (commitSql : String)
    (create : Bool := false) (readOnly : Bool := false) (busyMs : UInt32 := 5000)
    (foreignKeys : Bool := true) (requireDeleteMode : Bool := false) : IO String := do
  let client ← getOrOpen database (create := create) (readOnly := readOnly)
    (busyMs := busyMs) (foreignKeys := foreignKeys) (requireDeleteMode := requireDeleteMode)
  try
    client.execBatchParams beginSql stmtSql rows commitSql
  finally
    if isInMemory database then
      try client.close catch _ => pure ()

/-- Close and evict all cached persistent clients. -/
public def closeAll : IO Unit := do
  let clients ← cache.atomically do
    let st ← get
    set ({ st with entries := {} } : CacheState)
    return st.entries.values.map (·.2)
  for client in clients do
    client.close

end Hydra.Sql.SQLiteFfi.Pool
