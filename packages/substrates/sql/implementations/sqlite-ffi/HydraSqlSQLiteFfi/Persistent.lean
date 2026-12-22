module

public import HydraSqlSQLiteFfi.Connection
public import Std.Sync.Mutex

/-! Thread-safe, auto-reconnecting and pooled persistent `libsqlite3` drivers.
Preserves `PRAGMA synchronous = EXTRA`, `PRAGMA foreign_keys = ON`,
`busy_timeout = 5000`, and `DELETE` journal mode across operations, rolls back
any transaction left open by a failed batch so persistent connections never
stay poisoned, and keeps a serialized writer alongside a bounded read-only pool. -/

namespace Hydra.Sql.SQLiteFfi

/-- SQLite transaction runner `(sql, readOnly) → IO String`. -/
public abbrev Transaction := String → Bool → IO String

/-- Persistent SQLite connection configuration. -/
public structure Config where
  path : System.FilePath
  create : Bool := false
  readOnly : Bool := false
  busyMs : UInt32 := 5000
  foreignKeys : Bool := true
  requireDeleteMode : Bool := true

private def isInMemory (path : System.FilePath) : Bool :=
  path.toString == ":memory:" || path.toString.startsWith "file::memory:"

private def resolveConfigPath (path : System.FilePath) : IO System.FilePath := do
  if isInMemory path || path.isAbsolute then return path
  return (← IO.currentDir) / path

private structure ClientState where
  conn : Option Connection := none
  closed : Bool := false
  -- Once the initial open (possibly with `create := true`) has succeeded,
  -- reconnects require the existing file rather than silently creating a fresh
  -- empty database if the file disappears.
  allowCreate : Bool := false

/-- Thread-safe, auto-reconnecting persistent `sqlite3` client for one connection. -/
public structure PersistentClient where
  private mk ::
  config : Config
  private state : Std.Mutex ClientState

namespace PersistentClient

private def dropSlot (st : ClientState) : IO ClientState := do
  if let some conn := st.conn then
    try conn.close catch _ => pure ()
  return { st with conn := none }

private def ensureClean (config : Config) (conn : Connection) : IO Bool := do
  let openNow ← try conn.isOpen catch _ => pure false
  unless openNow do return false
  let inTx ← try conn.inTransaction catch _ => pure true
  if inTx then
    try
      conn.exec "ROLLBACK;"
      if ← conn.inTransaction then
        return false
    catch _ =>
      return false
  unless config.readOnly do
    try conn.exec "PRAGMA query_only = OFF;" catch _ => return false
  let fkSql := if config.foreignKeys then "PRAGMA foreign_keys = ON;" else "PRAGMA foreign_keys = OFF;"
  try conn.exec fkSql catch _ => return false
  try conn.resetTemp catch _ => pure ()
  return true

private def acquire (config : Config) : Std.AtomicT ClientState IO Connection := do
  let st ← get
  if st.closed then
    throw (IO.userError "SQLite persistent client is closed")
  if let some conn := st.conn then
    if (← ensureClean config conn) && (← conn.sameFile config.path) then
      return conn
    set (← dropSlot st)
  let current ← get
  let conn ← Connection.open config.path current.allowCreate config.readOnly
    config.busyMs config.foreignKeys config.requireDeleteMode
  set { current with conn := some conn, allowCreate := false }
  return conn

private def cleanupAfter (config : Config) (conn : Connection) : Std.AtomicT ClientState IO Unit := do
  unless ← ensureClean config conn do
    try conn.close catch _ => pure ()
    modify fun st => { st with conn := none }

private def runBatch {α : Type} (client : PersistentClient) (act : Connection → IO α) : IO α :=
  client.state.atomically do
    let conn ← acquire client.config
    try
      let value ← act conn
      if ← conn.inTransaction then
        cleanupAfter client.config conn
        throw (IO.userError "SQLite batch left an uncommitted transaction")
      return value
    catch err =>
      cleanupAfter client.config conn
      throw err

/-- Resolve non-memory paths to absolute paths, open a persistent `sqlite3`
connection immediately, and wrap it in a mutex-guarded reconnecting client. -/
public def «open» (config : Config) : IO PersistentClient := do
  let path ← resolveConfigPath config.path
  let resolved := { config with path }
  let conn ← Connection.open resolved.path resolved.create resolved.readOnly
    resolved.busyMs resolved.foreignKeys resolved.requireDeleteMode
  let mutex ← Std.Mutex.new { conn := some conn, allowCreate := false }
  return ⟨resolved, mutex⟩

/-- Open a persistent SQLite client with keyword defaults matching `Connection.open`. -/
public def openPath (path : System.FilePath)
    (create : Bool := false) (readOnly : Bool := false)
    (busyMs : UInt32 := 5000) (foreignKeys : Bool := true)
    (requireDeleteMode : Bool := true) : IO PersistentClient :=
  «open» { path, create, readOnly, busyMs, foreignKeys, requireDeleteMode }

/-- Close the cached `sqlite3` handle and prevent subsequent operations. Idempotent. -/
public def close (client : PersistentClient) : IO Unit :=
  client.state.atomically do
    let st ← dropSlot (← get)
    set { st with closed := true }

/-- Check whether the underlying `sqlite3` handle is currently open. -/
public def isOpen (client : PersistentClient) : IO Bool :=
  client.state.atomically do
    let st ← get
    if st.closed then return false
    let some conn := st.conn | return false
    try conn.isOpen catch _ => pure false

/-- Check whether the cached handle still refers to the same inode as its configured path. -/
public def sameFile (client : PersistentClient) : IO Bool :=
  client.state.atomically do
    let st ← get
    if st.closed then return false
    let some conn := st.conn | return false
    try
      pure ((← conn.isOpen) && (← conn.sameFile client.config.path))
    catch _ =>
      pure false

/-- Open a persistent client, pass it to `act`, and always close it on exit. -/
public def withClient {α : Type} (config : Config) (act : PersistentClient → IO α) : IO α := do
  let client ← «open» config
  try
    act client
  finally
    client.close

/-- Execute one or more SQL statements sequentially, rolling back any partial
transaction on failure. -/
public def exec (client : PersistentClient) (sql : String) : IO Unit :=
  client.runBatch fun c => c.exec sql

/-- Execute one or more SQL statements sequentially and return trimmed `|`-delimited rows. -/
public def queryLines (client : PersistentClient) (sql : String) : IO String :=
  client.runBatch fun c => c.queryLines sql

/-- Execute a single parameterized SQL statement. -/
public def execParams (client : PersistentClient) (sql : String) (params : Array Param) : IO Unit :=
  client.runBatch fun c => c.execParams sql params

/-- Execute a single parameterized SQL query and return trimmed `|`-delimited rows. -/
public def queryLinesParams (client : PersistentClient) (sql : String) (params : Array Param) :
    IO String :=
  client.runBatch fun c => c.queryLinesParams sql params

/-- Execute a single parameterized SQL statement across `rows` inside one lock
acquisition, optionally bracketed by `beginSql` and `commitSql`, returning
trimmed `|`-delimited result rows. -/
public def execBatchParams (client : PersistentClient)
    (beginSql stmtSql : String) (rows : Array (Array Param)) (commitSql : String) :
    IO String :=
  client.runBatch fun c => c.execBatchParams beginSql stmtSql rows commitSql

/-- Run `act` inside a serialized `BEGIN;` (when `readOnly`) or `BEGIN IMMEDIATE;` transaction. -/
public def withTransaction {α : Type} (client : PersistentClient)
    (act : Connection → IO α) (readOnly : Bool := false) : IO α :=
  client.state.atomically do
    let conn ← acquire client.config
    try
      conn.withTransaction (readOnly := readOnly) act
    catch err =>
      cleanupAfter client.config conn
      throw err

private def hasExplicitTransaction (sql : String) : Bool :=
  let noComments := (sql.splitOn "\n").foldl (init := "") fun acc raw =>
    let line := raw.trimAscii.copy
    if line.isEmpty || line.startsWith "--" then acc else acc ++ "\n" ++ line
  let rec loop : List String → Bool
    | [] => false
    | raw :: rest =>
      let s := raw.trimAscii.copy.toLower
      if s.isEmpty || s.startsWith "pragma " || s.startsWith "pragma\t" then loop rest
      else s == "begin" || s.startsWith "begin " || s.startsWith "begin\t" || s.startsWith "begin\n" || s.startsWith "begin\r"
  loop (noComments.splitOn ";")

/-- Execute a SQL batch inside a transaction and return trimmed rows after `COMMIT`.
If `sql` already starts with an explicit `BEGIN` transaction block (after optional
leading comments/`PRAGMA`s), execute it directly inside `withQueryOnly readOnly`
without wrapping a second `BEGIN`. -/
public def queryLinesInTransaction (client : PersistentClient) (sql : String)
    (readOnly : Bool := false) : IO String :=
  if hasExplicitTransaction sql then
    client.runBatch fun c => c.withQueryOnly readOnly (c.queryLines sql)
  else
    client.withTransaction (readOnly := readOnly) fun c => c.queryLines sql

/-- Execute a SQL batch with `errorPrefix` context on failure, matching `Hydra.Sql.SQLite.queryStrict`. -/
public def queryStrict (client : PersistentClient) (sql errorPrefix : String) : IO String := do
  try
    client.queryLines sql
  catch err =>
    throw (IO.userError s!"{errorPrefix}\n{err}")

/-- Execute a SQL batch and verify it reports `delete` journal mode. -/
public def requireDeleteMode (client : PersistentClient)
    (sql commandErrorPrefix modeError : String) : IO Unit := do
  unless (← client.queryStrict sql commandErrorPrefix) == "delete" do
    throw (IO.userError modeError)

/-- View this persistent client as a `Transaction` (`sql → readOnly → IO String`). -/
public def transaction (client : PersistentClient) : Transaction :=
  fun sql readOnly => client.queryLinesInTransaction sql (readOnly := readOnly)

end PersistentClient

/-- Create or open a SQLite store in `DELETE` mode with `EXTRA` sync, apply `schema`
inside a transaction, and return the open persistent client. -/
public def initializeStore (path : System.FilePath) (schema : String)
    (busyMs : UInt32 := 5000) (foreignKeys : Bool := true) : IO PersistentClient := do
  let client ← PersistentClient.openPath path (create := true) (readOnly := false)
    (busyMs := busyMs) (foreignKeys := foreignKeys) (requireDeleteMode := true)
  try
    client.withTransaction fun c => c.exec schema
    return client
  catch err =>
    client.close
    throw err

private structure PoolState where
  readers : Array PersistentClient
  nextReader : Nat := 0
  closed : Bool := false

/-- Persistent SQLite query and transaction driver with one serialized writer
and a bounded round-robin pool of read-only reader connections.
In-memory databases share the single writer connection because each `:memory:`
connection opens an isolated database. -/
public structure Pool where
  private mk ::
  writer : PersistentClient
  private readers : Std.Mutex PoolState
  config : Config

namespace Pool

/-- Open a persistent SQLite pool. For on-disk databases, opens one writable
connection (unless `readOnly := true`) and `readerCount` read-only connections. -/
public def «open» (path : System.FilePath)
    (create : Bool := false) (readOnly : Bool := false)
    (busyMs : UInt32 := 5000) (foreignKeys : Bool := true)
    (requireDeleteMode : Bool := true) (readerCount : Nat := 2) : IO Pool := do
  let resolvedPath ← resolveConfigPath path
  let config : Config := {
    path := resolvedPath, create, readOnly, busyMs, foreignKeys, requireDeleteMode }
  let writer ← PersistentClient.open config
  let readers ← if isInMemory resolvedPath then
      pure #[]
    else
      let openedRef ← IO.mkRef (#[] : Array PersistentClient)
      try
        for _ in [:readerCount] do
          let reader ← PersistentClient.open { config with create := false, readOnly := true }
          openedRef.modify (·.push reader)
        openedRef.get
      catch err =>
        for reader in (← openedRef.get) do
          reader.close
        writer.close
        throw err
  let mutex ← Std.Mutex.new { readers }
  return ⟨writer, mutex, config⟩

/-- Close the writer and all pooled reader connections. Idempotent. -/
public def close (pool : Pool) : IO Unit := do
  pool.writer.close
  let readers ← pool.readers.atomically do
    let st ← get
    set { st with readers := #[], closed := true }
    return st.readers
  for reader in readers do
    reader.close

/-- Open a pool, pass it to `act`, and always close all connections on exit. -/
public def withPool {α : Type} (path : System.FilePath) (act : Pool → IO α)
    (create : Bool := false) (readOnly : Bool := false)
    (busyMs : UInt32 := 5000) (foreignKeys : Bool := true)
    (requireDeleteMode : Bool := true) (readerCount : Nat := 2) : IO α := do
  let pool ← «open» path create readOnly busyMs foreignKeys requireDeleteMode readerCount
  try
    act pool
  finally
    pool.close

private def pickClient (pool : Pool) (readOnly : Bool) : IO PersistentClient := do
  unless readOnly do return pool.writer
  pool.readers.atomically do
    let st ← get
    if st.closed then
      throw (IO.userError "SQLite pool is closed")
    if st.readers.isEmpty then
      return pool.writer
    let idx := st.nextReader % st.readers.size
    set { st with nextReader := idx + 1 }
    return st.readers[idx]?.getD pool.writer

/-- Run `act` inside a transaction on a pooled reader (when `readOnly`) or the writer. -/
public def withTransaction {α : Type} (pool : Pool)
    (act : Connection → IO α) (readOnly : Bool := false) : IO α := do
  let client ← pool.pickClient readOnly
  client.withTransaction (readOnly := readOnly) act

/-- Execute a SQL batch directly on a pooled reader (when `readOnly`) or the writer. -/
public def queryLines (pool : Pool) (sql : String) (readOnly : Bool := false) : IO String := do
  let client ← pool.pickClient readOnly
  client.queryLines sql

/-- Execute a SQL batch inside a transaction on a pooled reader (when `readOnly`) or the writer. -/
public def queryLinesInTransaction (pool : Pool) (sql : String) (readOnly : Bool := false) :
    IO String := do
  let client ← pool.pickClient readOnly
  client.queryLinesInTransaction sql (readOnly := readOnly)

/-- Execute a write SQL batch on the serialized writer connection. -/
public def exec (pool : Pool) (sql : String) : IO Unit :=
  pool.writer.exec sql

/-- Execute a parameterized write SQL statement on the serialized writer connection. -/
public def execParams (pool : Pool) (sql : String) (params : Array Param) : IO Unit :=
  pool.writer.execParams sql params

/-- Execute a parameterized SQL query on a pooled reader (when `readOnly`) or the writer. -/
public def queryLinesParams (pool : Pool) (sql : String) (params : Array Param)
    (readOnly : Bool := false) : IO String := do
  let client ← pool.pickClient readOnly
  client.queryLinesParams sql params

/-- View this pool as a `Transaction` (`sql → readOnly → IO String`). -/
public def transaction (pool : Pool) : Transaction :=
  fun sql readOnly => pool.queryLinesInTransaction sql (readOnly := readOnly)

end Pool

end Hydra.Sql.SQLiteFfi
