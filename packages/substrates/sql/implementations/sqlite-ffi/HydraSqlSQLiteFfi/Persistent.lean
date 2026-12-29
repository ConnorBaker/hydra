module

public import HydraSqlApi.SlotTracker
public import HydraSqlSQLiteFfi.Connection

/-! Thread-safe, auto-reconnecting persistent `libsqlite3` client.
Preserves `PRAGMA synchronous = EXTRA`, `PRAGMA foreign_keys = ON`,
`busy_timeout = 5000`, and `DELETE` journal mode across operations, and rolls
back any transaction left open by a failed batch so persistent connections never
stay poisoned. -/

namespace Hydra.Sql.SQLiteFfi

/-- Persistent SQLite connection configuration. -/
public structure Config where
  path : System.FilePath
  create : Bool := false
  readOnly : Bool := false
  busyMs : UInt32 := 5000
  foreignKeys : Bool := true
  requireDeleteMode : Bool := true

/-- Whether `path` refers to an in-memory SQLite database. -/
@[expose] public def isInMemory (path : System.FilePath) : Bool :=
  path.toString == ":memory:" || path.toString.startsWith "file::memory:"

/-- Resolve non-memory SQLite paths against the current working directory. -/
@[expose] public def resolveConfigPath (path : System.FilePath) : IO System.FilePath := do
  if isInMemory path || path.isAbsolute then return path
  return (← IO.currentDir) / path

/-- Thread-safe, auto-reconnecting persistent `sqlite3` client for one connection. -/
public structure PersistentClient where
  private mk ::
  config : Config
  private state : Std.Mutex (SlotState Connection)

namespace PersistentClient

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

private def connect (config : Config) (create : Bool) : IO Connection :=
  Connection.open config.path create config.readOnly config.busyMs config.foreignKeys config.requireDeleteMode

private def acquire (config : Config) (allowCreate : Bool := false) :
    Std.AtomicT (SlotState Connection) IO Connection :=
  SlotState.acquire "SQLite" (·.close)
    (fun conn => do pure ((← conn.sameFile config.path) && (← ensureClean config conn)))
    (connect config allowCreate)

private def cleanupAfter (config : Config) : Connection → Std.AtomicT (SlotState Connection) IO Unit :=
  SlotState.cleanup (·.close) (ensureClean config)

private def runBatch (client : PersistentClient) (act : Connection → IO α)
    (allowCreate : Bool := false) : IO α :=
  let cleanup := cleanupAfter client.config
  SlotState.run client.state (acquire client.config allowCreate) cleanup fun conn => do
    let value ← act conn
    if ← conn.inTransaction then
      -- Preserve the immediate cleanup and the normal failed-batch cleanup.
      cleanup conn
      throw (IO.userError "SQLite batch left an uncommitted transaction")
    return value

/-- Only the eager slot may create at open. Resolve paths before caching;
subsequent acquisition takes its creation permission from that call. -/
public def «open» (config : Config) (eager : Bool := true) : IO PersistentClient := do
  let path ← resolveConfigPath config.path
  let config := { config with path, create := eager && config.create }
  let conn ← if eager then some <$> connect config config.create else pure none
  return ⟨config, ← Std.Mutex.new { conn }⟩

/-- Close the cached `sqlite3` handle and prevent subsequent operations. Idempotent. -/
public def close (client : PersistentClient) : IO Unit :=
  SlotState.close (·.close) client.state

/-- Check whether the underlying `sqlite3` handle is currently open. -/
public def isOpen (client : PersistentClient) : IO Bool :=
  SlotState.check client.state (·.isOpen)

/-- Check whether the cached handle still refers to the same inode as its configured path. -/
public def sameFile (client : PersistentClient) : IO Bool :=
  SlotState.check client.state fun conn => do
    pure ((← conn.isOpen) && (← conn.sameFile client.config.path))

/-- Open a persistent client, pass it to `act`, and always close it on exit. -/
public def withClient {α : Type} (config : Config) (act : PersistentClient → IO α) : IO α :=
  withHandle («open» config) (·.close) act

/-- Execute one or more SQL statements sequentially, rolling back any partial
transaction on failure. -/
public def exec (client : PersistentClient) (sql : String) : IO Unit :=
  client.runBatch fun c => c.exec sql

/-- Execute one or more SQL statements sequentially and return trimmed `|`-delimited rows. -/
public def queryLines (client : PersistentClient) (sql : String)
    (allowCreate : Bool := false) : IO String :=
  client.runBatch (allowCreate := allowCreate) fun c => c.queryLines sql

/-- Execute a single parameterized SQL statement. -/
public def execParams (client : PersistentClient) (sql : String) (params : Array Param) : IO Unit :=
  client.runBatch fun c => c.execParams sql params

/-- Execute a single parameterized SQL query and return trimmed `|`-delimited rows. -/
public def queryLinesParams (client : PersistentClient) (sql : String) (params : Array Param)
    (allowCreate : Bool := false) : IO String :=
  client.runBatch (allowCreate := allowCreate) fun c => c.queryLinesParams sql params

/-- Execute a single parameterized SQL statement across `rows` inside one lock
acquisition, optionally bracketed by `beginSql` and `commitSql`, returning
trimmed `|`-delimited result rows. -/
public def execBatchParams (client : PersistentClient)
    (beginSql stmtSql : String) (rows : Array (Array Param)) (commitSql : String)
    (allowCreate : Bool := false) : IO String :=
  client.runBatch (allowCreate := allowCreate) fun c => c.execBatchParams beginSql stmtSql rows commitSql

/-- Run `act` inside a serialized `BEGIN;` (when `readOnly`) or `BEGIN IMMEDIATE;` transaction. -/
public def withTransaction {α : Type} (client : PersistentClient)
    (act : Connection → IO α) (readOnly : Bool := false) : IO α :=
  SlotState.run client.state (acquire client.config) (cleanupAfter client.config) fun conn =>
    conn.withTransaction (readOnly := readOnly) act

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
public def transaction (client : PersistentClient) : Transaction := fun sql readOnly =>
  if hasExplicitTransaction sql then
    client.runBatch fun c => c.withQueryOnly readOnly (c.queryLines sql)
  else
    client.withTransaction (readOnly := readOnly) fun c => c.queryLines sql

end PersistentClient

end Hydra.Sql.SQLiteFfi
