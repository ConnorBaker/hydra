module

public import Init.System.IO

/-! Persistent libsqlite3 C FFI connection adapter.
Keeps one native `sqlite3` handle open with `PRAGMA synchronous = EXTRA`,
`PRAGMA foreign_keys = ON`, `busy_timeout = 5000`, and `DELETE` journal mode. -/

namespace Hydra.Sql.SQLiteFfi

private opaque ConnectionImpl.Pointed : NonemptyType.{0}

/-- Persistent native `sqlite3` database connection owned by the C bridge. -/
public def Connection : Type := ConnectionImpl.Pointed.type

public instance : Nonempty Connection := ConnectionImpl.Pointed.property

/-- Typed parameter values bound via `sqlite3_bind_*` on prepared statements. -/
public inductive Param where
  | null
  | int (value : Int64)
  | text (value : String)
  | blob (value : ByteArray)
  deriving BEq

namespace Connection

/-- Open a persistent `sqlite3` connection. By default requires an existing file,
enforces `PRAGMA synchronous = EXTRA`, `PRAGMA foreign_keys = ON`,
`busy_timeout = 5000`, and `PRAGMA journal_mode = DELETE`. -/
@[extern "hydra_sqlite_open"]
public opaque openPath (path : @& System.FilePath)
    (create : Bool := false) (readOnly : Bool := false)
    (busyMs : UInt32 := 5000) (foreignKeys : Bool := true)
    (requireDeleteMode : Bool := true) : IO Connection

/-- Open a persistent `sqlite3` connection using `System.FilePath`. -/
public def «open» (path : System.FilePath)
    (create : Bool := false) (readOnly : Bool := false)
    (busyMs : UInt32 := 5000) (foreignKeys : Bool := true)
    (requireDeleteMode : Bool := true) : IO Connection :=
  openPath path create readOnly busyMs foreignKeys requireDeleteMode

/-- Close the native `sqlite3` connection idempotently. -/
@[extern "hydra_sqlite_close"]
public opaque close (conn : @& Connection) : IO Unit

/-- Execute one or more SQL statements sequentially, stopping at the first error
(matching `-bail` completion semantics). -/
@[extern "hydra_sqlite_exec"]
public opaque exec (conn : @& Connection) (sql : @& String) : IO Unit

/-- Execute one or more SQL statements sequentially and return trimmed `|`-delimited
rows, rejecting any statement error before returning results. -/
@[extern "hydra_sqlite_query_lines"]
public opaque queryLines (conn : @& Connection) (sql : @& String) : IO String

/-- Execute a single parameterized SQL statement. -/
@[extern "hydra_sqlite_exec_params"]
public opaque execParams (conn : @& Connection) (sql : @& String)
    (params : @& Array Param) : IO Unit

/-- Execute a single parameterized SQL query and return trimmed `|`-delimited rows. -/
@[extern "hydra_sqlite_query_lines_params"]
public opaque queryLinesParams (conn : @& Connection) (sql : @& String)
    (params : @& Array Param) : IO String

/-- Execute a single parameterized SQL query and return null-preserving cell rows
(`none` for SQL `NULL`, lowercase hex for `BLOB`, text otherwise). -/
@[extern "hydra_sqlite_query_cells_params"]
public opaque queryCellsParams (conn : @& Connection) (sql : @& String)
    (params : @& Array Param) : IO (Array (Array (Option String)))

/-- Execute a single parameterized SQL statement across `rows` under one connection
lock, optionally bracketed by `beginSql` and `commitSql`. Returns trimmed
`|`-delimited result rows matching `queryLinesParams`, and rolls back if an
error occurs while a transaction is active. -/
@[extern "hydra_sqlite_exec_batch_params"]
public opaque execBatchParams (conn : @& Connection)
    (beginSql : @& String) (stmtSql : @& String)
    (rows : @& Array (Array Param)) (commitSql : @& String) : IO String

/-- Check whether the connection currently has an active uncommitted transaction. -/
@[extern "hydra_sqlite_in_transaction"]
public opaque inTransaction (conn : @& Connection) : IO Bool

/-- Check whether the native `sqlite3` connection is still open. -/
@[extern "hydra_sqlite_is_open"]
public opaque isOpen (conn : @& Connection) : IO Bool

/-- Drop any leftover temporary tables or views when the connection is in autocommit mode. -/
@[extern "hydra_sqlite_reset_temp"]
public opaque resetTemp (conn : @& Connection) : IO Unit

/-- Check whether this open connection still refers to the same inode as `path`. -/
@[extern "hydra_sqlite_same_file"]
public opaque sameFile (conn : @& Connection) (path : @& System.FilePath) : IO Bool

/-- Open a connection, pass it to `act`, and always close it on exit. -/
public def withConnection {α : Type} (path : System.FilePath)
    (act : Connection → IO α) (create : Bool := false) (readOnly : Bool := false)
    (busyMs : UInt32 := 5000) (foreignKeys : Bool := true)
    (requireDeleteMode : Bool := true) : IO α := do
  let conn ← openPath path create readOnly busyMs foreignKeys requireDeleteMode
  try
    act conn
  finally
    conn.close

/-- Run `act` with `PRAGMA query_only = ON;` enabled when `readOnly` is true,
restoring `PRAGMA query_only = OFF;` on exit. -/
public def withQueryOnly {α : Type} (conn : Connection) (readOnly : Bool)
    (act : IO α) : IO α := do
  if !readOnly then
    act
  else
    conn.exec "PRAGMA query_only = ON;"
    try
      act
    finally
      try
        conn.exec "PRAGMA query_only = OFF;"
      catch _ =>
        pure ()

/-- Run `act` inside a `BEGIN;` (when `readOnly`) or `BEGIN IMMEDIATE;` transaction.
Enforces `PRAGMA query_only = ON;` when `readOnly`, commits on normal return,
and rolls back any active transaction on exception. -/
public def withTransaction {α : Type} (conn : Connection)
    (act : Connection → IO α) (readOnly : Bool := false) : IO α :=
  conn.withQueryOnly readOnly do
    let beginSql := if readOnly then "BEGIN;" else "BEGIN IMMEDIATE;"
    conn.exec beginSql
    try
      let value ← act conn
      conn.exec "COMMIT;"
      return value
    catch err =>
      try
        if ← conn.inTransaction then
          conn.exec "ROLLBACK;"
      catch _ =>
        pure ()
      throw err

/-- Execute a SQL batch inside a transaction and verify `COMMIT` completes
before returning the collected rows. -/
public def queryLinesInTransaction (conn : Connection) (sql : String)
    (readOnly : Bool := false) : IO String :=
  conn.withTransaction (readOnly := readOnly) fun c => c.queryLines sql

end Connection

end Hydra.Sql.SQLiteFfi
