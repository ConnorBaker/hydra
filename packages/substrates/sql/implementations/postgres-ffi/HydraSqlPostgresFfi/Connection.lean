module

public import Init.System.IO

/-! Persistent libpq C FFI connection adapter.
Parses an explicit `pg_service.conf` directly and connects via
`PQconnectdbParams` for the named service with `connect_timeout=5`, without
mutating `PGSERVICEFILE` or logging credentials or service file contents. -/

namespace Hydra.Sql.PostgresFfi

private opaque ConnectionImpl.Pointed : NonemptyType.{0}

/-- Persistent native `PGconn` owned by the C bridge. -/
public def Connection : Type := ConnectionImpl.Pointed.type

public instance : Nonempty Connection := ConnectionImpl.Pointed.property

/-- Validate an explicit libpq service file path and simple service name
without reading credentials. -/
public def validateService (serviceFile : System.FilePath) (service : String) : IO Unit := do
  unless serviceFile.isAbsolute do
    throw (IO.userError "managed PostgreSQL requires an absolute service file path")
  unless !service.isEmpty &&
      service.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') do
    throw (IO.userError "managed PostgreSQL requires a simple libpq service name")

/-- Reject a group- or world-accessible `pg_service.conf` only when the
selected `[service]` section embeds an inline `password` entry. Missing or
unreadable files are left to the subsequent connection step. -/
@[extern "hydra_pg_check_service_permissions"]
public opaque checkServicePermissions (serviceFile : @& System.FilePath) (service : @& String) :
    IO Unit

@[extern "hydra_pg_open"]
private opaque openRaw (serviceFile : @& System.FilePath) (service : @& String)
    (connectTimeoutSec : UInt32) : IO Connection

@[extern "hydra_pg_open_timeout"]
private opaque openTimeoutRaw (serviceFile : @& System.FilePath) (service : @& String)
    (timeoutMs : UInt32) : IO Connection

namespace Connection

/-- Open a persistent `libpq` connection by parsing `serviceFile` for `service`
and passing `PQconnectdbParams` with `connect_timeout` (default 5 seconds). -/
public def «open» (serviceFile : System.FilePath) (service : String)
    (connectTimeoutSec : UInt32 := 5) : IO Connection := do
  validateService serviceFile service
  openRaw serviceFile service connectTimeoutSec

/-- Open a persistent `libpq` connection with a monotonic non-blocking connect
and startup-handshake deadline in milliseconds (`PQconnectStartParams` + `PQconnectPoll`). -/
public def openTimeout (serviceFile : System.FilePath) (service : String)
    (timeoutMs : UInt32) : IO Connection := do
  validateService serviceFile service
  openTimeoutRaw serviceFile service timeoutMs

/-- Close the native `PGconn` idempotently. -/
@[extern "hydra_pg_close"]
public opaque close (conn : @& Connection) : IO Unit

/-- Execute trusted SQL via `PQsendQuery` (supporting multi-statement batches),
rejecting errors and unexpected warnings. -/
@[extern "hydra_pg_exec"]
public opaque exec (conn : @& Connection) (sql : @& String) : IO Unit

/-- Execute trusted SQL via `PQsendQuery` (supporting multi-statement batches)
and return trimmed `|`-delimited rows. -/
@[extern "hydra_pg_query_lines"]
public opaque queryLines (conn : @& Connection) (sql : @& String) : IO String

/-- Execute trusted SQL via non-blocking `libpq` I/O bounded by a monotonic
client-side deadline in milliseconds. Closes the underlying connection on
timeout, error, warning, or non-idle exit state. -/
@[extern "hydra_pg_query_lines_timeout"]
public opaque queryLinesTimeout (conn : @& Connection) (sql : @& String)
    (timeoutMs : UInt32) : IO String

/-- Execute a single parameterized SQL statement via `PQexecParams`. -/
@[extern "hydra_pg_exec_params"]
public opaque execParams (conn : @& Connection) (sql : @& String)
    (params : @& Array (Option String)) : IO Unit

/-- Execute a single parameterized SQL query via `PQexecParams` and return
trimmed `|`-delimited rows. -/
@[extern "hydra_pg_query_lines_params"]
public opaque queryLinesParams (conn : @& Connection) (sql : @& String)
    (params : @& Array (Option String)) : IO String

/-- Check whether the connection currently has an active or aborted transaction. -/
@[extern "hydra_pg_in_transaction"]
public opaque inTransaction (conn : @& Connection) : IO Bool

/-- Check whether the native `PGconn` is open and in `CONNECTION_OK` status. -/
@[extern "hydra_pg_is_ok"]
public opaque isOk (conn : @& Connection) : IO Bool

/-- Open a connection, pass it to `act`, and always close it on exit. -/
public def withConnection {α : Type} (serviceFile : System.FilePath) (service : String)
    (act : Connection → IO α) (connectTimeoutSec : UInt32 := 5) : IO α := do
  let conn ← «open» serviceFile service connectTimeoutSec
  try
    act conn
  finally
    conn.close

/-- Run `act` inside a `READ COMMITTED` (or `REPEATABLE READ` when `repeatableRead`)
transaction with `search_path = pg_catalog, pg_temp`, `synchronous_commit = on`,
and `client_min_messages = warning`. Commits on normal return and issues `ROLLBACK`
on exception when a transaction is active. -/
public def withTransaction {α : Type} (conn : Connection)
    (act : Connection → IO α) (readOnly : Bool := false)
    (repeatableRead : Bool := false) : IO α := do
  let level := if repeatableRead then "REPEATABLE READ" else "READ COMMITTED"
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  try
    conn.exec s!"SET client_min_messages = warning; BEGIN ISOLATION LEVEL {level} {access}; SET LOCAL search_path = pg_catalog, pg_temp; SET LOCAL synchronous_commit = on;"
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

/-- Execute trusted adapter SQL in one PostgreSQL transaction matching
`Hydra.Sql.Postgres.transactionOn` semantics. -/
public def transaction (conn : Connection) (statement : String)
    (readOnly : Bool := false) (repeatableRead : Bool := false) : IO String :=
  conn.withTransaction (readOnly := readOnly) (repeatableRead := repeatableRead) fun c =>
    c.queryLines statement

/-- Execute a single parameterized SQL query inside a PostgreSQL transaction. -/
public def transactionParams (conn : Connection) (sql : String)
    (params : Array (Option String)) (readOnly : Bool := false)
    (repeatableRead : Bool := false) : IO String :=
  conn.withTransaction (readOnly := readOnly) (repeatableRead := repeatableRead) fun c =>
    c.queryLinesParams sql params

/-- Execute a parameterized read-only query inside a `READ ONLY` transaction with
an optional local `statement_timeout` (in milliseconds). -/
public def readOnlyQuery (conn : Connection) (sql : String)
    (params : Array (Option String) := #[]) (timeoutMs : Nat := 0) : IO String :=
  conn.withTransaction (readOnly := true) fun c => do
    if timeoutMs > 0 then
      c.exec s!"SET LOCAL statement_timeout = {min timeoutMs 2147483647};"
    if params.isEmpty then
      c.queryLines sql
    else
      c.queryLinesParams sql params

end Connection

end Hydra.Sql.PostgresFfi
