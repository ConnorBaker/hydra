module

public import Init.System.IO
public import HydraSqlApi.Batch

/-! Persistent libpq C FFI connection adapter.
Parses an explicit `pg_service.conf` directly and connects via
`PQconnectdbParams` for the named service with `connect_timeout=5`, without
mutating `PGSERVICEFILE` or logging credentials or service file contents. -/

namespace Hydra.Sql.PostgresFfi

private opaque ConnectionImpl.Pointed : NonemptyType.{0}

/-- Persistent native `PGconn` owned by the C bridge. -/
public def Connection : Type := ConnectionImpl.Pointed.type

public instance : Nonempty Connection := ConnectionImpl.Pointed.property

/-- Typed PostgreSQL bind parameter supporting binary wire encodings with zero
hex escaping and exact arbitrary-precision `numeric[]` transmission. -/
public inductive Param where
  | null (oid : UInt32 := 0)
  | text (value : String)                 -- OID 25, format 0
  | int8 (value : Int64)                  -- OID 20, format 1 (8-byte big-endian)
  | bytea (value : ByteArray)             -- OID 17, format 1 (raw bytes, zero hex)
  | textArray (values : Array String)     -- OID 1009, format 1 (PG 1-D binary array)
  | numericArray (values : Array String)  -- OID 1231, format 0 ({v1,v2,...} validated decimal)
  | byteaArray (values : Array ByteArray) -- OID 1001, format 1 (PG 1-D binary array)

private def pushBe32 (ba : ByteArray) (v : UInt32) : ByteArray :=
  ba.push ((v >>> 24).toUInt8)
    |>.push (((v >>> 16) &&& 0xff).toUInt8)
    |>.push (((v >>> 8) &&& 0xff).toUInt8)
    |>.push ((v &&& 0xff).toUInt8)

private def pushBe64 (ba : ByteArray) (v : UInt64) : ByteArray :=
  ba.push ((v >>> 56).toUInt8)
    |>.push (((v >>> 48) &&& 0xff).toUInt8)
    |>.push (((v >>> 40) &&& 0xff).toUInt8)
    |>.push (((v >>> 32) &&& 0xff).toUInt8)
    |>.push (((v >>> 24) &&& 0xff).toUInt8)
    |>.push (((v >>> 16) &&& 0xff).toUInt8)
    |>.push (((v >>> 8) &&& 0xff).toUInt8)
    |>.push ((v &&& 0xff).toUInt8)

private def hasNulByte (ba : ByteArray) : Bool := Id.run do
  for i in [:ba.size] do
    if ba.get! i == 0 then
      return true
  return false

private def isAsciiDigit (c : Char) : Bool :=
  c >= '0' && c <= '9'

private def scanDecimalFrac : List Char → Bool → Bool
  | [], sawDigit => sawDigit
  | c :: tail, _ => if isAsciiDigit c then scanDecimalFrac tail true else false

private def scanDecimalInt : List Char → Bool → Bool
  | [], sawDigit => sawDigit
  | '.' :: tail, sawDigit => sawDigit && scanDecimalFrac tail false
  | c :: tail, _ => if isAsciiDigit c then scanDecimalInt tail true else false

private def isValidDecimalNumeric (s : String) : Bool :=
  match s.toList with
  | '-' :: tail => scanDecimalInt tail false
  | other => scanDecimalInt other false

private def encodeBinaryArray (elemOid : UInt32) (elems : Array ByteArray) : IO ByteArray := do
  if elems.size > 0x7fffffff then
    throw (IO.userError "PostgreSQL array parameter exceeds maximum element count")
  let mut total : Nat := 20
  for elem in elems do
    if elem.size > 0x7fffffff then
      throw (IO.userError "PostgreSQL array element exceeds maximum byte length")
    total := total + 4 + elem.size
  let mut ba := ByteArray.emptyWithCapacity total
  ba := pushBe32 ba 1         -- ndim = 1
  ba := pushBe32 ba 0         -- flags / hasnull = 0
  ba := pushBe32 ba elemOid   -- element OID
  ba := pushBe32 ba elems.size.toUInt32 -- dim[0] = N
  ba := pushBe32 ba 1         -- lbound[0] = 1
  for elem in elems do
    ba := pushBe32 ba elem.size.toUInt32
    ba := ba ++ elem
  return ba

private def encodeParams (params : Array Param) :
    IO (ByteArray × ByteArray × Array (Option ByteArray)) := do
  let mut oids := ByteArray.emptyWithCapacity (params.size * 4)
  let mut formats := ByteArray.emptyWithCapacity params.size
  let mut values := Array.mkEmpty params.size
  for p in params do
    match p with
    | .null oid =>
      oids := pushBe32 oids oid
      formats := formats.push 0
      values := values.push none
    | .text v =>
      let bytes := v.toUTF8
      if hasNulByte bytes then
        throw (IO.userError "PostgreSQL text parameter contains embedded NUL byte")
      oids := pushBe32 oids 25
      formats := formats.push 0
      values := values.push (some bytes)
    | .int8 v =>
      oids := pushBe32 oids 20
      formats := formats.push 1
      values := values.push (some (pushBe64 (ByteArray.emptyWithCapacity 8) v.toUInt64))
    | .bytea v =>
      oids := pushBe32 oids 17
      formats := formats.push 1
      values := values.push (some v)
    | .textArray vs =>
      let mut encoded := Array.mkEmpty vs.size
      for v in vs do
        let bytes := v.toUTF8
        if hasNulByte bytes then
          throw (IO.userError "PostgreSQL text[] element contains embedded NUL byte")
        encoded := encoded.push bytes
      let arrBytes ← encodeBinaryArray 25 encoded
      oids := pushBe32 oids 1009
      formats := formats.push 1
      values := values.push (some arrBytes)
    | .numericArray vs =>
      for v in vs do
        unless isValidDecimalNumeric v do
          throw (IO.userError "PostgreSQL numeric[] element must be a valid decimal literal")
      let literal := "{" ++ String.intercalate "," vs.toList ++ "}"
      oids := pushBe32 oids 1231
      formats := formats.push 0
      values := values.push (some literal.toUTF8)
    | .byteaArray vs =>
      let arrBytes ← encodeBinaryArray 17 vs
      oids := pushBe32 oids 1001
      formats := formats.push 1
      values := values.push (some arrBytes)
  return (oids, formats, values)

/-- Check whether `service` is a non-empty simple libpq service name
containing only alphanumerics, `_`, or `-`. -/
public def isValidServiceName (service : String) : Bool :=
  !service.isEmpty && service.toList.all (fun c => c.isAlphanum || c == '_' || c == '-')

/-- Validate a simple libpq service name without reading credentials. -/
public def validateServiceName (service : String) : IO Unit := do
  unless isValidServiceName service do
    throw (IO.userError "managed PostgreSQL requires a simple libpq service name")

/-- Validate an explicit libpq service file path and simple service name
without reading credentials. -/
public def validateService (serviceFile : System.FilePath) (service : String) : IO Unit := do
  unless serviceFile.isAbsolute do
    throw (IO.userError "managed PostgreSQL requires an absolute service file path")
  validateServiceName service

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
and startup-handshake deadline in milliseconds (`PQconnectStart` + `PQconnectPoll`).
Note: `PQconnectStart` performs synchronous `getaddrinfo` DNS resolution when
`host` is a hostname rather than an IP literal (`hostaddr`). -/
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

@[extern "hydra_pg_query_lines_binary"]
private opaque queryLinesBinaryRaw (conn : @& Connection) (sql : @& String)
    (oids : @& ByteArray) (formats : @& ByteArray)
    (values : @& Array (Option ByteArray)) : IO String

@[extern "hydra_pg_query_lines_prepared"]
private opaque queryLinesPreparedRaw (conn : @& Connection) (sql : @& String)
    (oids : @& ByteArray) (formats : @& ByteArray)
    (values : @& Array (Option ByteArray)) : IO String

@[extern "hydra_pg_query_rows_prepared"]
private opaque queryRowsPreparedRaw (conn : @& Connection) (sql : @& String)
    (oids : @& ByteArray) (formats : @& ByteArray)
    (values : @& Array (Option ByteArray)) : IO (Array String)

@[extern "hydra_pg_query_cells_prepared"]
private opaque queryCellsPreparedRaw (conn : @& Connection) (sql : @& String)
    (oids : @& ByteArray) (formats : @& ByteArray)
    (values : @& Array (Option ByteArray)) : IO (Array (Array (Option String)))

/-- Execute a single parameterized SQL query via uncached `PQexecParams` with
typed binary/text parameter encoding and return trimmed `|`-delimited rows. -/
public def queryLinesBinary (conn : Connection) (sql : String)
    (params : Array Param) : IO String := do
  let (oids, formats, values) ← encodeParams params
  queryLinesBinaryRaw conn sql oids formats values

/-- Execute a single parameterized SQL query via the per-connection 64-slot LRU
prepared statement cache (`PQprepare` + `PQexecPrepared`) with typed
binary/text parameter encoding and return trimmed `|`-delimited rows. -/
public def queryLinesPrepared (conn : Connection) (sql : String)
    (params : Array Param) : IO String := do
  let (oids, formats, values) ← encodeParams params
  queryLinesPreparedRaw conn sql oids formats values

/-- Execute a single parameterized SQL query via the per-connection 64-slot LRU
prepared statement cache (`PQprepare` + `PQexecPrepared`) and return one
`Array String` entry per result row (`#[]` for zero rows). -/
public def queryRowsPrepared (conn : Connection) (sql : String)
    (params : Array Param) : IO (Array String) := do
  let (oids, formats, values) ← encodeParams params
  queryRowsPreparedRaw conn sql oids formats values

/-- Execute a single parameterized SQL query via the per-connection 64-slot LRU
prepared statement cache and return null-preserving cell arrays (`none` for SQL `NULL`). -/
public def queryCellsPrepared (conn : Connection) (sql : String)
    (params : Array Param) : IO (Array (Array (Option String))) := do
  let (oids, formats, values) ← encodeParams params
  queryCellsPreparedRaw conn sql oids formats values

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

/-- Supply a capability-typed read-only transaction handle for `conn`. -/
public def readTx (conn : Connection) : Hydra.Sql.ReadOnlyTx :=
  Hydra.Sql.Transaction.toReadOnly (fun sql ro => conn.transaction sql ro)

/-- Supply a capability-typed read-write transaction handle for `conn`. -/
public def writeTx (conn : Connection) : Hydra.Sql.WriteTx :=
  Hydra.Sql.Transaction.toWrite (fun sql ro => conn.transaction sql ro)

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
