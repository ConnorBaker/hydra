module

public import HydraSqlPostgresFfi.Connection
public import Std.Sync.Mutex

/-! Thread-safe, auto-reconnecting persistent `libpq` adapter matching
`Hydra.Sql.Postgres.Transaction`. Reconnects transparently when an idle
connection drops before `BEGIN`, and drops broken handles after mid-transaction
failures without retrying uncertain writes. -/

namespace Hydra.Sql.PostgresFfi

/-- Standard durability and search-path prelude for a PostgreSQL transaction. -/
public def beginTransactionSql (readOnly : Bool) (repeatableRead : Bool := false) : String :=
  let level := if repeatableRead then "REPEATABLE READ" else "READ COMMITTED"
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  s!"SET client_min_messages = warning; BEGIN ISOLATION LEVEL {level} {access}; SET LOCAL search_path = pg_catalog, pg_temp; SET LOCAL synchronous_commit = on;"

/-- Execute trusted adapter SQL in one PostgreSQL transaction. The boolean
requests a read-only transaction. -/
public abbrev Transaction := String → Bool → IO String

/-- Configuration for a persistent reconnecting PostgreSQL FFI client. -/
public structure ClientConfig where
  /-- Absolute path to the protected libpq service file. -/
  serviceFile : System.FilePath
  /-- Simple service name inside `serviceFile`. -/
  service : String
  /-- Connection timeout in seconds. -/
  connectTimeoutSec : UInt32 := 5

private structure ClientState where
  conn : Option Connection := none
  closed : Bool := false

/-- Thread-safe, auto-reconnecting persistent `libpq` client.
Serializes transactions on one `PGconn`, drops broken or dirty handles on
failure so the next operation reconnects, and never retries post-`BEGIN`
failures whose commit outcome could be uncertain. -/
public structure PersistentClient where
  private mk ::
  config : ClientConfig
  private state : Std.Mutex ClientState

namespace PersistentClient

private def dropSlot (st : ClientState) : IO ClientState := do
  if let some conn := st.conn then
    try conn.close catch _ => pure ()
  return { st with conn := none }

private def acquireWithTimeout (config : ClientConfig) (timeoutSec : UInt32) :
    Std.AtomicT ClientState IO Connection := do
  let st ← get
  if st.closed then
    throw (IO.userError "PostgreSQL persistent client is closed")
  if let some conn := st.conn then
    let healthy ← try
      pure ((← conn.isOk) && !(← conn.inTransaction))
    catch _ =>
      pure false
    if healthy then
      return conn
    set (← dropSlot st)
  let conn ← Connection.open config.serviceFile config.service timeoutSec
  set { (← get) with conn := some conn }
  return conn

private def acquireWithDeadlineMs (config : ClientConfig) (timeoutMs : UInt32) :
    Std.AtomicT ClientState IO Connection := do
  let st ← get
  if st.closed then
    throw (IO.userError "PostgreSQL persistent client is closed")
  if let some conn := st.conn then
    let healthy ← try
      pure ((← conn.isOk) && !(← conn.inTransaction))
    catch _ =>
      pure false
    if healthy then
      return conn
    set (← dropSlot st)
  let conn ← Connection.openTimeout config.serviceFile config.service timeoutMs
  set { (← get) with conn := some conn }
  return conn

private def acquire (config : ClientConfig) : Std.AtomicT ClientState IO Connection :=
  acquireWithTimeout config config.connectTimeoutSec

private def cleanupBroken (conn : Connection) : Std.AtomicT ClientState IO Unit := do
  let healthy ← try
    pure ((← conn.isOk) && !(← conn.inTransaction))
  catch _ =>
    pure false
  unless healthy do
    try conn.close catch _ => pure ()
    modify fun st => { st with conn := none }

/-- Validate configuration and open a persistent reconnecting PostgreSQL client. -/
public def «open» (serviceFile : System.FilePath) (service : String)
    (connectTimeoutSec : UInt32 := 5) : IO PersistentClient := do
  validateService serviceFile service
  let conn ← Connection.open serviceFile service connectTimeoutSec
  let mutex ← Std.Mutex.new { conn := some conn }
  return ⟨⟨serviceFile, service, connectTimeoutSec⟩, mutex⟩

/-- Validate configuration and create a persistent client that connects lazily
on first use (so pooled read-only deadlines do not eagerly open unused slots). -/
public def openLazy (serviceFile : System.FilePath) (service : String)
    (connectTimeoutSec : UInt32 := 5) : IO PersistentClient := do
  validateService serviceFile service
  let mutex ← Std.Mutex.new { conn := none }
  return ⟨⟨serviceFile, service, connectTimeoutSec⟩, mutex⟩

/-- Close any underlying native `PGconn` and prevent further operations. Idempotent. -/
public def close (client : PersistentClient) : IO Unit :=
  client.state.atomically do
    let st ← dropSlot (← get)
    set { st with closed := true }

/-- Check whether the cached native `PGconn` is currently open and healthy. -/
public def isConnected (client : PersistentClient) : IO Bool :=
  client.state.atomically do
    let st ← get
    if st.closed then return false
    let some conn := st.conn | return false
    try conn.isOk catch _ => pure false

/-- Open a persistent client, run `act`, and always close the client on exit. -/
public def withClient {α : Type} (serviceFile : System.FilePath) (service : String)
    (act : PersistentClient → IO α) (connectTimeoutSec : UInt32 := 5) : IO α := do
  let client ← «open» serviceFile service connectTimeoutSec
  try
    act client
  finally
    client.close

/-- Run `act` inside a serialized PostgreSQL transaction, reconnecting once if an
idle cached connection fails before `BEGIN` starts. Once `BEGIN` succeeds, any
error rolls back if possible, drops broken connections, and rethrows without retry. -/
public def withTransaction {α : Type} (client : PersistentClient)
    (act : Connection → IO α) (readOnly : Bool := false)
    (repeatableRead : Bool := false) : IO α :=
  client.state.atomically do
    let beginSql := beginTransactionSql readOnly repeatableRead
    let mut conn ← acquire client.config
    try
      conn.exec beginSql
    catch _ =>
      set (← dropSlot (← get))
      conn ← acquire client.config
      try
        conn.exec beginSql
      catch err =>
        set (← dropSlot (← get))
        throw err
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
      cleanupBroken conn
      throw err

/-- View this persistent client as a `Hydra.Sql.Postgres.Transaction` runner. -/
public def transaction (client : PersistentClient) : Transaction :=
  fun statement readOnly =>
    client.withTransaction (readOnly := readOnly) fun c => c.queryLines statement

/-- Execute a single parameterized SQL query inside a serialized persistent transaction. -/
public def transactionParams (client : PersistentClient) (sql : String)
    (params : Array (Option String)) (readOnly : Bool := false)
    (repeatableRead : Bool := false) : IO String :=
  client.withTransaction (readOnly := readOnly) (repeatableRead := repeatableRead) fun c =>
    c.queryLinesParams sql params

/-- Execute multiple typed prepared-statement queries inside one serialized
persistent transaction using the connection's 64-slot LRU prepared statement
cache. Each query returns one `Array String` entry per result row. -/
public def transactionPrepared {α : Type} (client : PersistentClient)
    (run : (String → Array Param → IO (Array String)) → IO α)
    (readOnly : Bool := false) (repeatableRead : Bool := false) : IO α :=
  client.withTransaction (readOnly := readOnly) (repeatableRead := repeatableRead) fun c =>
    run (fun sql params => c.queryRowsPrepared sql params)

/-- Execute a parameterized `READ ONLY` query with an optional local `statement_timeout`. -/
public def readOnlyQuery (client : PersistentClient) (sql : String)
    (params : Array (Option String) := #[]) (timeoutMs : Nat := 0) : IO String :=
  client.withTransaction (readOnly := true) fun c => do
    if timeoutMs > 0 then
      c.exec s!"SET LOCAL statement_timeout = {min timeoutMs 2147483647};"
    if params.isEmpty then
      c.queryLines sql
    else
      c.queryLinesParams sql params

/-- Read trusted SQL before the absolute `IO.monoMsNow` deadline using a single
pipelined read-only transaction with both server-side `statement_timeout` and
client-side non-blocking monotonic polling. On timeout or aborted/broken state,
the underlying connection is dropped immediately without retrying the read. -/
public def readUntil (client : PersistentClient) (deadline : Nat) (sql : String) :
    IO String := do
  let expired := IO.userError "PostgreSQL read deadline expired"
  let now ← IO.monoMsNow
  if now ≥ deadline then throw expired
  let attempt : IO String := client.state.atomically do
    let now2 ← (IO.monoMsNow : IO Nat)
    if now2 ≥ deadline then throw expired
    let rem2 := deadline - now2
    let connTimeoutMs := (max 1 (min rem2 2147483647)).toUInt32
    let mut conn ← acquireWithDeadlineMs client.config connTimeoutMs
    let now3 ← (IO.monoMsNow : IO Nat)
    if now3 ≥ deadline then throw expired
    let budget := deadline - now3
    let fullSql :=
      s!"{beginTransactionSql true false}\nSET LOCAL statement_timeout = {min budget 2147483647};\n{sql};\nCOMMIT;"
    let timeoutMs := (min (budget + 1) 2147483647).toUInt32
    match ← (conn.queryLinesTimeout fullSql timeoutMs).toBaseIO with
    | .ok value =>
      cleanupBroken conn
      return value
    | .error err =>
      -- If a cached idle socket died before PQsendQuery could transmit, retry once
      -- on a fresh connection when time remains.
      if err.toString == "PostgreSQL query send failed" then
        set (← dropSlot (← get))
        let now4 ← (IO.monoMsNow : IO Nat)
        if now4 ≥ deadline then throw expired
        let rem4 := deadline - now4
        let connTimeoutMs2 := (max 1 (min rem4 2147483647)).toUInt32
        conn ← acquireWithDeadlineMs client.config connTimeoutMs2
        let now5 ← (IO.monoMsNow : IO Nat)
        if now5 ≥ deadline then throw expired
        let budget2 := deadline - now5
        let fullSql2 :=
          s!"{beginTransactionSql true false}\nSET LOCAL statement_timeout = {min budget2 2147483647};\n{sql};\nCOMMIT;"
        let timeoutMs2 := (min (budget2 + 1) 2147483647).toUInt32
        try
          let value ← conn.queryLinesTimeout fullSql2 timeoutMs2
          cleanupBroken conn
          return value
        catch err2 =>
          cleanupBroken conn
          throw err2
      else
        cleanupBroken conn
        throw err
  match ← attempt.toBaseIO with
  | .ok result =>
    if (← IO.monoMsNow) ≥ deadline then throw expired
    return result
  | .error err =>
    let msg := err.toString
    if msg.contains "deadline expired" || msg.contains "statement timeout" then
      while (← IO.monoMsNow) < deadline do
        IO.sleep 1
      throw expired
    throw err

end PersistentClient

/-- Create a persistent, auto-reconnecting `Transaction` runner backed by `libpq` FFI. -/
public def persistentTransaction (serviceFile : System.FilePath) (service : String)
    (connectTimeoutSec : UInt32 := 5) : IO Transaction := do
  let client ← PersistentClient.open serviceFile service connectTimeoutSec
  return client.transaction

end Hydra.Sql.PostgresFfi
