module

public import HydraSqlPostgresFfi.Connection
public import HydraSqlPostgres.Service
public import Std.Sync.Mutex

/-! Thread-safe, auto-reconnecting persistent `libpq` adapter matching
`Hydra.Sql.Postgres.Transaction`. Reconnects transparently when an idle
connection drops before `BEGIN`, and drops broken handles after mid-transaction
failures without retrying uncertain writes. -/

namespace Hydra.Sql.PostgresFfi

open Hydra.Sql.Postgres (Service ServiceTarget Transaction beginTransactionSql validateServiceTarget)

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

private def acquire (config : ClientConfig) : Std.AtomicT ClientState IO Connection := do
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
  let conn ← Connection.open config.serviceFile config.service config.connectTimeoutSec
  set { (← get) with conn := some conn }
  return conn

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
  validateServiceTarget serviceFile service
  let conn ← Connection.open serviceFile service connectTimeoutSec
  let mutex ← Std.Mutex.new { conn := some conn }
  return ⟨⟨serviceFile, service, connectTimeoutSec⟩, mutex⟩

/-- Open a persistent client from a deployment `ServiceTarget` (without requiring `psql`). -/
public def ofTarget (target : ServiceTarget) (connectTimeoutSec : UInt32 := 5) :
    IO PersistentClient :=
  «open» target.serviceFile target.service connectTimeoutSec

/-- Open a persistent client from a `Service` configuration (without spawning `psql`). -/
public def ofService (service : Service) (connectTimeoutSec : UInt32 := 5) :
    IO PersistentClient :=
  «open» service.serviceFile service.name connectTimeoutSec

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

/-- Read trusted SQL before the absolute `IO.monoMsNow` deadline using the
persistent connection and a transaction-local `statement_timeout`. -/
public def readUntil (client : PersistentClient) (deadline : Nat) (sql : String) :
    IO String := do
  let expired := IO.userError "PostgreSQL read deadline expired"
  let budget := deadline - (← IO.monoMsNow)
  if budget == 0 then throw expired
  let result ← client.readOnlyQuery sql #[] (timeoutMs := budget)
  if (← IO.monoMsNow) ≥ deadline then throw expired
  return result

end PersistentClient

/-- Create a persistent, auto-reconnecting `Hydra.Sql.Postgres.Transaction`
runner backed by `libpq` FFI. -/
public def persistentTransaction (serviceFile : System.FilePath) (service : String)
    (connectTimeoutSec : UInt32 := 5) : IO Transaction := do
  let client ← PersistentClient.open serviceFile service connectTimeoutSec
  return client.transaction

/-- Create a persistent `libpq` FFI `Transaction` directly from a deployment
`ServiceTarget` without spawning `psql`. -/
public def ServiceTarget.persistentTransaction (target : ServiceTarget)
    (connectTimeoutSec : UInt32 := 5) : IO Transaction := do
  let client ← PersistentClient.ofTarget target connectTimeoutSec
  return client.transaction

/-- Create a persistent `libpq` FFI `Transaction` from a `Service` configuration
without spawning `psql`. -/
public def Service.persistentTransaction (service : Service)
    (connectTimeoutSec : UInt32 := 5) : IO Transaction := do
  let client ← PersistentClient.ofService service connectTimeoutSec
  return client.transaction

end Hydra.Sql.PostgresFfi
