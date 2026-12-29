module

import HydraFoundationIo.Time
public import HydraSqlApi.SlotTracker
public import HydraSqlPostgresFfi.Connection

/-! Thread-safe, auto-reconnecting persistent `libpq` adapter matching
`Hydra.Sql.Postgres.Transaction`. Reconnects transparently when an idle
connection drops before `BEGIN`, and drops broken handles after mid-transaction
failures without retrying uncertain writes. -/

namespace Hydra.Sql.PostgresFfi

/-- Configuration for a persistent reconnecting PostgreSQL FFI client. -/
public structure ClientConfig where
  /-- Absolute path to the protected libpq service file. -/
  serviceFile : System.FilePath
  /-- Simple service name inside `serviceFile`. -/
  service : String
  /-- Connection timeout in seconds. -/
  connectTimeoutSec : UInt32 := 5

/-- Thread-safe, auto-reconnecting persistent `libpq` client.
Serializes transactions on one `PGconn`, drops broken or dirty handles on
failure so the next operation reconnects, and never retries post-`BEGIN`
failures whose commit outcome could be uncertain. -/
public structure PersistentClient where
  private mk ::
  config : ClientConfig
  private state : Std.Mutex (SlotState Connection)

namespace PersistentClient

private def isHealthy (conn : Connection) : IO Bool :=
  try
    pure ((← conn.isOk) && !(← conn.inTransaction))
  catch _ =>
    pure false

private def dropSlot : Std.AtomicT (SlotState Connection) IO Unit := do
  set (← (← get).drop Connection.close)

private def acquire (config : ClientConfig) (deadlineMs? : Option UInt32 := none) :
    Std.AtomicT (SlotState Connection) IO Connection :=
  SlotState.acquire "PostgreSQL" (·.close) isHealthy <|
    match deadlineMs? with
    | none => Connection.open config.serviceFile config.service config.connectTimeoutSec
    | some ms => Connection.openTimeout config.serviceFile config.service ms

private def cleanupBroken : Connection → Std.AtomicT (SlotState Connection) IO Unit :=
  SlotState.cleanup (·.close) isHealthy

/-- Validate the target up front, but defer connecting pooled slots so that
read deadlines also cover the initial connection. -/
public def «open» (config : ClientConfig) (eager : Bool := true) : IO PersistentClient := do
  let conn ← if eager then
    some <$> Connection.open config.serviceFile config.service config.connectTimeoutSec
  else do
    validateService config.serviceFile config.service
    pure none
  return ⟨config, ← Std.Mutex.new { conn }⟩

/-- Close any underlying native `PGconn` and prevent further operations. Idempotent. -/
public def close (client : PersistentClient) : IO Unit :=
  SlotState.close (·.close) client.state

/-- Open a persistent client, run `act`, and always close the client on exit. -/
public def withClient {α : Type} (serviceFile : System.FilePath) (service : String)
    (act : PersistentClient → IO α) (connectTimeoutSec : UInt32 := 5) : IO α :=
  withHandle («open» ⟨serviceFile, service, connectTimeoutSec⟩) (·.close) act

/-- Only a failed `BEGIN` gets a second chance. An acquisition error on
*either* attempt propagates directly. Discard each failed handle. -/
private def beginWithReconnect (config : ClientConfig) (sql : String) :
    Std.AtomicT (SlotState Connection) IO Connection := do
  let conn ← acquire config
  try
    conn.exec sql
    return conn
  catch _ =>
    dropSlot
    let fresh ← acquire config
    try
      fresh.exec sql
      return fresh
    catch err =>
      dropSlot
      throw err

/-- Serialize through commit, checking the handle after any failed body or commit. -/
public def withTransaction {α : Type} (client : PersistentClient)
    (act : Connection → IO α) (readOnly : Bool := false)
    (repeatableRead : Bool := false) : IO α :=
  let beginTx := beginWithReconnect client.config (beginTransactionSql readOnly repeatableRead)
  SlotState.run client.state beginTx cleanupBroken fun conn =>
    commitOnSuccess conn.commit (conn.exec "ROLLBACK;") conn.inTransaction (act conn)

/-- Execute multiple typed prepared-statement queries inside one serialized
persistent transaction using the connection's 64-slot LRU prepared statement
cache. Each query returns one `Array String` entry per result row. -/
public def transactionPrepared {α : Type} (client : PersistentClient)
    (run : (String → Array Param → IO (Array String)) → IO α)
    (readOnly : Bool := false) (repeatableRead : Bool := false) : IO α :=
  client.withTransaction (readOnly := readOnly) (repeatableRead := repeatableRead) fun c =>
    run c.queryRowsPrepared

/-- Execute a parameterized `READ ONLY` query with an optional local `statement_timeout`. -/
public def readOnlyQuery (client : PersistentClient) (sql : String)
    (params : Array (Option String) := #[]) (timeoutMs : Nat := 0) : IO String :=
  client.withTransaction (readOnly := true) (·.queryWithBudget sql params timeoutMs)

private def runReadAttempt (config : ClientConfig) (deadline : Nat)
    (sql : String) (expired : IO.Error) :
    Std.AtomicT (SlotState Connection) IO (Connection × Except IO.Error String) := do
  let rem ← Hydra.Time.remainingMs deadline expired
  let conn ← acquire config (some (Hydra.Time.clampPollMs rem))
  let budget ← Hydra.Time.remainingMs deadline expired
  let fullSql :=
    s!"{beginTransactionSql true false}\nSET LOCAL statement_timeout = {min budget 2147483647};\n{sql};\nCOMMIT;"
  let result ← (conn.queryLinesTimeout fullSql (Hydra.Time.clampPollMs (budget + 1))).toBaseIO
  return (conn, result)

/-- Read trusted SQL before the absolute `IO.monoMsNow` deadline using a single
pipelined read-only transaction with both server-side `statement_timeout` and
client-side non-blocking monotonic polling. On timeout or aborted/broken state,
the underlying connection is dropped immediately without retrying the read. -/
public def readUntil (client : PersistentClient) (deadline : Nat) (sql : String) :
    IO String := do
  let expired := IO.userError "PostgreSQL read deadline expired"
  discard <| Hydra.Time.remainingMs deadline expired
  let attempt : IO String := client.state.atomically do
    let (conn, res) ← runReadAttempt client.config deadline sql expired
    match res with
    | .ok value =>
      cleanupBroken conn
      return value
    | .error err =>
      -- If a cached idle socket died before PQsendQuery could transmit, retry once
      -- on a fresh connection when time remains.
      if err.toString == "PostgreSQL query send failed" then
        dropSlot
        let (conn2, res2) ← runReadAttempt client.config deadline sql expired
        cleanupBroken conn2
        IO.ofExcept res2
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

end Hydra.Sql.PostgresFfi
