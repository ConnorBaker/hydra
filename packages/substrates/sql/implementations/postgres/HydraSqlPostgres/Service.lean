module

public import HydraSqlApi.Session
public import HydraSqlPostgres.Transaction
public import HydraSqlPostgresFfi.Pool
public import Lean.Data.Json.FromToJson.Basic

/-! Explicit libpq service configuration for fixed PostgreSQL transactions. -/

namespace Hydra.Sql.Postgres

open Lean (FromJson ToJson)

/-- One fixed libpq service. The service file supplies the endpoint, database,
role, and transport settings. -/
public structure Service where
  /-- Absolute path to the packaged PostgreSQL client. -/
  psql : System.FilePath
  /-- Absolute path to the libpq service file. -/
  serviceFile : System.FilePath
  /-- A simple service name in the specified file. -/
  name : String
  deriving BEq, DecidableEq, FromJson, ToJson

/-- The libpq service reference supplied by a deployment configuration. -/
public structure ServiceTarget where
  /-- The name of one fixed writer's configured service. -/
  service : String
  /-- An absolute path to the libpq service file. -/
  serviceFile : System.FilePath
  deriving BEq, DecidableEq, FromJson, ToJson

/-- Bind the deployment's packaged client to this service reference. -/
public def ServiceTarget.connection (target : ServiceTarget) (psql : System.FilePath) : Service :=
  ⟨psql, target.serviceFile, target.service⟩

/-- Check whether `service` is a non-empty simple libpq service name. -/
public def isValidServiceName (service : String) : Bool :=
  Hydra.Sql.PostgresFfi.isValidServiceName service

/-- Validate a simple libpq service name without reading credentials. -/
public def validateServiceName (service : String) : IO Unit :=
  Hydra.Sql.PostgresFfi.validateServiceName service

/-- Validate an explicit libpq service file path and simple service name
without reading credentials. -/
public def validateServiceTarget (serviceFile : System.FilePath) (service : String) : IO Unit :=
  Hydra.Sql.PostgresFfi.validateService serviceFile service

/-- Whether a configured PostgreSQL client should use the persistent in-process
`libpq` C-FFI connection pool. Custom wrapper scripts (e.g., fault-injection
proxies) and `HYDRA_SQL_DISABLE_FFI` transparently fall back to spawning `psql`. -/
public def useFfiClient (psql : System.FilePath) : IO Bool := do
  unless psql.fileName == some "psql" do
    return false
  return (← IO.getEnv "HYDRA_SQL_DISABLE_FFI").isNone

/-- Execute trusted adapter SQL via the persistent `libpq` connection pool for
`(serviceFile, service)`. -/
public def pooledTransaction (serviceFile : System.FilePath) (service : String)
    (repeatableReadOnReadOnly : Bool := false) : Postgres.Transaction :=
  Hydra.Sql.PostgresFfi.Pool.pooledTransaction serviceFile service repeatableReadOnReadOnly

/-- Validate the service reference without logging credentials. -/
public def Service.validate (service : Service) : IO Unit := do
  unless service.psql.isAbsolute do
    throw (IO.userError "managed PostgreSQL requires an absolute psql path")
  validateServiceTarget service.serviceFile service.name
  Hydra.Sql.PostgresFfi.checkServicePermissions service.serviceFile service.name

/-- Validate the service target reference without reading credentials. -/
public def ServiceTarget.validate (target : ServiceTarget) : IO Unit :=
  validateServiceTarget target.serviceFile target.service

/-- Select the explicit libpq service without inheriting ambient connection
settings. The same client serves fixed and guarded transactions. -/
public def Service.client (service : Service) : IO IO.Process.SpawnArgs := do
  service.validate
  return {
    cmd := service.psql.toString
    args := #["--dbname", s!"service={service.name}"]
    env := #[("PGSERVICEFILE", some service.serviceFile.toString), ("PGCONNECT_TIMEOUT", some "5")]
    inheritEnv := false
  }

private def runTransaction (service : Service) (repeatable : Bool) : Postgres.Transaction := fun sql ro => do
  service.validate
  if ← useFfiClient service.psql then Hydra.Sql.PostgresFfi.Pool.pooledTransaction service.serviceFile service.name repeatable sql ro
  else if repeatable then Postgres.transactionOnRepeatableRead (← service.client) sql ro
  else Postgres.transactionOn (← service.client) sql ro

/-- Fixed service, using libpq for stock psql and the configured client otherwise. -/
public def Service.transaction (service : Service) := runTransaction service false

/-- Supply a capability-typed read-only transaction handle for `service`. -/
public def Service.readTx (service : Service) : Hydra.Sql.ReadOnlyTx :=
  Hydra.Sql.Transaction.toReadOnly service.transaction

/-- Supply a capability-typed read-write transaction handle for `service`. -/
public def Service.writeTx (service : Service) : Hydra.Sql.WriteTx :=
  Hydra.Sql.Transaction.toWrite service.transaction

/-- Supply one fixed-writer transaction runner whose read-only calls run at
`REPEATABLE READ READ ONLY` so multi-statement reads observe one consistent
snapshot without read-tear. Uses the persistent `libpq` C-FFI pool for stock
`psql`, and falls back to spawning custom client wrappers (or when
`HYDRA_SQL_DISABLE_FFI` is set). -/
public def Service.repeatableReadTransaction (service : Service) := runTransaction service true

/-- An operational observation must not silently see filtered or replica rows.
The statement budget applies to both the psql and libpq clients. -/
public def Service.observation (service : Service) : Hydra.Sql.ReadOnlyTx :=
  .ofReader fun sql => service.repeatableReadTransaction ("SET LOCAL statement_timeout = 10000;
    SET LOCAL row_security = off;
    DO $observer$ BEGIN IF pg_is_in_recovery() OR current_setting('transaction_read_only') <> 'on'
      THEN RAISE EXCEPTION 'expected read-only primary observation'; END IF; END $observer$; " ++ sql) true

/-- Supply a fixed-writer transaction runner that guards every query with
`primaryWriteGuard` so replica or read-only sessions fail cleanly. -/
public def Service.primaryTransaction (service : Service)
    (message : String := "expected a writable primary") : Postgres.Transaction :=
  fun sql readOnly => do
    if message.contains '\x00' then
      throw (IO.userError "PostgreSQL guard message contains NUL byte")
    service.transaction (primaryWriteGuard message ++ "\n" ++ sql) readOnly

/-- Read from the configured service before the absolute `IO.monoMsNow`
deadline. The caller supplies trusted read-only adapter SQL. -/
public def Service.readUntil (service : Service) (deadline : Nat) (sql : String) : IO String := do
  service.validate
  if ← useFfiClient service.psql then
    Hydra.Sql.PostgresFfi.Pool.pooledReadUntil service.serviceFile service.name deadline sql
  else
    readUntilOn (← service.client) deadline sql

/-- Close and evict all cached persistent `libpq` connections opened by this
process so pollers release database sessions cleanly on shutdown. -/
public def closePool : IO Unit :=
  Hydra.Sql.PostgresFfi.Pool.closeAll

private def toPgParam : Hydra.Sql.SqlParam → Hydra.Sql.PostgresFfi.Param
  | .null => .null 0
  | .int64 v => .int8 v
  | .text v => .text v
  | .bytes v => .bytea v
  | .textArray vs => .textArray vs

/-- Supply an interactive capability-typed `Hydra.Sql.Session` backed by the
persistent `libpq` prepared-statement pool for `service`. Fails closed when
`useFfiClient service.psql` is false so custom wrapper scripts or
`HYDRA_SQL_DISABLE_FFI` are never bypassed via direct `libpq` FFI. -/
public def Service.session (service : Service) : Hydra.Sql.Session :=
  ⟨fun readOnly repeatableRead act => do
    service.validate
    unless ← useFfiClient service.psql do
      throw (IO.userError "Postgres.Service.session requires libpq FFI (psql executable without HYDRA_SQL_DISABLE_FFI)")
    Hydra.Sql.PostgresFfi.Pool.pooledTransactionCells service.serviceFile service.name
      (fun q exec => act ⟨fun sql ps => q sql (ps.map toPgParam), exec⟩)
      (readOnly := readOnly) (repeatableReadOnReadOnly := repeatableRead)⟩

end Hydra.Sql.Postgres
