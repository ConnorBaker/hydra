module

public import HydraSqlPostgres.Transaction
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
  deriving FromJson, ToJson

/-- The libpq service reference supplied by a deployment configuration. -/
public structure ServiceTarget where
  /-- The name of one fixed writer's configured service. -/
  service : String
  /-- An absolute path to the libpq service file. -/
  serviceFile : System.FilePath
  deriving FromJson, ToJson

/-- Bind the deployment's packaged client to this service reference. -/
public def ServiceTarget.connection (target : ServiceTarget) (psql : System.FilePath) : Service :=
  ⟨psql, target.serviceFile, target.service⟩

/-- Validate an explicit libpq service file path and simple service name
without reading credentials. -/
public def validateServiceTarget (serviceFile : System.FilePath) (service : String) : IO Unit := do
  unless serviceFile.isAbsolute do
    throw (IO.userError "managed PostgreSQL requires an absolute service file path")
  unless !service.isEmpty &&
      service.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') do
    throw (IO.userError "managed PostgreSQL requires a simple libpq service name")

/-- Validate the service reference without reading credentials. -/
public def Service.validate (service : Service) : IO Unit := do
  unless service.psql.isAbsolute do
    throw (IO.userError "managed PostgreSQL requires an absolute psql path")
  validateServiceTarget service.serviceFile service.name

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

/-- Supply one fixed-writer transaction runner for trusted adapter SQL. The
process carries only the explicit service configuration. -/
public def Service.transaction (service : Service) : Postgres.Transaction := fun command readOnly => do
  Postgres.transactionOn (← service.client) command readOnly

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
  readUntilOn (← service.client) deadline sql

end Hydra.Sql.Postgres
