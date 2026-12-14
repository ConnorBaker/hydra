module

public import HydraSql.Postgres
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

/-- Validate the service reference without reading credentials. -/
public def Service.validate (service : Service) : IO Unit := do
  unless service.psql.isAbsolute && service.serviceFile.isAbsolute do
    throw (IO.userError "managed PostgreSQL requires absolute psql and service file paths")
  unless !service.name.isEmpty &&
      service.name.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') do
    throw (IO.userError "managed PostgreSQL requires a simple libpq service name")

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

end Hydra.Sql.Postgres

-- Compatibility for callers using the original completion namespace.
namespace Hydra.Completion.Postgres

export Hydra.Sql.Postgres
  (Service ServiceTarget instFromJsonService instToJsonService instFromJsonServiceTarget instToJsonServiceTarget
   instFromJsonService.fromJson instToJsonService.toJson instFromJsonServiceTarget.fromJson instToJsonServiceTarget.toJson)

namespace Service
export Hydra.Sql.Postgres.Service
  (mk psql serviceFile name validate client transaction rec recOn casesOn ctorIdx noConfusion noConfusionType
   mk.inj mk.injEq mk.noConfusion mk.sizeOf_spec)
end Service

namespace ServiceTarget
export Hydra.Sql.Postgres.ServiceTarget
  (mk service serviceFile connection rec recOn casesOn ctorIdx noConfusion noConfusionType
   mk.inj mk.injEq mk.noConfusion mk.sizeOf_spec)
end ServiceTarget

end Hydra.Completion.Postgres
