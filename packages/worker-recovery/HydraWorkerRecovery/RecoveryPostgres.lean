module

public import HydraWorkerRecovery.Recovery.Core
public import HydraCompletion.Postgres.Launch

/-! Bind the PostgreSQL launch journal to a worker's configured libpq service. -/

namespace Hydra.Agent.RecoveryPostgres

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Agent.Recovery
open Lean (FromJson ToJson)

/-- One fixed libpq service. The service file supplies the endpoint, database,
role, and transport settings for both the worker and its detached executor. -/
public structure Service where
  /-- Absolute path to the packaged PostgreSQL client. -/
  psql : System.FilePath
  /-- Absolute path to the libpq service file. -/
  serviceFile : System.FilePath
  /-- A simple service name in the specified file. -/
  name : String
  deriving FromJson, ToJson

/-- The libpq service reference supplied by a deployment configuration. -/
public structure Target where
  /-- The name of one fixed writer's configured service. -/
  service : String
  /-- An absolute path accessible to the worker and detached executor. -/
  serviceFile : System.FilePath
  deriving FromJson, ToJson

/-- Bind the deployment's packaged client to this service reference. -/
public def Target.connection (target : Target) (psql : System.FilePath) : Service :=
  ⟨psql, target.serviceFile, target.service⟩

/-- Validate the detached process reference without reading credentials. -/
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

/-- Open a pool through the configured service, isolating its connection
from the worker's ambient PostgreSQL environment. -/
public def openService (service : Service) (pool : String) (slots : UInt64) :
    IO (ReservedStore × Recovery.Journal UInt64 UInt64 String) :=
  openWith (LaunchAuthority.fixed service.client) pool slots

/-- Read the exact occurrence and pool binding from one committed fixed-writer
snapshot. The detached executor does not initialize or modify the ledger. -/
public def readClaim (service : Service) (pool : String) (slots : UInt64) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) : IO (Option ManagedPermission) :=
  readClaimWith (LaunchAuthority.fixed service.client) pool slots key dispatch

end Hydra.Agent.RecoveryPostgres
