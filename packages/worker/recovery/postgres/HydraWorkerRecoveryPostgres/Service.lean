module

public import HydraCompletion.Postgres.Launch
public import HydraSql.Postgres.Service

/-! Bind the PostgreSQL launch journal to a worker's configured libpq service. -/

namespace Hydra.Agent.RecoveryPostgres

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Agent.Recovery

/-- Fixed writer shared by the worker and its detached executor. -/
public abbrev Service := Hydra.Sql.Postgres.Service

/-- Deployment reference for a fixed worker journal. -/
public abbrev Target := Hydra.Sql.Postgres.ServiceTarget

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
