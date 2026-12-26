module

import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityPostgres.Managed
import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorkerRpc.NamedAuthority.ManagedAdmission

/-! Standalone managed admission for one claimant in a protected warm pool. -/

open Cli Lean Hydra.ServiceCli
open Hydra.Completion.ResourceReservation (Limit)

private structure Config where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  history : String
  wireHistory : String
  scope : String
  pool : String
  resourceLimits : Array Limit
  claimants : Array UInt64
  claimant : UInt64
  host : String
  port : Nat
  deriving FromJson

private def Config.fleet (config : Config) : Hydra.Controller.WarmPool.Postgres.Config where
  history := config.history
  wireHistory := config.wireHistory
  scope := config.scope
  pool := config.pool
  limits := config.resourceLimits
  claimants := config.claimants

private def Config.read (path : System.FilePath) : IO Config :=
  Hydra.Cli.readJsonWith path fun json => Hydra.Config.decodeStrictObj json
    #["postgres", "history", "wireHistory", "scope", "pool",
      "resourceLimits", "claimants", "claimant", "host", "port"]
    fun _ => Hydra.Config.Validate.ofExcept (Lean.fromJson? json)

private def runServe (psql : System.FilePath) (p : Parsed) : IO UInt32 := do
  let path := p.positionalArg! "config" |>.as! System.FilePath
  let config ← Config.read path
  unless 0 < config.port && config.port < UInt16.size do
    throw (IO.userError "expected a managed admission port in 1 through 65535")
  let port := config.port.toUInt16
  unless (Hydra.Transport.Grpc.bindAddress? config.host port).isSome do
    throw (IO.userError "expected a numeric managed admission bind address")
  let tx := (config.postgres.connection psql).transaction
  let admission ← Hydra.Controller.WarmPool.Postgres.Managed.reopenAdmission tx config.fleet config.claimant
  let listener := Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.register Grpc.Server.empty admission
  Hydra.Transport.Grpc.listenH2c { host := config.host, port } listener.handlerFor
  return 0

private def mkCmd (psql : System.FilePath) : Cmd :=
  let base := `[Cli|
    "hydra-managed-admission-postgres" NOOP;
    "Serve managed claim and launchable readback for one claimant in an existing PostgreSQL warm pool."

    ARGS:
      config : System.FilePath; "Path to strict JSON managed admission configuration."
  ]
  .init base.meta (runServe psql) #[] base.extension?

public def main (args : List String) : IO UInt32 := do
  let envPsql ← IO.getEnv "HYDRA_PSQL"
  let (pfx, rest) :=
    if args.length > 1 then normalizeLegacyToolPrefix 1 false args
    else (#[], args)
  let psql : System.FilePath := System.FilePath.mk (pfx[0]?.getD (envPsql.getD "psql"))
  runWithCleanup Hydra.Sql.Postgres.closePool (mkCmd psql) rest
