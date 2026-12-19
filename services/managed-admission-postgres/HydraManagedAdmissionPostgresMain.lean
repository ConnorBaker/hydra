module

import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityPostgres.Managed
import HydraFoundation.Cli
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorkerRpc.NamedAuthority.ManagedAdmission

/-! Standalone managed admission for one claimant in a protected warm pool. -/

open Lean (FromJson Json)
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
  Hydra.Cli.readJsonWith path fun json => Hydra.Config.decodeObj json fun obj =>
    let allowed := #["postgres", "history", "wireHistory", "scope", "pool",
      "resourceLimits", "claimants", "claimant", "host", "port"]
    Hydra.Config.rejectUnknownFields obj allowed *>
      Hydra.Config.Validate.ofExcept (Lean.fromJson? json)

private def serve (psql path : System.FilePath) : IO Unit := do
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

private def usage : String :=
  "Usage: hydra-managed-admission-postgres CONFIG\n" ++
    "Serve managed claim and launchable readback for one claimant in an existing PostgreSQL warm pool."

private def parseArgs : List String → Except String (System.FilePath × System.FilePath)
  | [psql, config] => .ok (psql, config)
  | _ => Hydra.Cli.failUsage usage

public def main (args : List String) : IO UInt32 :=
  match Hydra.Cli.parseWrappedHelpAt 1 usage usage parseArgs args with
  | .ok (.help text) => IO.println text *> pure 0
  | .ok (.parsed (psql, config)) => serve psql config *> pure 0
  | .error err => Hydra.Cli.exitError err
