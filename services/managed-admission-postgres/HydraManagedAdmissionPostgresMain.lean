import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityPostgres.Managed
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorkerRpc.NamedAuthority.ManagedAdmission

/-! Standalone managed admission for one claimant in a protected warm pool. -/

open Lean (FromJson Json)
open Hydra.Agent.NamedAuthority (Route)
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

private def Config.read (path : System.FilePath) : IO Config := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let fields ← IO.ofExcept json.getObj?
  let allowed := ["postgres", "history", "wireHistory", "scope", "pool",
    "resourceLimits", "claimants", "claimant", "host", "port"]
  for (key, _) in fields do
    unless allowed.contains key do throw (IO.userError s!"unexpected managed admission field {key}")
  IO.ofExcept (Lean.fromJson? json)

private def serve (psql path : System.FilePath) : IO Unit := do
  let config ← Config.read path
  unless 0 < config.port && config.port < UInt16.size do
    throw (IO.userError "expected a managed admission port in 1 through 65535")
  let port := config.port.toUInt16
  unless (Hydra.Transport.Grpc.bindAddress? config.host port).isSome do
    throw (IO.userError "expected a numeric managed admission bind address")
  let tx := (config.postgres.connection psql).transaction
  let pool ← Hydra.Controller.WarmPool.Postgres.Managed.reopen tx config.fleet config.claimant
  let route : Route := ⟨config.wireHistory, config.scope, config.claimant⟩
  let listener := Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.register Grpc.Server.empty
    route pool.admission
  Hydra.Transport.Grpc.listenH2c { host := config.host, port } listener.handlerFor

private def usage : String :=
  "Usage: hydra-managed-admission-postgres CONFIG\n" ++
    "Serve managed claim and launchable readback for one claimant in an existing PostgreSQL warm pool."

def main (args : List String) : IO UInt32 := do
  match args with
  | [_, "--help"] | [_, "-h"] =>
    IO.println usage
    return 0
  | [psql, config] =>
    serve psql config
    return 0
  | _ =>
    IO.eprintln usage
    return 1
