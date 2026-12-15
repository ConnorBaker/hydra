import HydraWebLocal.Command
import HydraWeb.Jobsets.Notifications
import HydraWeb.Jobsets.Remote
import HydraPlacementRpc.Grpc
import HydraNotificationsSQLite.SQLite
import HydraNotificationsPostgres.Postgres

open Lean Hydra.Web Std.Async

private def usage := String.intercalate "\n" [
  "usage: hydra-web-gateway CONFIG [PORT] (default 8089, IPv4 loopback)",
  "       hydra-web-gateway --reconcile CONFIG (no listener)",
  "       hydra-web-gateway --provision-notifications ABSOLUTE_DATABASE",
  "       hydra-web-gateway --provision-postgres-notifications SERVICE_FILE SERVICE",
  "       hydra-web-gateway --provision-postgres-notification-source CONFIG",
  "Provision the ordinary fixed PostgreSQL source without sourceIdentity, then set it to the printed value.",
  "Set remote.headlessReconciliation to true for separate reconciliation.",
  "Requires SQLite or a fixed PostgreSQL service, evaluator admission and a reserved fixed worker route.",
  "For remote.plannedRealization configure realizationPlanner only on --reconcile."]

private inductive Gateway where
  | direct (config : Jobsets.Config) (remote : Option Jobsets.RemoteConfig)
  | scheduled (jobsets : Array Jobsets.Jobset) (remote : Jobsets.RemoteConfig) (fallbackIets : Option String)

private def readConfig (config : Json) : IO Gateway := do
  let fields ← IO.ofExcept config.getObj?
  if fields.contains "plannedRealization" then
    throw (IO.userError "set plannedRealization inside remote")
  if fields.contains "headlessReconciliation" then
    throw (IO.userError "set headlessReconciliation inside remote")
  let remote : Option Jobsets.RemoteConfig ← IO.ofExcept ((fields.get? "remote").mapM fromJson?)
  let tools ← Command.readTools config
  if let some route := remote then
    if (fields.get? "localBuildLogs").any (· != .bool false) then
      throw (IO.userError "localBuildLogs requires a local gateway without remote")
    if route.namedQueue.isSome then
      if fields.contains "workers" || (fields.get? "realizationPlanner").any (· != .null) then
        throw (IO.userError "namedQueue requires exclusive scheduler control")
      let fallback ← match (← IO.ofExcept tools.getObj?).get? "iets" with
        | some path => some <$> IO.ofExcept path.getStr?
        | none => IO.getEnv "HYDRA_WEB_IETS"
      return .scheduled (← IO.ofExcept (config.getObjValAs? _ "jobsets")) route fallback
  return .direct (← Command.directConfig config tools) remote

private def reconcile (terminate interrupt : Signal.Waiter) (gateway : Gateway) : IO Bool := do
  let .direct config (some remote) := gateway
    | throw (IO.userError "--reconcile requires a direct remote configuration")
  let planner ← config.realizationPlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
  Jobsets.withReconciliation config remote (planner := planner) do
    IO.eprintln "Hydra reconciliation started"
    (Selectable.one #[
      .case terminate.selector fun () => pure true,
      .case interrupt.selector fun () => pure true]).block

private def withService (gateway : Gateway) (serve : Jobsets.Service → IO Bool) : IO Bool := do
  match gateway with
  | .scheduled jobsets remote fallback =>
    serve (← Jobsets.openScheduledService jobsets remote fallback)
  | .direct config none =>
    let planner ← config.realizationPlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
    Jobsets.withLocalService config serve planner
  | .direct config (some remote) =>
    Jobsets.withRemoteService config remote serve

private def provisionNotifications (database : System.FilePath) : IO Unit := do
  unless database.isAbsolute do
    throw (IO.userError "notification provisioning requires an absolute database path")
  let some configured ← IO.getEnv "HYDRA_WEB_SQLITE"
    | throw (IO.userError "set HYDRA_WEB_SQLITE to the absolute SQLite client path")
  let executable := System.FilePath.mk configured
  unless executable.isAbsolute do
    throw (IO.userError "notification provisioning requires an absolute SQLite client path")
  let history ← Hydra.Controller.Notifications.SQLite.provision executable database
  IO.println history.identity

def main : List String → IO Unit
  | ["--reconcile", file] => Command.run usage readConfig reconcile file
  | ["--provision-notifications", database] => provisionNotifications database
  | ["--provision-postgres-notifications", serviceFile, service] => do
    let writer ← Jobsets.BuildNotifications.postgresService ⟨service, serviceFile⟩
    let history ← Hydra.Controller.Notifications.Postgres.provision writer
    IO.println history.identity
  | ["--provision-postgres-notification-source", file] => do
    let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let remote ← IO.ofExcept (config.getObjValAs? Jobsets.RemoteConfig "remote")
    IO.println (← remote.provisionNotificationSource)
  | args => Command.listen usage readConfig withService args
