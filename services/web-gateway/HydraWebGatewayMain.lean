import HydraWebLocal.Command
import HydraWeb.Jobsets.Notifications
import HydraWeb.Jobsets.Remote
import HydraPlacementRpc.Grpc
import HydraNotificationsSQLite.SQLite
import HydraNotificationsPostgres.Postgres
import HydraDelivery.NamedDelivery.Acknowledgement
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraDelivery.NamedDelivery.Publication

open Lean Hydra.Web Std.Async

namespace HydraWebGateway.NamedPublication

open Hydra.Controller.NamedDelivery

private abbrev SelectionKey := String × String × String × List String × String

private structure Acknowledgement where
  project : String
  jobset : String
  invocation : String
  job : List String
  output : String
  path : String
  deriving FromJson

private def Acknowledgement.key (ack : Acknowledgement) : SelectionKey :=
  (ack.project, ack.jobset, ack.invocation, ack.job, ack.output)

private def queryKey (q : Publication.Query) : SelectionKey :=
  let s := q.selection
  (s.project, s.jobset, s.invocation, s.job, s.output)

private structure Config where
  receiver : String
  host : String
  port : Nat
  deadlineMs : Nat
  maxBytes : Nat
  acknowledgements : Array Acknowledgement
  deriving FromJson

structure Receiver where
  name : String
  deadlineMs : Nat
  reader : Nat → Publication.Reader

/-- Bind the gateway to one provisioned receiver and a fixed map of
protected acknowledgement paths. The reader independently validates the
full protected entry against each query. -/
def openConfig (json : Json) : IO Receiver := do
  let config : Config ← IO.ofExcept (fromJson? json)
  unless !config.receiver.trimAscii.isEmpty && !config.receiver.contains '\x00' &&
      !config.host.trimAscii.isEmpty && !config.host.contains '\x00' &&
      0 < config.port && config.port < UInt16.size && 0 < config.deadlineMs &&
      0 < config.maxBytes && config.maxBytes < UInt32.size do
    throw (IO.userError "invalid remote.namedPublication receiver or endpoint")
  Command.checkAckPaths (config.acknowledgements.map (·.path))
  let mut paths : Std.HashMap SelectionKey System.FilePath := {}
  for ack in config.acknowledgements do
    unless ack.invocation.toNat?.any (fun n => n < UInt64.size && toString n == ack.invocation) do
      throw (IO.userError "named publication acknowledgements require a canonical invocation")
    if paths.contains ack.key then
      throw (IO.userError "duplicate named publication selection")
    paths := paths.insert ack.key (System.FilePath.mk ack.path)
  let read : Publication.Query → IO (Option Publication.Entry) := fun q => do
    let some path := paths[queryKey q]? | return none
    Publication.loadAck path
  let reader : Nat → Publication.Reader := fun remaining q => do
    if remaining == 0 then return .unavailable
    let deadline := (← IO.monoMsNow) + min remaining config.deadlineMs
    let call : Call := fun request => do
      let now ← IO.monoMsNow
      unless now < deadline do throw (.timeExpired 0 "named publication deadline expired")
      Grpc.client ⟨config.host, config.port.toUInt16, deadline - now⟩ config.maxBytes request
    Publication.reader read call q
  return ⟨config.receiver, config.deadlineMs, reader⟩

end HydraWebGateway.NamedPublication

private def usage := String.intercalate "\n" [
  "usage: hydra-web-gateway CONFIG [PORT] (default 8089, IPv4 loopback)",
  "       hydra-web-gateway --reconcile CONFIG (no listener)",
  "       hydra-web-gateway --provision-notifications ABSOLUTE_DATABASE",
  "       hydra-web-gateway --provision-postgres-notifications SERVICE_FILE SERVICE",
  "       hydra-web-gateway --provision-postgres-notification-source CONFIG",
  "Provision the ordinary fixed PostgreSQL source without sourceIdentity, then set it to the printed value.",
  "Set remote.headlessReconciliation to true for separate reconciliation.",
  "For scheduled receiving observations, configure remote.namedPublication with remote.namedQueue.",
  "Requires SQLite or a fixed PostgreSQL service, evaluator admission and a reserved fixed worker route.",
  "For remote.plannedRealization configure realizationPlanner only on --reconcile."]

private inductive Gateway where
  | direct (config : Jobsets.Config) (remote : Option Jobsets.RemoteConfig)
  | scheduled (jobsets : Array Jobsets.Jobset) (remote : Jobsets.RemoteConfig) (fallbackIets : Option String)
      (publication : Option HydraWebGateway.NamedPublication.Receiver)

private def readConfig (config : Json) : IO Gateway := do
  let fields ← IO.ofExcept config.getObj?
  if fields.contains "plannedRealization" then
    throw (IO.userError "set plannedRealization inside remote")
  if fields.contains "headlessReconciliation" then
    throw (IO.userError "set headlessReconciliation inside remote")
  if fields.contains "namedPublication" then
    throw (IO.userError "set namedPublication inside remote")
  let remote : Option Jobsets.RemoteConfig ← IO.ofExcept ((fields.get? "remote").mapM fromJson?)
  let publication ← match fields.get? "remote" with
    | none => pure none
    | some config => do
      let options ← IO.ofExcept config.getObj?
      match options.get? "namedPublication" with
      | none | some .null => pure none
      | some receiver => do
        unless remote.any (fun route => route.namedQueue.isSome) do
          throw (IO.userError "remote.namedPublication requires remote.namedQueue")
        some <$> HydraWebGateway.NamedPublication.openConfig receiver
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
      return .scheduled (← IO.ofExcept (config.getObjValAs? _ "jobsets")) route fallback publication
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
  | .scheduled jobsets remote fallback none =>
    serve (← Jobsets.openScheduledService jobsets remote fallback)
  | .scheduled jobsets remote fallback (some publication) =>
    serve (← Jobsets.openScheduledServiceWithPublication jobsets remote fallback {
      receiver := publication.name
      deadlineMs := publication.deadlineMs
      reader := publication.reader })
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
