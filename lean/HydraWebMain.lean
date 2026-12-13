import Hydra.Web.Http
import Hydra.Web.Jobsets.Remote
import Hydra.Scheduler.Grpc

open Lean Hydra.Web Std.Async

private def usage := String.intercalate "\n" [
  "usage: hydra-web-gateway CONFIG [PORT] (default 8089, IPv4 loopback)",
  "       hydra-web-gateway --reconcile CONFIG (no listener)",
  "Set remote.headlessReconciliation to true for separate reconciliation.",
  "Requires PostgreSQL, evaluator admission and a fixed native worker with reservations.",
  "For remote.plannedRealization configure realizationPlanner only on --reconcile."]

private def toolPath (name : String) : IO String := do
  let some path ← IO.getEnv name
    | throw (IO.userError s!"supply config tools or set {name}")
  if path.isEmpty then throw (IO.userError s!"expected a path in {name}")
  return path

private inductive Gateway where
  | direct (config : Jobsets.Config) (remote : Option Jobsets.RemoteConfig)
  | scheduled (jobsets : Array Jobsets.Jobset) (remote : Jobsets.RemoteConfig) (fallbackIets : Option String)

private def readConfig (file : System.FilePath) : IO Gateway := do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let fields ← IO.ofExcept config.getObj?
  if fields.contains "plannedRealization" then
    throw (IO.userError "set plannedRealization inside remote")
  if fields.contains "headlessReconciliation" then
    throw (IO.userError "set headlessReconciliation inside remote")
  let remote : Option Jobsets.RemoteConfig ← IO.ofExcept ((fields.get? "remote").mapM fromJson?)
  let mut tools ← match fields.get? "tools" with
    | none => pure (Json.mkObj [])
    | some value => do
      discard (IO.ofExcept value.getObj?)
      pure value
  if let some route := remote then
    if route.namedQueue.isSome then
      if fields.contains "workers" || (fields.get? "realizationPlanner").any (· != .null) then
        throw (IO.userError "namedQueue requires exclusive scheduler control")
      let fallback ← match (← IO.ofExcept tools.getObj?).get? "iets" with
        | some path => some <$> IO.ofExcept path.getStr?
        | none => IO.getEnv "HYDRA_WEB_IETS"
      return .scheduled (← IO.ofExcept (config.getObjValAs? _ "jobsets")) route fallback
  for (field, environment) in [("iets", "HYDRA_WEB_IETS"), ("nix", "HYDRA_WEB_NIX"),
      ("nixStore", "HYDRA_WEB_NIX_STORE")] do
    unless (tools.getObjVal? field).isOk do
      tools := tools.setObjVal! field (toJson (← toolPath environment))
  for (field, value) in [("store", "daemon"), ("storeDir", "/nix/store")] do
    unless (tools.getObjVal? field).isOk do
      tools := tools.setObjVal! field (toJson value)
  return .direct (← IO.ofExcept (fromJson? (config.setObjVal! "tools" tools))) remote

private def serve (terminate interrupt : Signal.Waiter) (port : UInt16) (service : Jobsets.Service) : IO Bool :=
  Http.withServer service port fun server =>
    (Selectable.one #[
      .case server.waitShutdownSelector fun () => pure false,
      .case terminate.selector fun () => pure true,
      .case interrupt.selector fun () => pure true]).block

private def reconcile (terminate interrupt : Signal.Waiter) (gateway : Gateway) : IO Bool := do
  let .direct config (some remote) := gateway
    | throw (IO.userError "--reconcile requires a direct remote configuration")
  let planner ← config.realizationPlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
  Jobsets.withReconciliation config remote (planner := planner) do
    IO.eprintln "Hydra reconciliation started"
    (Selectable.one #[
      .case terminate.selector fun () => pure true,
      .case interrupt.selector fun () => pure true]).block

private def run (file : String) (port : Option UInt16) : IO Unit := do
  if file.startsWith "-" then throw (IO.userError usage)
  let gateway ← readConfig file
  let terminate ← Signal.Waiter.mk .sigterm false
  let interrupt ← Signal.Waiter.mk .sigint false
  let interrupted ← try
    discard terminate.wait
    discard interrupt.wait
    match port, gateway with
    | none, _ => reconcile terminate interrupt gateway
    | some port, .scheduled jobsets remote fallback =>
      serve terminate interrupt port (← Jobsets.openScheduledService jobsets remote fallback)
    | some port, .direct config none =>
      let planner ← config.realizationPlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
      Jobsets.withLocalService config (serve terminate interrupt port) planner
    | some port, .direct config (some remote) =>
      Jobsets.withRemoteService config remote (serve terminate interrupt port)
  finally
    terminate.stop
    interrupt.stop
  -- The service scope has run its shutdown actions. A pending remote RPC
  -- or delegated build must not keep the gateway process alive during teardown.
  if interrupted then IO.Process.forceExit 0

def main : List String → IO Unit
  | ["--help"] | ["-h"] => IO.println usage
  | ["--reconcile", file] => run file none
  | [file] => run file (some 8089)
  | [file, portText] => do
    let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
    unless 0 < port && port < UInt16.size do
      throw (IO.userError "expected a port in 1 through 65535")
    run file (some port.toUInt16)
  | _ => throw (IO.userError usage)
