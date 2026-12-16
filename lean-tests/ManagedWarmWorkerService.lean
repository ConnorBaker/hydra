import HydraElasticityPostgres.Managed.Worker
import HydraNixExecution.NativeResult
import HydraSqlPostgres.Service
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraWorkerRpc.WorkerDispatch.Grpc

/-! Drive the separate warm worker and its packaged detached entry over
real gRPC and PostgreSQL. The service manager and Nix provider are fixtures. -/

open Lean (Json toJson)
open Hydra Hydra.Agent Hydra.Agent.ExecutionBoundary Hydra.Completion
open Hydra.Agent.Control (Command DispatchHandle Reply)
open Hydra.Controller.WarmPool.Postgres
open Hydra.Controller.WorkerDispatch (ScopedTransport)
open Std.Async Std.Net

private def require (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

private def await (check : IO Bool) (why : String) : IO Unit := do
  for _ in [:250] do
    if ← check then return
    IO.sleep 50
  throw (IO.userError why)

private def unusedPort : IO UInt16 := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    let .v4 address ← listener.getSockName | throw (IO.userError "expected a local IPv4 socket")
    pure address.port
  finally
    listener.close

private def derivation := "/nix/store/11111111111111111111111111111111-selected.drv"
private def output := "/nix/store/00000000000000000000000000000000-expected"

private def proposal (pool : Managed.Pool) : IO DispatchHandle := do
  let work ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"fixture", derivation, "out", some output, some "/nix/store", some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 1⟩]⟩)
  let key : Key := ⟨1, 1⟩
  pool.store.reserve key
  let .grant (.recorded (.granted assignment)) ← pool.store.grant key 3 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing warm reservation grant")
  return ⟨key, ⟨3, 19, assignment, descriptor⟩⟩

private def settings (postgres : Hydra.Sql.Postgres.ServiceTarget) (fleet : Config)
    (directory : System.FilePath) (port : UInt16) : Json :=
  .mkObj [
    ("postgres", toJson postgres), ("history", toJson fleet.history), ("wireHistory", toJson fleet.wireHistory),
    ("scope", toJson fleet.scope), ("pool", toJson fleet.pool), ("resourceLimits", toJson fleet.limits),
    ("claimants", toJson fleet.claimants), ("claimant", toJson (19 : UInt64)), ("host", "0.0.0.0"),
    ("port", toJson port.toNat), ("directory", toJson directory),
    ("launchScopes", .arr #[.mkObj [("key", "fixture"), ("systems", toJson #["fixture-system"])]])]

private def startArgs (service file directory : System.FilePath) (actor : WorkerInstance) :
    IO.Process.SpawnArgs :=
  { cmd := service.toString
    args := #[file.toString]
    env := #[("PATH", some ""), ("HYDRA_WORKER_INSTANCE", some actor.text),
      ("HYDRA_WARM_WORKER_FIXTURE", some directory.toString)] }

private def withWorker (args : IO.Process.SpawnArgs) (run : IO Unit) : IO Unit := do
  let proc ← IO.Process.spawn args
  try run finally
    if (← proc.tryWait).isNone then proc.kill
    discard <| proc.wait

private def readReply (endpoint : Hydra.Transport.Grpc.Endpoint) (scope : String)
    (handle : DispatchHandle) (command : Command) : IO Reply := do
  let transport := ScopedTransport.viaGrpc (ScopedTransport.endpointCall endpoint)
  match ← transport.send scope handle command with
  | .ok reply => pure reply
  | .error (.unobserved cause) => throw (IO.userError s!"warm worker {repr command}: {cause}")
  | .error _ => throw (IO.userError s!"warm worker declined {repr command}")

private def exercise (psql service profile directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let dir := directory / "execution"
  let boundary ← Boundary.openNew dir
  let postgres : Hydra.Sql.Postgres.ServiceTarget := ⟨"fixture", profile⟩
  let tx := (postgres.connection psql).transaction
  let fleet ← Managed.provision tx ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    #[⟨"cpu", 2⟩], String.ofList (List.replicate 64 'a'), #[19, 20]⟩
  let pool ← Managed.reopen tx fleet 19
  let scaler ← Managed.openLedger tx fleet
  let route := fleet.route 19
  let stale ← IO.ofExcept (WorkerInstance.parse "obsolete-host-start")
  let actor ← IO.ofExcept (WorkerInstance.parse "initial-host-start")
  let successor ← IO.ofExcept (WorkerInstance.parse "replacement-host-start")
  let handle ← proposal pool
  let binding : Binding := ⟨handle.key, handle.dispatch⟩
  let identity := boundary.identity binding
  let some journal := pool.journal.managed | throw (IO.userError "missing warm journal")
  let file := directory / "worker.json"
  let port ← unusedPort
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", port, 2000⟩
  let ready := await (Grpc.RouteCheck.client endpoint route) "managed warm worker route did not open"
  let call := readReply endpoint route.scope handle
  let entered := directory / "entered"
  let release := directory / "finish-build"
  IO.FS.writeFile file (settings postgres fleet dir port).compress

  scaler.reopen 19 actor
  withWorker (startArgs service file directory stale) do
    ready
    require ((← call .bind) == .binding .bound) "stale listener could not bind for the negative test"
    require ((← call .start) == .start .unavailable) "stale instance started a managed action"
    require ((← pool.journal.read handle.key handle.dispatch) == .unrecorded &&
      !(← entered.pathExists)) "stale Start consumed permission or launched"

  withWorker (startArgs service file directory actor) do
    ready
    let duplicate ← IO.Process.output (startArgs service file directory actor)
    require (duplicate.exitCode != 0 && duplicate.stderr.contains "already has a supervisor")
      "concurrent supervisor was not refused at the shared boundary"
    let wire := ScopedTransport.viaGrpc (ScopedTransport.endpointCall endpoint)
    let wrongClaimant : DispatchHandle := {handle with dispatch.claimant := 20}
    require (!(← wire.send route.scope wrongClaimant .start).isOk &&
      !(← wire.send (String.ofList (List.replicate 64 'b')) handle .start).isOk)
      "crossed route or claimant reached Start"
    let admission := NamedAuthority.ManagedAdmission.Grpc.client endpoint
    let .refused ← admission.claimAt route actor handle identity
      | throw (IO.userError "the detached readback route allowed an external claim")
    require ((← pool.journal.read handle.key handle.dispatch) == .unrecorded)
      "the refused external Claim consumed the pending hold"
    require ((← call .bind) == .binding .bound) "current worker did not bind"
    require ((← call .start) == .start .started) "current worker did not claim and start"
    await entered.pathExists "detached entry did not reach the instrumented build"
    let some permission ← journal.read handle.key handle.dispatch
      | throw (IO.userError "started without a protected occurrence")
    require (permission.identity == identity && permission.quiescence.isNone &&
      (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)])
      "running occurrence lacked its exact held charge"
    require ((← call .start) == .start .existing) "another Start executed the same permission"
    IO.FS.writeFile release ""
    let echo : Hydra.Agent.Control.Evidence := ⟨derivation, "out", output⟩
    await (do
      return (← call .observe) == .observation (some ⟨.active, some (.ok echo)⟩))
      "instrumented result was not recovered through the installed worker"
    require ((← call (.complete echo)) == .completion (.decided .committed))
      "named completion did not commit the checked receipt"
    let .terminal (.succeeded bytes) ← pool.store.read handle.key
      | throw (IO.userError "missing retained named evidence")
    let some receipt := NativeResult.read handle bytes .named
      | throw (IO.userError "retained bytes do not belong to the exact grant")
    require (receipt.result.evidence == echo && receipt.result.narHash == "sha256-warm-fixture" &&
      receipt.encode == bytes) "retained evidence changed"
    IO.FS.writeBinFile (directory / "original-receipt") bytes
    await (do return (← pool.store.held).isEmpty) "worker did not reconcile the joined held occurrence"
    let some retired ← journal.read handle.key handle.dispatch
      | throw (IO.userError "release erased the exact claim")
    let some joined ← boundary.retire binding
      | throw (IO.userError "the detached action has no retained local join")
    require (retired.identity == identity && joined.identity == identity &&
      retired.quiescence == some joined.evidence) "release lacked the exact joined witness"

  scaler.reopen 19 successor
  withWorker (startArgs service file directory successor) do
    ready
    let echo : Hydra.Agent.Control.Evidence := ⟨derivation, "out", output⟩
    require ((← call (.complete echo)) == .completion (.decided .alreadyCommitted))
      "replacement failed to replay the original receipt without Bind or Start"
    require ((← call (.complete {echo with outputName := "other"})) == .completion (.decided .conflict))
      "replacement accepted a changed echo"
    let .terminal (.succeeded bytes) ← pool.store.read handle.key
      | throw (IO.userError "replacement lost retained evidence")
    require (bytes == (← IO.FS.readBinFile (directory / "original-receipt")) &&
      (← pool.store.held).isEmpty) "replacement changed receipt or hold"
  require (((← IO.FS.readFile entered).splitOn "\n").length == 2)
    "the instrumented build ran more than once"
  IO.println "Managed warm worker ran one scoped occurrence, retained evidence, released it and replayed after replacement"

def main : List String → IO Unit
  | [psql, service, profile, directory] => exercise psql service profile directory
  | _ => throw (IO.userError "expected PostgreSQL, service, libpq profile and fresh fixture directory")
