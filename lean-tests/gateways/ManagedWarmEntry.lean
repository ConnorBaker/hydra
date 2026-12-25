import HydraElasticityPostgres.Managed
import HydraNixExecution.NixExecutionBoundary.Admitted
import HydraNixExecutionRecovery.Boundary
import HydraSqlApi.Batch
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraWorkerRpcLaws.NamedAuthority.Resolve

/-! Exercise both orders at the local admission decision. The test uses
real gRPC and a protected PostgreSQL admission ledger, a manager that
captures the handoff, and an instrumented command in place of Nix. -/

open Std.Net Std.Async
open Hydra Hydra.Agent Hydra.Agent.ExecutionBoundary Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.ExecutionAuthority (NixSelection)
open Hydra.Agent.NamedAuthority (ManagedAdmission Route)
open Hydra.Agent.NixExecutionBoundary
open Hydra.Controller.WarmPool.Postgres
open Hydra.Sql.Postgres (Transaction transactionOn)

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def reject (action : IO α) (message : String) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError message)

private def serve (server : _root_.Grpc.Server) (run : UInt16 → IO Unit) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 8
    let .v4 address ← listener.getSockName | throw (IO.userError "expected a fixture loopback socket")
    let first ← listener.accept.asTask
    let accept ← IO.asTask (prio := .dedicated) (do
      let mut next := first
      repeat
        let connection ← Async.ofAsyncTask next
        next ← listener.accept.asTask
        background (prio := .dedicated) do
          try
            H2.serveTransportAsync (H2.tcpTransportAsync connection) server.handlerFor
          finally
            connection.close : Async Unit).block
    try run address.port finally IO.cancel accept
  finally
    listener.close

private def await (test : IO Bool) (message : String) : IO Unit := do
  for _ in [:500] do
    if ← test then return
    IO.sleep 20
  throw (IO.userError message)

private def config : Config :=
  ⟨"", String.ofList (List.replicate 64 'c'), "fleet", #[⟨"cpu", 2⟩],
    String.ofList (List.replicate 64 'a'), #[19]⟩

private def derivation := "/nix/store/selected.drv"

private def source (nix : System.FilePath) : NixSelection := {
  origin := ⟨nix, "local"⟩
  target := ⟨nix, "local"⟩
  storeDir := "/nix/store"
  job := ⟨derivation, #[("out", some "/nix/store/expected")]⟩
  output := "out"
}

private def grant (pool : Managed.Pool) (key : Key) : IO DispatchHandle := do
  let work ← IO.ofExcept (LaunchDescriptor.encode ⟨"fixture", derivation, "out", some "/nix/store/expected",
    some "/nix/store", some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 1⟩]⟩)
  pool.store.reserve key
  let .grant (.recorded (.granted 0)) ← pool.store.grant key 1 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing original held grant")
  return ⟨key, ⟨1, 19, 0, descriptor⟩⟩

private def capture (config : Configuration) (pin : LedgerLineage) (actor : WorkerInstance)
    (handle : DispatchHandle) (destination : System.FilePath) (slim := false) : IO String := do
  let resolve := fun (_ : String) => pure (source config.nix)
  let adapter ← if slim then do
    let .remoteNamed history scope claimant host port timeoutMs := config.launches
      | throw (IO.userError "expected named admission route")
    Admitted.openExecution
      ⟨config.directory, config.nix, config.systemdRun, config.worker,
        .remoteNamed history scope claimant host port timeoutMs⟩ resolve actor
  else openAdmittedExecution config resolve actor
  adapter.pinLedger (some pin)
  let .error cut ← (adapter.execute (adapter.identity handle) handle).toBaseIO
    | throw (IO.userError "the capture manager unexpectedly produced a successful result")
  require (cut.toString.contains "exited with status 24") s!"could not capture instance-bound handoff: {cut}"
  IO.FS.readFile destination

private def exercise (tx : Transaction) (worker manager nix directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let scope ← Boundary.openNew (directory / "execution")
  let c ← Managed.provision tx config
  let pool ← Managed.reopen tx c 19
  let some nativePin := pool.store.lineage | throw (IO.userError "missing native history")
  let some journal := pool.journal.managed | throw (IO.userError "missing managed journal")
  let scaler ← Managed.openLedger tx c
  let route : Route := ⟨c.wireHistory, c.scope, 19⟩
  let pin : LedgerLineage := ⟨nativePin.domain, route.history, nativePin.verify⟩
  let actor ← IO.ofExcept (WorkerInstance.parse "initial-host-invocation")
  let replacement ← IO.ofExcept (WorkerInstance.parse "replacement-host-invocation")
  let handoffs := directory / "handoff"
  let entered := directory / "entered"
  let release := directory / "release"

  let port ← Managed.reopenAdmission tx c 19
  let server := NamedAuthority.ManagedAdmission.Grpc.register _root_.Grpc.Server.empty port
  serve server fun port => do
    let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", port, 2000⟩
    let launch := LaunchLedger.remoteNamed route.history route.scope route.claimant endpoint.host port.toNat endpoint.timeoutMs
    let settings : Configuration := ⟨directory / "execution", nix, manager, worker, launch⟩
    let admission := NamedAuthority.ManagedAdmission.Grpc.client endpoint

    scaler.reopen 19 actor
    let first ← grant pool ⟨1, 1⟩
    let firstBinding : Binding := ⟨first.key, first.dispatch⟩
    let firstId := scope.identity firstBinding
    let .acquired ← admission.claimAt route actor first firstId
      | throw (IO.userError "missing first fresh comparison")
    let old ← capture settings pin replacement first handoffs
    reject (Admitted.execute old fun _ _ _ => admission) "a crossed startup instance reached entry"
    require (!(← entered.pathExists)) "crossed startup instance spawned the command"
    let firstHandoff ← capture settings pin actor first handoffs
    require ((← capture settings pin actor first handoffs true) == firstHandoff)
      "the slim opener changed the original protected handoff bytes"
    reject (executeWithReader firstHandoff fun _ _ _ _ _ _ _ => pure (some ⟨firstId, none⟩))
      "legacy entry accepted the instance-bound envelope"
    let readObserved ← IO.mkRef false
    let resume ← IO.Promise.new (α := Unit)
    let gated : ManagedAdmission := {admission with
      readLaunchableAt := fun submitted workerInstance handle occurrence => do
        let observed ← admission.readLaunchableAt submitted workerInstance handle occurrence
        require (observed.isSome) "the old executor did not receive the positive pre-retirement read"
        readObserved.set true
        IO.wait resume.result!
        return observed}
    let delayed ← IO.asTask (prio := .dedicated) <|
      Admitted.execute firstHandoff fun _ _ _ => gated
    try
      await readObserved.get "the first executor did not reach the launchable read"
      let .claimed ← pool.journal.retire first.key first.dispatch
        | throw (IO.userError "the launch journal did not retain the first claim")
      let some prevented ← scope.retire firstBinding
        | throw (IO.userError "local prevention did not win")
      require (← journal.recordQuiet first.key first.dispatch prevented) "missing durable exact prevention"
      scaler.reopen 19 replacement
    finally
      resume.resolve ()
    let .error refused ← IO.wait delayed | throw (IO.userError "the old executor crossed local prevention")
    require (refused.toString.contains "already reserved or retired" && !(← entered.pathExists))
      "a positive read bypassed prevention or started the command"
    require ((← pool.store.held) == #[(first.key, first.dispatch.assignment)])
      "route change lost the original held charge"

    let second ← grant pool ⟨2, 1⟩
    let secondBinding : Binding := ⟨second.key, second.dispatch⟩
    let secondId := scope.identity secondBinding
    let .acquired ← admission.claimAt route replacement second secondId
      | throw (IO.userError "missing replacement fresh comparison")
    let secondHandoff ← capture settings pin replacement second handoffs
    let executor ← IO.Process.spawn {
      cmd := worker.toString
      args := #["--execute-managed-warm-nix", secondHandoff]
      env := #[("PATH", some "")]
      stderr := .piped
    }
    try
      await entered.pathExists "the admitted executor did not start its test command"
      let .claimed ← pool.journal.retire second.key second.dispatch
        | throw (IO.userError "the admitted action lost its durable claim")
      require (← scope.retire secondBinding).isNone "a running action supplied closure"
      reject (scaler.reopen 19 actor) "the gate changed before a whole-action join"
    finally
      IO.FS.writeFile release ""
    let exit ← executor.wait
    let diagnostic ← executor.stderr.readToEnd
    require (exit != 0 && diagnostic.contains "managed Nix derivation could not be checked")
      "the instrumented command did not return through the admitted boundary"
    let some joined ← scope.retire secondBinding | throw (IO.userError "the action failed to record its join")
    require (← journal.recordQuiet second.key second.dispatch joined) "failed to record the exact join"
    scaler.reopen 19 actor
    require ((← pool.store.held).size == 2) "reopening released a held charge"
    let launches ← IO.FS.readFile entered
    require ((launches.splitOn "\n").length == 2)
      "the test command started more than once"

def main : List String → IO Unit
  | [sql, worker, manager, nix, directory] => do
    exercise (transactionOn { cmd := sql }) worker manager nix directory
    IO.println "Managed admission kept exact local prevention and whole-action join ordered with replacement"
  | _ => throw (IO.userError "expected PostgreSQL, worker, manager, instrumented Nix and a fresh fixture directory")
