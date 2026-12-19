import Grpc.Health
import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityPostgres.Managed.Worker
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraWorkerServer.Grpc
import HydraWorkerRpcLaws.NamedAuthority.ManagedAdmission
import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import HydraWorkerServerLaws.Grpc

/-! Cut Start before sending or after capturing the checked response.
The action waits behind the real file boundary. It runs no Nix build. -/

open Hydra.Agent Hydra.Completion Hydra.Controller.WorkerDispatch
open Hydra.Controller.WarmPool.Postgres
open Std.Net Std.Async

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def serve (handler : H2.StreamHandler) (run : UInt16 → IO Unit) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 8
    let .v4 address ← listener.getSockName | throw (IO.userError "expected a fixture loopback socket")
    let first ← listener.accept.asTask
    let accept ← IO.asTask (prio := .dedicated) (do
      let mut next := first
      repeat
        let socket ← Async.ofAsyncTask next
        next ← listener.accept.asTask
        background (prio := .dedicated) do
          try
            H2.serveTransportAsync (H2.tcpTransportAsync socket) handler
          finally
            socket.close : Async Unit).block
    try run address.port finally IO.cancel accept
  finally
    listener.close

private def lost (client : Client) (h : Control.DispatchHandle) : IO Unit := do
  let .error (.unobserved (.userError "interrupted Start")) ← client.send h .start
    | throw (IO.userError "expected the same unanswered Start")

def main (args : List String) : IO Unit := do
  let [psql, directory] := args | throw (IO.userError "expected psql and boundary")
  let tx := Hydra.Sql.Postgres.transactionOn {cmd := psql}
  let fleet ← Managed.provision tx ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    #[⟨"cpu", 1⟩], String.ofList (List.replicate 64 'a'), #[19]⟩
  let actor ← IO.ofExcept (WorkerInstance.parse "original")
  let other ← IO.ofExcept (WorkerInstance.parse "replacement")
  let route := fleet.route 19
  let opened ← Managed.reopenScoped tx fleet 19
  let controller ← Managed.reopen tx fleet 19
  let ledger ← Managed.openLedger tx fleet
  ledger.reopen 19 actor
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"work", #[⟨"cpu", 1⟩]⟩)
  let proposal : Hydra.GrantProposal.Call UInt64 UInt64 String :=
    ⟨⟨101, 0⟩, 8, ⟨19, none, descriptor⟩⟩
  controller.store.reserve proposal.key
  let .grant (.recorded (.granted 0)) ← controller.store.grant proposal.key proposal.operation proposal.request
    | throw (IO.userError "missing original grant")
  let .granted grant ← recover controller.store proposal | throw (IO.userError "lost original receipt")
  let h := grant.handle
  let physical ← ExecutionBoundary.Boundary.openNew directory
  let running ← IO.mkRef (none : Option Control.DispatchHandle)
  let finish ← IO.Promise.new (α := Unit)
  let launches ← IO.mkRef (0 : Nat)
  let action : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Hydra.Store.Realization.Bundle := physical.managed fun actual => do
    launches.modify (· + 1)
    running.set (some actual)
    IO.wait finish.result!
    throw (IO.userError "fixture stopped")
  let supervisor ← opened.openWorker actor action
  let worker := supervisor.worker.withLaunchCheck (fun submitted => pure (submitted == h))
  let identity := action.identity h
  let authority : Grpc.RouteAuthority := ⟨supervisor.verify *> pure (route.history, some route.scope), 19⟩
  let base := _root_.Grpc.Health.register _root_.Grpc.Server.empty
  let server := Grpc.registerEvidenced base worker supervisor.read "/unused" (· == descriptor)
    (some authority) (mode := .named)
  let server := Grpc.RouteCheck.registerInstance server worker.ledgerIdentity authority actor
  let server := NamedAuthority.ManagedAdmission.Grpc.register server
    {opened.admission with claim := fun _ _ _ => pure .refused}
  try
    serve server.handlerFor fun port => do
      let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", port, 5000⟩
      let call := ScopedTransport.endpointCall endpoint
      let client := Client.viaGrpc call route.scope
      let remote := NamedAuthority.ManagedAdmission.Grpc.client endpoint
      let read := remote.readLaunchableAt route
      let .ok (.binding .bound) ← client.send h .bind | throw (IO.userError "bind failed")
      let why := IO.userError "interrupted Start"
      lost (Client.viaGrpc (fun _ _ _ => throw why) route.scope) h
      require ((← controller.journal.read h.key h.dispatch) == .unrecorded &&
        (← read actor h identity).isNone && (← launches.get) == 0 &&
        !(← physical.observesUnjoinedAdmission ⟨h.key, h.dispatch⟩)) "pre-send cut launched work"
      let captured ← IO.mkRef (none : Option _root_.Grpc.CallResult)
      let masked := Client.viaGrpc (fun service method bytes => do
        captured.set (some (← call service method bytes))
        throw why) route.scope
      lost masked h
      let some response ← captured.get | throw (IO.userError "missing captured reply")
      let monitor := Client.viaGrpc (fun _ _ _ => pure response) route.scope
      let .ok (.start .started) ← monitor.send h .start | throw (IO.userError "missing paired acceptance")
      let retry ← Managed.reopen tx fleet 19
      let .granted recovered ← recover retry.store proposal | throw (IO.userError "lost grant after Start")
      let some journal := retry.journal.managed | throw (IO.userError "missing managed journal")
      let some permission ← journal.read h.key h.dispatch | throw (IO.userError "missing permission")
      require (permission.identity == identity && permission.quiescence.isNone)
        "replacement read a different occurrence or a premature join"
      for _ in [:200] do
        if (← running.get).isSome then break
        IO.sleep 10
      require (recovered.handle == h && (← running.get) == some h &&
        (← retry.journal.read h.key h.dispatch) == .claimed &&
        (← retry.store.held).contains (h.key, 0) &&
        (← retry.readInstance h.key h.dispatch identity) == some actor &&
        (← physical.observesUnjoinedAdmission ⟨h.key, h.dispatch⟩)) "lost or crossed the launch"
      let changed := {h with dispatch.operation := 9}
      let generation := {h with key.generation := 1}
      require (action.identity changed == identity && action.identity generation != identity)
        "expected the same numeric occurrence only for the changed operation"
      for wrong in [changed, generation] do
        let .ok (.start .unavailable) ← client.send wrong .start
          | throw (IO.userError "crossed Start reached the active task")
        require (← read actor wrong identity).isNone "crossed handle read the original permission"
      require ((← read other h identity).isNone &&
        (← read actor h {identity with occurrence := "other"}).isNone &&
        (← read actor h identity).isSome) "changed worker or occurrence passed admission"
      let .ok (.start .existing) ← client.send recovered.handle .start
        | throw (IO.userError "retry lost the accepted task")
      require ((← launches.get) == 1 && (← retry.store.held).contains (h.key, 0))
        "retry repeated or released the work"
  finally
    finish.resolve ()
