import Grpc.Health
import HydraCompletionSQLite.Reserved
import HydraNixExecution.ExecutionAuthority
import HydraNixExecution.LaunchDescriptor
import HydraNixExecution.NativeResult
import HydraWorkerRecoverySQLite.ReservationScope
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraWorkerServer.Grpc

/-! A named reservation preserves its full demand descriptor when the native
worker captures and replays a success receipt for an actual Nix result. -/

open Hydra.Agent Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.Store
open Hydra.Agent.Control (DispatchHandle Command Evidence Reply)
open Std.Async Std.Net

private def require (test : Bool) (message : String) : IO Unit := do
  unless test do throw (IO.userError message)

private def withListener (server : _root_.Grpc.Server) (run : UInt16 → IO Unit) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 4
    let .v4 address ← listener.getSockName | throw (IO.userError "expected an IPv4 test listener")
    let peer ← IO.asTask (prio := .dedicated) do
      let next ← listener.accept.asTask
      let socket ← next.block
      try
        (H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor).block
      finally
        socket.close
    try run address.port finally IO.cancel peer
  finally
    listener.close

private def withClient (scope : String) (server : _root_.Grpc.Server) (handle : DispatchHandle)
    (run : (Command → IO Reply) → IO Unit) : IO Unit :=
  withListener server fun port => do
    let channel ← _root_.Grpc.Channel.connectH2c "127.0.0.1" port
    try
      let client : Hydra.Transport.Grpc.UnaryChannel := ⟨← channel.get, channel.host⟩
      let typed := Hydra.Controller.WorkerDispatch.Client.viaGrpc client.call scope
      run fun command => do
        let .ok reply ← typed.send handle command
          | throw (IO.userError "test worker did not return a checked reply")
        return reply
    finally
      _root_.Grpc.Channel.close channel

private def awaitEvidence (call : Command → IO Reply) : IO Evidence := do
  for _ in [:300] do
    match ← call .observe with
    | .observation (some ⟨.active, some (.ok evidence)⟩) => return evidence
    | .observation (some ⟨.active, none⟩) => IO.sleep 20
    | _ => throw (IO.userError "expected an active realization with observable evidence")
  throw (IO.userError "test realization did not report evidence")

private def exercise (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let source := s!"local?root={directory / "store"}"
  let expression := r#"let job = derivation {
    name = "named-native-result"; system = "builtin"; builder = "builtin:buildenv";
    derivations = []; manifest = builtins.toFile "native-leaf" "named";
    allowSubstitutes = false; __contentAddressed = true;
  }; in job.drvPath"#
  let derivation ← IO.Process.run {
    cmd := nix.toString
    args := #["--store", source, "eval", "--raw", "--expr", expression] }
  let expected : LaunchDescriptor.Expected :=
    ⟨"fixture", derivation, "out", none, some "/nix/store", some source, some source⟩
  let work ← IO.ofExcept (LaunchDescriptor.encode expected)
  let demand ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 1⟩]⟩)
  let changedDemand ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 2⟩]⟩)
  let key : Key := ⟨40, 2⟩
  let database := directory / "result.sqlite"
  let store ← ReservedSQLite.openEvidenceStore sqlite database "named-mode" 1
  let some pin := store.lineage | throw (IO.userError "missing reservation history")
  ReservationScope.prepareSQLite sqlite database .evidenced pin
  discard <| SQLiteHistory.query sqlite database
    "INSERT INTO hydra_native_worker_evidenced_scope VALUES (1, randomblob(32));"
  let route : Hydra.Agent.Grpc.RouteAuthority :=
    ⟨ReservationScope.observeSQLite sqlite database .evidenced, 9⟩
  let (_, some scope) ← route.read | throw (IO.userError "missing activation")
  store.reserve key
  let .grant (.recorded (.granted assignment)) ← store.grant key 7 ⟨9, none, demand⟩
    | throw (IO.userError "missing held attempt for named work")
  let handle : DispatchHandle := ⟨key, ⟨7, 9, assignment, demand⟩⟩
  let client : Nix.Client := ⟨nixStore, source⟩
  let selection : NixSelection := ⟨client, client, "/nix/store", ⟨derivation, #[("out", none)]⟩, "out"⟩
  let worker ← openNix store nix (fun descriptor => do
    let (inner, _) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret descriptor)
    let some selected := LaunchDescriptor.resolve (fun _ => some selection) inner
      | throw (IO.userError "reservation selected another derivation")
    return selected) (fun _ => pure false)
  let server := fun executor mode =>
    Hydra.Agent.Grpc.registerEvidenced (_root_.Grpc.Health.register _root_.Grpc.Server.empty)
      executor store.read nix (fun _ => true) (some route) mode
  withClient scope (server worker .exact) handle fun call => do
    require ((← call .bind) == .binding .bound) "the original binding was refused"
    require ((← call .start) == .start .started) "the selected Nix derivation did not start"
    let echo ← awaitEvidence call
    require ((← call (.complete echo)) == .completion .abstained) "the exact mode accepted an outer demand"
    let .pending ← store.read key | throw (IO.userError "an incompatible descriptor changed the ledger")
  let observed ← IO.mkRef (none : Option Evidence)
  withClient scope (server worker .named) handle fun call => do
    let echo ← awaitEvidence call
    observed.set (some echo)
    require ((← call (.complete echo)) == .completion (.decided .committed))
      "the evidenced callback did not commit a named result"
  let some echo ← observed.get | throw (IO.userError "missing completed echo")
  let .terminal (.succeeded bytes) ← store.read key
    | throw (IO.userError "the authority did not retain terminal bytes")
  let some receipt := NativeResult.read handle bytes .named
    | throw (IO.userError "the named result did not decode on its original handle")
  let (artifact, _) ← PublicationEvidence.captureAt nix client ⟨source, "fixture", "/nix/store"⟩ echo.outputPath
  require (receipt.encode == bytes && receipt.result.evidence == echo && receipt.result.artifact == artifact)
    "the terminal receipt did not preserve the actual Nix artifact and exact evidence"
  let crossed := { handle with dispatch.descriptor := changedDemand }
  require (NativeResult.accepts crossed receipt.result .named && (NativeResult.read crossed bytes .named).isNone)
    "the same artifact was accepted as a receipt for a different demand"
  require ((NativeResult.read handle bytes).isNone &&
    (NativeResult.read {handle with dispatch.descriptor := work} bytes .named).isNone)
    "a terminal receipt crossed descriptor modes"
  let cold ← openWorker store (fun _ => throw (IO.userError "historical read attempted to launch"))
    (fun _ => pure false)
  withClient scope (server cold .named) handle fun call => do
    require ((← call (.complete echo)) == .completion (.decided .alreadyCommitted))
      "the empty worker cache could not replay the named result"
    require ((← call (.complete {echo with outputName := "elsewhere"})) == .completion (.decided .conflict))
      "a different output received the historical success"
  withClient scope (server cold .named) crossed fun call => do
    require ((← call (.complete echo)) == .completion .unknown)
      "a different demand replayed the original receipt"
  withClient scope (server cold .exact) handle fun call => do
    require ((← call (.complete echo)) == .completion .unknown) "exact mode accepted the historical named result"
  IO.println "Named completion retained the exact demand and replayed the checked Nix artifact"

def main : List String → IO Unit
  | [sqlite, nix, nixStore, directory] => exercise sqlite nix nixStore directory
  | _ => throw (IO.userError "expected SQLite, Nix, nix-store and a fresh fixture directory")
