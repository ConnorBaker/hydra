import Grpc
import Grpc.Health
import HydraCompletionSQLite.Reserved
import HydraNixExecution.ExecutionAuthority
import HydraNixExecution.LaunchDescriptor
import HydraNixExecution.NativeResult
import HydraWorkerRecoverySQLite.ReservationScope
import HydraWorker.WorkerDispatch.Grant
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import HydraWorkerServer.Grpc
import HydraWorkerLaws.WorkerDispatch.Observation
import HydraWorkerRpcLaws.NamedAuthority.Resolve
import HydraWorkerServerLaws.Grpc
import HydraTestSupport.Assertions

/-! A named reservation preserves its full demand descriptor when the native
worker captures and replays a success receipt for an actual Nix result. -/

open Hydra.Agent Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.Store
open Hydra.Agent.Control (DispatchHandle Command Evidence Reply)
open Std.Async Std.Net
open Hydra.Controller.WorkerDispatch (recover)
open Hydra.TestSupport (require)

private def withListener (handler : H2.StreamHandler) (run : UInt16 → IO Unit) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 4
    let .v4 address ← listener.getSockName | throw (IO.userError "expected an IPv4 test listener")
    let peer ← IO.asTask (prio := .dedicated) (do
      let socket ← Async.ofAsyncTask (← listener.accept.asTask)
      try
        H2.serveTransportAsync (H2.tcpTransportAsync socket) handler
      finally
        socket.close : Async Unit).block
    try run address.port finally IO.cancel peer
  finally
    listener.close

private def withChannel (handler : H2.StreamHandler)
    (run : Hydra.Transport.Grpc.UnaryChannel → IO Unit) : IO Unit :=
  withListener handler fun port => do
    let channel ← _root_.Grpc.Channel.connectH2c "127.0.0.1" port
    try
      run ⟨← channel.get, channel.host⟩
    finally
      _root_.Grpc.Channel.close channel

private def withClient (scope : String) (server : _root_.Grpc.Server) (handle : DispatchHandle)
    (run : (Command → IO Reply) → IO Unit) : IO Unit :=
  withChannel server.handlerFor fun client => do
    let typed := Hydra.Controller.WorkerDispatch.Client.viaGrpc client.call scope
    run fun command => do
      let .ok reply ← typed.send handle command
        | throw (IO.userError "test worker did not return a checked reply")
      return reply

-- Submit one command to the real channel, duplicating its complete frame
-- at the half-close callback. Even the first message must stay unprocessed.
private def duplicateBatch (scope : String) (server : _root_.Grpc.Server) (handle : DispatchHandle)
    (echo : Evidence) : IO Unit := do
  let duplicate : H2.StreamHandler := fun stream headers wire closed sent =>
    (server.handlerFor : H2.StreamHandler) stream headers (if closed then wire ++ wire else wire) closed sent
  withChannel duplicate fun client => do
    let captured ← IO.mkRef (none : Option _root_.Grpc.CallResult)
    let typed := Hydra.Controller.WorkerDispatch.Client.viaGrpc (fun service method bytes => do
      let result ← client.call service method bytes
      captured.set (some result)
      return result) scope
    let .error (.unobserved _) ← typed.send handle (.complete echo)
      | throw (IO.userError "two messages reached the completion interpreter")
    let some response ← captured.get | throw (IO.userError "batch did not return a status")
    require (response.status.code == .invalidArgument && response.message.isEmpty)
      "wrong status for duplicate Complete"

private def lostReply : IO.Error := IO.userError "discard completion response"

-- Keep the actual response outside the client. Its separate decode checks
-- where this cut fell, without issuing a second request to the worker.
private def loseCommit (scope : String) (server : _root_.Grpc.Server) (handle : DispatchHandle)
    (echo : Evidence) : IO Unit :=
  withChannel server.handlerFor fun client => do
    let captured ← IO.mkRef (none : Option _root_.Grpc.CallResult)
    let interrupted := Hydra.Controller.WorkerDispatch.Client.viaGrpc (fun service method bytes => do
      captured.set (some (← client.call service method bytes))
      throw lostReply) scope
    let .error (.unobserved why) ← interrupted.send handle (.complete echo)
      | throw (IO.userError "lost reply was observed")
    let monitor : BaseIO (Except Control.Failure Reply) := captured.get >>= fun
      | some value =>
        let checked := Hydra.Controller.WorkerDispatch.Client.viaGrpc (fun _ _ _ => pure value) scope
        checked.send handle (.complete echo)
      | none => pure (.error (.unobserved lostReply))
    let .ok (.completion (.decided .committed)) ← monitor
      | throw (IO.userError "masked response was not a checked commit")
    require (why.toString == lostReply.toString) "unexpected post-response failure"

-- A fresh peer ends this stream with UNAVAILABLE. The original response,
-- when present, is inspected locally and never written to the caller.
private def unavailable (scope : String) (server : _root_.Grpc.Server) (handle : DispatchHandle)
    (echo : Evidence) (forward : Bool) : IO Unit := do
  let retained ← IO.mkRef (#[] : Array H2.StreamResponse)
  let peer := Hydra.Controller.WorkerDispatch.Client.Completion.Unavailable.peer server forward
    fun response => retained.modify (·.push response)
  withChannel peer fun client => do
    let returned ← IO.mkRef (#[] : Array _root_.Grpc.CallResult)
    let typed := Hydra.Controller.WorkerDispatch.Client.viaGrpc (fun service method bytes => do
      let result ← client.call service method bytes
      returned.modify (·.push result)
      return result) scope
    let .error (.unobserved why) ← typed.send handle (.complete echo)
      | throw (IO.userError "unavailability mistaken for a worker refusal or answer")
    let #[result] ← returned.get | throw (IO.userError "missing unique client status")
    require (result.status.code == .unavailable && result.message.isEmpty &&
      result.status.message == "completion interrupted" &&
      why.toString == "gRPC worker call failed: completion interrupted")
      s!"unexpected unavailable response: {why}"
  unless forward do
    require (← retained.get).isEmpty "early interruption recorded a callback"
    return
  let #[original] ← retained.get | throw (IO.userError "missing unique intercepted response")
  require original.finished "callback did not finish"
  let checked ← Hydra.Transport.Grpc.unaryResult _root_.Grpc.Message.defaultMaxMsgSize
    ⟨original.headers, original.trailers, original.body, none⟩
  let monitor := Hydra.Controller.WorkerDispatch.Client.viaGrpc (fun _ _ _ => pure checked) scope
  let .ok (.completion (.decided .committed)) ← monitor.send handle (.complete echo)
    | throw (IO.userError "intercepted callback did not commit this evidence")

private def awaitEvidence (call : Command → IO Reply) : IO Evidence := do
  for _ in [:300] do
    match ← call .observe with
    | .observation (some ⟨.active, some (.ok evidence)⟩) => return evidence
    | .observation (some ⟨.active, none⟩) => IO.sleep 20
    | _ => throw (IO.userError "expected an active realization with observable evidence")
  throw (IO.userError "test realization did not report evidence")

-- A second authority issues the same handle under the same activation.
-- Its own read cannot replay the result. Deliberately substituting a read
-- from the completed history breaks that guarantee at the registration API.
private def checkReadOrigin (sqlite database nix : System.FilePath) (scope identity : String)
    (handle : DispatchHandle) (echo : Evidence)
    (foreignRead : Key → IO (Hydra.Completion.Observation (Evidenced.Decision ByteArray))) :
    IO Unit := do
  let other ← ReservedSQLite.openEvidenceStore sqlite database "named-mode" 1
  let some pin := other.lineage | throw (IO.userError "missing independent history")
  require (pin.identity != identity) "independent history reused the original identity"
  ReservationScope.prepareSQLite sqlite database .evidenced pin
  discard <| SQLiteHistory.query sqlite database
    s!"INSERT INTO hydra_native_worker_evidenced_scope VALUES (1, X'{scope}');"
  let dispatch := handle.dispatch
  other.reserve handle.key
  let .grant (.recorded (.granted stamp)) ← other.grant handle.key dispatch.operation
      ⟨dispatch.claimant, none, dispatch.descriptor⟩
    | throw (IO.userError "independent grant failed")
  require (stamp == dispatch.assignment) "independent dispatch mismatch"
  let route : Hydra.Agent.Grpc.RouteAuthority :=
    ⟨ReservationScope.observeSQLite sqlite database .evidenced, dispatch.claimant⟩
  let worker ← openWorker other (fun _ => throw (IO.userError "unexpected launch")) (fun _ => pure false)
  let listen := fun read =>
    Hydra.Agent.Grpc.registerEvidenced (_root_.Grpc.Health.register _root_.Grpc.Server.empty)
      worker read nix (fun _ => true) (some route) .named
  withClient scope (listen other.read) handle fun call => do
    require ((← call (.complete echo)) == .completion .unknown) "fresh history recognized a foreign result"
  withClient scope (listen foreignRead) handle fun call => do
    require ((← call (.complete echo)) == .completion (.decided .alreadyCommitted))
      "crossed-read control did not reproduce the misattribution"
  let .pending ← other.read handle.key | throw (IO.userError "independent decision changed")
  require ((← other.dispatch handle.key) == some dispatch) "independent grant disappeared"

private def exercise (sqlite nix nixStore directory : System.FilePath) (intercept : Bool) : IO Unit := do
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
  let proposal : Hydra.GrantProposal.Call UInt64 UInt64 String := ⟨key, 7, ⟨9, none, demand⟩⟩
  let .granted original ← recover store proposal | throw (IO.userError "original lookup failed")
  require (original.handle == handle) "lookup changed the original dispatch"
  let client : Nix.Client := ⟨nixStore, source⟩
  let selection : NixSelection := ⟨client, client, "/nix/store", ⟨derivation, #[("out", none)]⟩, "out"⟩
  let worker ← openNix store nix (fun descriptor => do
    let (inner, _) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret descriptor)
    let some selected := LaunchDescriptor.resolve (fun _ => some selection) inner
      | throw (IO.userError "reservation selected another derivation")
    return selected) (fun _ => pure false)
  let serve := fun (authority : ReservedStore (Decision := Evidenced.Decision ByteArray)) executor mode =>
    Hydra.Agent.Grpc.registerEvidenced (_root_.Grpc.Health.register _root_.Grpc.Server.empty)
      executor authority.read nix (fun _ => true) (some route) mode
  let actor ← IO.ofExcept (WorkerInstance.parse "completion-fixture")
  let audience : NamedAuthority.Route := ⟨pin.identity, scope, 9⟩
  let reads ← IO.mkRef 0
  let warm := fun (authority : ReservedStore (Decision := Evidenced.Decision ByteArray)) executor =>
    let observed := {route with read := do reads.modify (· + 1); route.read}
    let base := _root_.Grpc.Health.register _root_.Grpc.Server.empty
    let control := Hydra.Agent.Grpc.registerEvidenced base executor authority.read nix
      (fun _ => true) (some observed) .named
    let checked := Hydra.Agent.Grpc.RouteCheck.registerInstance control executor.ledgerIdentity observed actor
    let readback : NamedAuthority.ManagedAdmission.At audience :=
      ⟨fun _ _ _ => pure .refused, fun _ _ _ => pure none⟩
    NamedAuthority.ManagedAdmission.Grpc.register checked readback
  let server := serve store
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
    let .pending ← store.read key | throw (IO.userError "cached result was a terminal commit")
  let some echo ← observed.get | throw (IO.userError "missing completed echo")
  -- Same typed failure and diagnostic before submission, while the original grant is still runnable.
  let early := Hydra.Controller.WorkerDispatch.Client.viaGrpc (fun _ _ _ => throw lostReply) scope
  let .error (.unobserved why) ← early.send original.handle (.complete echo)
    | throw (IO.userError "the pre-submission cut returned an answer")
  require (why.toString == lostReply.toString) "unexpected pre-submission failure"
  let .pending ← store.read key | throw (IO.userError "pre-submission cut changed the decision")
  require ((← store.dispatch key) == some original.handle.dispatch) "missing dispatch after early cut"
  duplicateBatch scope (warm store worker) original.handle echo
  require ((← reads.get) == 0) "duplicate Complete entered the route guard"
  let .pending ← store.read key | throw (IO.userError "duplicate Complete changed the decision")
  require ((← store.dispatch key) == some original.handle.dispatch) "lost dispatch after duplicate"
  if intercept then
    unavailable scope (warm store worker) original.handle echo false
    require ((← reads.get) == 0) "unavailable peer entered the guard before forwarding"
    let fresh ← ReservedSQLite.openEvidenceStore sqlite database "named-mode" 1
    let .pending ← fresh.read key | throw (IO.userError "early unavailability changed the decision")
    let .granted same ← recover fresh proposal | throw (IO.userError "lost original grant")
    require (same.handle == original.handle && (← fresh.dispatch key) == some original.handle.dispatch)
      "early unavailability lost the dispatch"
    unavailable scope (warm store worker) original.handle echo true
  else
    loseCommit scope (warm store worker) original.handle echo
  require ((← reads.get) == 1) "single Complete did not enter the expected guard once"
  let store ← ReservedSQLite.openEvidenceStore sqlite database "named-mode" 1
  require (store.lineage.map (·.identity) == some pin.identity && (← store.dispatch key).isNone)
    "replacement lost the history or still advertised the completed dispatch"
  let .granted restored ← recover store proposal | throw (IO.userError "historical lookup failed")
  require (restored.handle == original.handle) "historical lookup changed the dispatch"
  let .refused _ ← recover store {proposal with request.descriptor := changedDemand}
    | throw (IO.userError "a changed demand recovered the grant")
  let server := serve store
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
  for other in [{handle with request := handle.request + 1}, {handle with generation := handle.generation + 1},
      {handle with operation := handle.operation + 1}, {handle with claimant := handle.claimant + 1},
      {handle with assignment := handle.assignment + 1}] do
    require ((NativeResult.read other bytes .named).isNone) "receipt crossed immutable grant coordinates"
  require ((NativeResult.read handle bytes).isNone &&
    (NativeResult.read {handle with dispatch.descriptor := work} bytes .named).isNone)
    "a terminal receipt crossed descriptor modes"
  let cold ← openWorker store (fun _ => throw (IO.userError "historical read attempted to launch"))
    (fun _ => pure false)
  withClient scope (warm store cold) restored.handle fun call => do
    require ((← call (.complete echo)) == .completion (.decided .alreadyCommitted))
      "the empty worker cache could not replay the named result"
    require ((← call (.complete {echo with outputName := "elsewhere"})) == .completion (.decided .conflict))
      "a different output received the historical success"
  require ((← reads.get) == 3) "cold confirmation and conflict did not each enter the route guard"
  -- Distinguish the instance-aware registration from ordinary WorkerRoute.Check.
  let challenge := fun instanceId =>
    withListener (warm store cold).handlerFor fun port => do
      let accepted ← Hydra.Agent.Grpc.RouteCheck.clientInstance ⟨"127.0.0.1", port, 5000⟩ audience instanceId
      require (accepted == (instanceId == actor)) "unexpected worker instance challenge result"
  challenge (← IO.ofExcept (WorkerInstance.parse "other-worker"))
  require ((← reads.get) == 3) "wrong worker instance entered the route guard"
  challenge actor
  require ((← reads.get) == 4) "matching worker instance did not check the route once"
  withClient scope (server cold .named) crossed fun call => do
    require ((← call (.complete echo)) == .completion .unknown)
      "a different demand replayed the original receipt"
  withClient scope (server cold .exact) handle fun call => do
    require ((← call (.complete echo)) == .completion .unknown) "exact mode accepted the historical named result"
  checkReadOrigin sqlite (directory / "independent.sqlite") nix scope pin.identity handle echo store.read
  IO.println "Named completion retained the exact demand and replayed the checked Nix artifact"

def main : List String → IO Unit
  | [sqlite, nix, nixStore, directory] => do
    exercise sqlite nix nixStore directory false
    exercise sqlite nix nixStore (System.FilePath.mk directory / "peer") true
  | _ => throw (IO.userError "expected SQLite, Nix, nix-store and a fresh fixture directory")
