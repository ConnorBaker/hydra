import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityPostgres.Managed
import HydraSqlApi.Batch
import HydraWorkerRpc.NamedAuthority.Managed.Codec
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraWorkerRpcLaws.NamedAuthority.Managed.Codec
import HydraWorkerRpcLaws.NamedAuthority.ManagedAdmission

/-! Run the typed admission exchange on a loopback listener backed by the
protected managed PostgreSQL writer. A discarded reply stays ambiguous
at the caller while the original admission remains charged. -/

open Std.Net Std.Async
open Lean (Json toJson)
open Hydra.Agent (WorkerInstance)
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (ExecutionIdentity)
open Hydra.Agent.NamedAuthority (ManagedAdmission Route)
open Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc
open Hydra.Completion
open Hydra.Controller.WarmPool.Postgres
open Hydra.Sql.Postgres (Transaction transactionOn)

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def reject (action : IO α) (message : String) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError message)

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

private inductive ReplyCut where
  | deliver
  | discardNext
  | repeatDiscarded

private def cutResponse (server : _root_.Grpc.Server) (cut : IO.Ref ReplyCut)
    (saved : IO.Ref (Option H2.StreamResponse)) : H2.StreamHandler :=
  fun stream headers bytes closed alreadySent => do
    if closed then
      require (headers.any fun field =>
        field.name == _root_.Grpc.Metadata.ascii "grpc-accept-encoding" &&
          field.value == _root_.Grpc.Metadata.ascii "identity,gzip") "unexpected offered reply codec"
    let response ← (server.handlerFor : H2.StreamHandler) stream headers bytes closed alreadySent
    if !closed || response.body.isEmpty then return response
    match ← cut.get with
    | .deliver => return response
    | .discardNext =>
      saved.set (some response)
      cut.set .deliver
      return { headers := _root_.Grpc.Metadata.trailersOnly (.unavailable "fixture withheld committed reply") }
    | .repeatDiscarded =>
      cut.set .deliver
      let some old ← saved.get | throw (IO.userError "missing saved admission reply")
      return old

private def config : Config :=
  ⟨"", String.ofList (List.replicate 64 'c'), "fleet", #[⟨"cpu", 2⟩],
    String.ofList (List.replicate 64 'a'), #[19]⟩

-- The mount itself must reject a port opened at any other route.
example (port : ManagedAdmission.At (config.route 19)) : Grpc.Server := by
  fail_if_success
    exact register Grpc.Server.empty (route := {config.route 19 with history := config.scope}) port
  fail_if_success
    exact register Grpc.Server.empty (route := {config.route 19 with scope := config.wireHistory}) port
  fail_if_success
    exact register Grpc.Server.empty (route := config.route 20) port
  exact register Grpc.Server.empty port

example (port : ManagedAdmission.At (config.route 19)) (command : RoutedCommand (config.route 19))
    (_crossed : RoutedCommand {config.route 19 with history := config.scope}) : IO (Response command.val) := by
  fail_if_success
    let _ := dispatch port _crossed
  exact dispatch port command

private def checkCodec (route : Route) (command : Command) : IO Unit := do
  let nonce := ByteArray.mk (Array.replicate 32 42)
  let request := encodeRequest nonce route command
  let (_, decoded) ← IO.ofExcept (decodeAt route request)
  require (decoded.val == command) "changed canonical admission command"
  let changed := {command.occurrence with occurrence := "wrong-occurrence"}
  let crossed := hydra_authority_v1.ManagedAdmissionReply.encode
    ⟨request, 5, changed.boundary, changed.occurrence⟩
  require (!(decodeReply nonce route {command with operation := .readLaunchable} crossed).isOk)
    "accepted a reply with a changed occurrence"
  let readCommand := {command with operation := .readLaunchable}
  let exact := hydra_authority_v1.ManagedAdmissionReply.encode
    ⟨encodeRequest nonce route readCommand, 5, changed.boundary, changed.occurrence⟩
  require (!(decodeReply nonce route readCommand exact).isOk)
    "accepted a wrong occurrence with a correct request echo"
  let duplicate := Proto.Wire.encodeString request 7 command.worker.text
  require (!(decodeRequest route duplicate).isOk) "accepted a repeated instance field"

private def exercise (tx : Transaction) : IO Unit := do
  let c ← Managed.provision tx config
  let pool ← Managed.reopen tx c 19
  let ledger ← Managed.openLedger tx c
  let route := c.route 19
  let actor ← IO.ofExcept (WorkerInstance.parse "current")
  let other ← IO.ofExcept (WorkerInstance.parse "other")
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"exact work", #[⟨"cpu", 1⟩]⟩)
  let handle : DispatchHandle := ⟨⟨1, 1⟩, ⟨7, route.claimant, 0, descriptor⟩⟩
  let occurrence : ExecutionIdentity := ⟨"fixture-boundary", "1-1-0"⟩
  checkCodec route ⟨.claim, actor, handle, occurrence⟩
  pool.store.reserve handle.key
  let .grant (.recorded (.granted 0)) ← pool.store.grant handle.key 7 ⟨route.claimant, none, descriptor⟩
    | throw (IO.userError "missing held grant")
  let invocations ← IO.mkRef (#[] : Array Command)
  let port ← Managed.reopenAdmission tx c 19
  let counted : ManagedAdmission.At route := {
    claim := fun a h i => do
      invocations.modify (·.push ⟨.claim, a, h.val, i⟩)
      port.claim a h i
    readLaunchable := fun a h i => do
      invocations.modify (·.push ⟨.readLaunchable, a, h.val, i⟩)
      port.readLaunchable a h i
  }
  let cut ← IO.mkRef ReplyCut.deliver
  let saved ← IO.mkRef (none : Option H2.StreamResponse)
  serve (cutResponse (register _root_.Grpc.Server.empty counted) cut saved) fun listenPort => do
    let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", listenPort, 3000⟩
    let remote := client endpoint
    let claim := fun worker => remote.claimAt route worker handle occurrence
    let read := fun worker => remote.readLaunchableAt route worker handle occurrence
    require ((← claim actor) == .refused) "closed gate acquired a claim through RPC"
    ledger.reopen 19 actor
    require ((← claim other) == .refused && (← read actor).isNone)
      "obsolete instance acquired a claim or unconsumed entry appeared"
    let before ← invocations.get
    reject (remote.claimAt {route with scope := route.history} actor handle occurrence)
      "crossed route qualified through RPC"
    let nonce := ByteArray.mk (Array.replicate 32 17)
    let legacy := Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route
      (.claim ⟨1, 1, 7, route.claimant, 0, descriptor⟩ occurrence.boundary occurrence.occurrence)
    let legacyReply ← endpoint.callBefore (← endpoint.deadline) "hydra.authority.v1.ManagedAuthority" "Invoke" legacy
    let wrongSchema ← endpoint.callBefore (← endpoint.deadline) service method legacy
    require (legacyReply.status.code == .unimplemented && wrongSchema.status.code == .invalidArgument &&
      (← invocations.get) == before) "legacy or crossed-route request reached the admission port"

    cut.set .discardNext
    reject (claim actor) "discarded claim was observed as success or refusal"
    require ((← invocations.get) == before.push ⟨.claim, actor, handle, occurrence⟩ &&
      (← pool.readInstance handle.key handle.dispatch occurrence) == some actor)
      "missing association between the lost reply and the protected admission"
    cut.set .repeatDiscarded
    reject (claim actor) "old acquisition was returned to a new invocation"
    require ((← claim actor) == .alreadyClaimed) "retry acquired the original permission"
    let some observed ← read actor | throw (IO.userError "exact retained occurrence unavailable")
    have _ : observed.val = occurrence := observed.property
    require ((← read other).isNone &&
      (← remote.readLaunchableAt route actor handle {occurrence with occurrence := "other"}).isNone)
      "protected read crossed the instance or occurrence"
    let .claimed ← pool.journal.retire handle.key handle.dispatch
      | throw (IO.userError "lost the original managed claim during retirement")
    require ((← read actor).isNone && (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)] &&
      (← pool.readInstance handle.key handle.dispatch occurrence) == some actor)
      "retirement opened physical entry or erased the historical hold"

    let fresh := {handle with key := ⟨2, 1⟩}
    let freshOccurrence := {occurrence with occurrence := "2-1-0"}
    pool.store.reserve fresh.key
    let .grant (.recorded (.granted 0)) ← pool.store.grant fresh.key 7 ⟨route.claimant, none, descriptor⟩
      | throw (IO.userError "missing second held grant")
    require ((← remote.claimAt route actor fresh freshOccurrence) == .acquired &&
      (← remote.readLaunchableAt route actor fresh freshOccurrence).isSome)
      "a fresh exact admission could not be observed"

private def freeLoopbackPort : IO UInt16 := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    return (← socket.getSockName).port
  finally
    socket.close

private def exerciseInstalled (tx : Transaction) (command : String)
    (serviceFile configFile : System.FilePath) : IO Unit := do
  let offered := { config with claimants := #[19, 20] }
  let port ← freeLoopbackPort
  let host := "127.0.0.1"
  let writeConfig := fun (c : Config) => IO.FS.writeFile configFile (Json.mkObj [
    ("postgres", Json.mkObj [("service", toJson "fixture"), ("serviceFile", toJson serviceFile)]),
    ("history", toJson c.history), ("wireHistory", toJson c.wireHistory),
    ("scope", toJson c.scope), ("pool", toJson c.pool), ("resourceLimits", toJson c.limits),
    ("claimants", toJson c.claimants), ("claimant", toJson (19 : UInt64)),
    ("host", toJson host), ("port", toJson port.toNat)]).compress
  let launch : IO.Process.SpawnArgs := {
    cmd := command, args := #[configFile.toString]
    env := #[("PGDATABASE", some "ignored-database"), ("PGUSER", some "ignored-user")]
  }
  let rejectsStartup := fun candidate diagnostic => do
    writeConfig candidate
    let result ← IO.Process.output launch
    require (result.exitCode != 0 && result.stderr.contains diagnostic)
      s!"unexpected managed admission startup result ({result.stderr})"
  rejectsStartup { offered with history := String.ofList (List.replicate 32 'b') }
    "relation \"hydra_resource_reserved.pool\" does not exist"
  require ((← tx "SELECT to_regnamespace('hydra_resource_reserved') IS NULL" true) == "t")
    "managed listener provisioned an empty writer"
  let c ← Managed.provision tx offered
  rejectsStartup { c with scope := c.wireHistory } "missing, changed or superseded warm fleet"
  let ledger ← Managed.openLedger tx c
  let actor ← IO.ofExcept (WorkerInstance.parse "fixture-worker")
  let peer ← IO.ofExcept (WorkerInstance.parse "fixture-peer")
  ledger.reopen 19 actor
  ledger.reopen 20 peer
  let pool ← Managed.reopen tx c 19
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"exact work", #[⟨"cpu", 1⟩]⟩)
  let reserve := fun (handle : DispatchHandle) => do
    pool.store.reserve handle.key
    let .grant (.recorded (.granted 0)) ← pool.store.grant handle.key handle.dispatch.operation
        ⟨handle.dispatch.claimant, none, descriptor⟩ | throw (IO.userError "missing held fixture grant")
  let handle : DispatchHandle := ⟨⟨1, 1⟩, ⟨7, 19, 0, descriptor⟩⟩
  let other : DispatchHandle := ⟨⟨2, 1⟩, ⟨7, 20, 0, descriptor⟩⟩
  reserve handle
  reserve other
  writeConfig c
  let child ← IO.Process.spawn launch
  try
    let route : Route := ⟨c.wireHistory, c.scope, 19⟩
    let occurrence : ExecutionIdentity := ⟨"fixture-boundary", "1-1-0"⟩
    let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨host, port, 3000⟩
    let remote := client endpoint
    let read := remote.readLaunchableAt route actor handle occurrence
    let probe := (client {endpoint with timeoutMs := 250}).readLaunchableAt route actor handle occurrence
    let mut ready := false
    for _ in [:100] do
      if let .ok none ← probe.toBaseIO then
        ready := true
        break
      if (← child.tryWait).isSome then throw (IO.userError "managed listener exited before readiness")
      IO.sleep 25
    require ready "managed listener did not observe the pending grant"
    let rejectRoute := fun submitted worker grant message => do
      let nonce := ByteArray.mk (Array.replicate 32 17)
      let request := encodeRequest nonce submitted ⟨.claim, worker, grant, occurrence⟩
      let reply ← endpoint.callBefore (← endpoint.deadline) service method request
      require (reply.status.code == .invalidArgument && reply.message.isEmpty) message
    rejectRoute {route with scope := route.history} actor handle
      "crossed scope reached installed claimant"
    rejectRoute {route with claimant := 20} peer other
      "registered peer reached installed claimant"
    let .unrecorded ← pool.journal.read other.key other.dispatch
      | throw (IO.userError "installed listener claimed another worker's permission")
    require ((← remote.claimAt route actor handle occurrence) == .acquired &&
      (← remote.claimAt route actor handle occurrence) == .alreadyClaimed && (← read).isSome &&
      (← pool.readInstance handle.key handle.dispatch occurrence) == some actor)
      "installed listener did not retain the exact admitted occurrence"
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

def main : List String → IO Unit
  | [psql] => exercise (transactionOn { cmd := psql })
  | [psql, command, serviceFile, configFile] =>
    exerciseInstalled (transactionOn { cmd := psql }) command serviceFile configFile
  | _ => throw (IO.userError "expected the PostgreSQL client for a fresh disposable database")
