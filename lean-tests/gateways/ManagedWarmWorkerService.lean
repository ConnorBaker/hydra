import HydraDeliveryNix.Store.NamedReceipt.Receiver
import HydraDeliveryPostgres.NamedDelivery.Journal
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraDeliveryPostgres.NamedDelivery.Managed.GroupIssue
import HydraDeliveryFiles.NamedDelivery.Files
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed.Intake
import HydraElasticityPostgres.Managed
import HydraNixExecution.NativeResult
import HydraNixExecution.NixExecutionBoundary.SystemdUnit
import HydraPlacementRpc.Grpc.Generated
import HydraPlacementRpc.Grpc.UploadGenerated
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgres.RegistrationAdmission
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service
import HydraStore.PublicationEvidence
import HydraTransport.Grpc
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraPlacementRpcLaws.Grpc
import HydraWorkerRpcLaws.NamedAuthority.Resolve
import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import HydraDeliveryPostgresLaws.NamedDelivery.Journal
import HydraDeliveryPostgresLaws.NamedDelivery.Managed
import HydraElasticityPostgresLaws.Managed.Registration
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedRealizationConsumer
import HydraQueuePostgresLaws.RegistrationAdmission
import HydraTestSupport.Assertions

/-! Drive the packaged warm worker and its detached entry over gRPC and
PostgreSQL. The stock mode uses a real guest service and Nix store. The
default mode runs against fixtures for the manager and store commands. -/

open Lean (FromJson Json toJson)
open Hydra Hydra.Agent Hydra.Agent.ExecutionBoundary Hydra.Completion
open Hydra.Agent.Control (Command DispatchHandle Evidence Reply)
open Hydra.Controller.WarmPool.Postgres
open Hydra.Controller.WorkerDispatch (ScopedTransport)
open Std.Async Std.Net
open Hydra.TestSupport (require)

private def await (check : IO Bool) (why : String) : IO Unit := do
  for _ in [:1000] do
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

private def proposal (pool : Managed.Pool) (key : Key) (result : Evidence) : IO DispatchHandle := do
  let work ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"fixture", result.derivationPath, result.outputName, some result.outputPath, some "/nix/store",
      some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 1⟩]⟩)
  pool.store.reserve key
  let .grant (.recorded (.granted assignment)) ← pool.store.grant key 3 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing warm reservation grant")
  return ⟨key, ⟨3, 19, assignment, descriptor⟩⟩

private def settings (postgres : Hydra.Sql.Postgres.ServiceTarget) (fleet : Config)
    (directory : System.FilePath) (port : UInt16) (system : String) : Json :=
  .mkObj [
    ("postgres", toJson postgres), ("history", toJson fleet.history), ("wireHistory", toJson fleet.wireHistory),
    ("scope", toJson fleet.scope), ("pool", toJson fleet.pool), ("resourceLimits", toJson fleet.limits),
    ("claimants", toJson fleet.claimants), ("claimant", toJson (19 : UInt64)), ("host", "0.0.0.0"),
    ("port", toJson port.toNat), ("directory", toJson directory),
    ("launchScopes", .arr #[.mkObj [("key", "fixture"), ("systems", toJson #[system])]])]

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

-- Keep the physical join and logical completion as different observations.
-- A successful but still pending occurrence must hold its original charge.
private def completeHeld (pool : Managed.Pool) (boundary : Boundary) (handle : DispatchHandle)
    (call : Command → IO Reply) (echo : Evidence) (complete : Option (IO Unit) := none) :
    IO (ByteArray × NativeResult.Receipt handle .named) := do
  let identity := boundary.identity handle
  let some journal := pool.journal.managed | throw (IO.userError "missing warm journal")
  await (do
    return (← call .observe) == .observation (some ⟨.active, some (.ok echo)⟩))
    "the worker did not observe the checked joined output"
  require ((← boundary.recoverResult handle).isSome &&
    (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)])
    "the joined result lacked its original pending hold"
  let some joined ← boundary.retire handle
    | throw (IO.userError "the detached action has no retained local join")
  require (joined.identity == identity) "the local join was for another occurrence"
  if let some finish := complete then finish
  else
    require ((← call (.complete echo)) == .completion (.decided .committed))
      "named completion did not commit the checked receipt"
  let .terminal (.succeeded bytes) ← pool.store.read handle.key
    | throw (IO.userError "missing retained named evidence")
  let some receipt := NativeResult.read handle bytes .named
    | throw (IO.userError "retained bytes do not belong to the exact grant")
  require (receipt.result.evidence == echo && receipt.encode == bytes)
    "retained evidence changed"
  await (do return (← pool.store.held).isEmpty) "worker did not reconcile the joined held occurrence"
  let some retired ← journal.read handle
    | throw (IO.userError "release erased the exact claim")
  require (retired.identity == identity &&
    retired.quiescence == some joined.evidence) "release lacked the exact joined witness"
  return (bytes, receipt)

private def replay (pool : Managed.Pool) (handle : DispatchHandle)
    (call : Command → IO Reply) (echo : Evidence) (original : ByteArray) : IO Unit := do
  require ((← call (.complete echo)) == .completion (.decided .alreadyCommitted))
    "replacement failed to replay the original receipt without Bind or Start"
  require ((← call (.complete {echo with outputName := "other"})) == .completion (.decided .conflict))
    "replacement accepted a changed echo"
  let .terminal (.succeeded bytes) ← pool.store.read handle.key
    | throw (IO.userError "replacement lost retained evidence")
  require (bytes == original && (← pool.store.held).isEmpty) "replacement changed receipt or hold"

private structure HistoricalQuery where
  reader : Controller.NamedRealizationConsumer.Postgres.ManagedObservation.Reader
  item : Controller.RealizationHandoff.SelectedIntent
  call : ResourceReservedPostgres.Decision.Call

-- Prepare only the registration and its expected first proposal. The
-- command must make the original grant on this ledger, including when
-- the subsequent Start is refused by a stale worker.
open Hydra.Controller Hydra.Controller.DurableQueue PostgresAdmission.Identity in
private def enroll (tx : Hydra.Sql.Postgres.Transaction) (pool : Managed.Pool)
    (fleet : Controller.WarmPool.Postgres.Config) (drv : String := derivation) (out : String := output)
    (installed : Option RegistrationOrigin := none) :
    IO (DispatchHandle × RegistrationOrigin × HistoricalQuery) := do
  let some pin := pool.store.lineage | throw (IO.userError "missing managed ledger")
  let origin ← match installed with
    | some origin => pure origin
    | none => freshOrigin
  let c : PostgresAdmission.Identity.Config := ⟨pin, origin, fleet.pool, fleet.limits, #[], none, none⟩
  discard <| PostgresJobsetRunRegistry.openWith tx
  let registry ← PostgresRealizationRegistration.openWith tx firstRealization lastRealization
  if installed.isNone then
    provisionSource tx c
    provisionLedger tx tx c .managedWarm
    provisionCaller tx tx c .managedWarm
    provisionEnrollment tx tx c .managedWarm
    HeldRound.Postgres.Cursor.provision tx pin fleet.pool fleet.limits
      #[NamedRealizationConsumer.Postgres.ManagedWarm.role 19] .managedWarm
  let work ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"fixture", drv, "out", some out, some "/nix/store", some "local", some "local"⟩)
  let demand : Array ResourceReservation.Charge := #[⟨"cpu", 1⟩]
  let evidence := (Json.mkObj [("placements", toJson #[Json.mkObj [
    ("id", "local"), ("worker", "worker"), ("claimant", "19"), ("operation", "3"),
    ("descriptor", toJson work), ("demand", toJson demand)]])]).compress.toUTF8
  let intent : RealizationHandoff.SelectedIntent := ⟨⟨⟨1, 0⟩, ["build"], "out"⟩, 0, evidence⟩
  let .registered key ← registry.ensure intent | throw (IO.userError "missing selected realization")
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, demand⟩)
  let call : ResourceReservedPostgres.Decision.Call := ⟨key, 3, ⟨19, none, descriptor⟩⟩
  retainUsing .managedWarm tx tx c call ⟨.realization intent, "local", "worker"⟩
  let read : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    unless ro do throw (IO.userError "write during observation")
    tx sql true
  return (⟨key, ⟨3, 19, 0, descriptor⟩⟩, c.origin, ⟨⟨read, read, c⟩, intent, call⟩)

private def schedulerConfig (postgres : Hydra.Sql.Postgres.ServiceTarget) (fleet : Config)
    (port : UInt16) (source : Option Controller.DurableQueue.RegistrationOrigin) : Json :=
  let destination := Json.mkObj [("host", "127.0.0.1"), ("port", toJson port.toNat),
    ("claimant", toJson (19 : UInt64))]
  let extra := match source with
    | none => []
    | some o => [
        ("registry", toJson postgres), ("worker", toJson "worker"), ("admissionBatch", toJson (1 : Nat)),
        ("evaluationOrigin", toJson o.evaluation), ("realizationOrigin", toJson o.realization)]
  Json.mkObj (extra ++ [
    ("postgres", toJson postgres), ("history", toJson fleet.history), ("wireHistory", toJson fleet.wireHistory),
    ("scope", toJson fleet.scope), ("pool", toJson fleet.pool), ("resourceLimits", toJson fleet.limits),
    ("claimants", toJson fleet.claimants), ("profile", "fixture"), ("realizationBatch", toJson (2 : Nat)),
    ("route", destination)])

private def withPoller (scheduler config : System.FilePath) (use : IO Unit) : IO Unit := do
  let proc ← IO.Process.spawn {
    cmd := scheduler.toString, args := #["schedule-managed-warm", config.toString]
    env := #[("PATH", some "")] }
  try
    use
    require (← proc.tryWait).isNone "managed scheduler stopped polling"
    proc.kill (force := false)
    await (do return (← proc.tryWait).isSome) "scheduler did not handle SIGTERM"
    require ((← proc.wait) == 0) "managed scheduler did not shut down cleanly"
  finally
    if (← proc.tryWait).isNone then proc.kill
    discard <| proc.wait

-- Hold one writer's cursor past multiple polls of the other writer.
-- A driver that starts another pass on each timer tick piles up waiters.
private def withPausedCursor (db : Hydra.Sql.Postgres.Service) (use : IO Unit) : IO Unit := do
  let args ← db.client
  let locker ← IO.Process.spawn {args with
    stdin := .piped, stdout := .piped
    args := args.args ++ #["--no-psqlrc", "--quiet", "--set", "ON_ERROR_STOP=1", "--file", "-"]}
  let waiting := db.transaction "SELECT count(*) FROM pg_locks
    WHERE database = (SELECT oid FROM pg_database WHERE datname = current_database())
      AND relation = 'hydra_resource_reserved.registration_cursor'::regclass AND NOT granted" true
  try
    locker.stdin.putStr "BEGIN; LOCK TABLE hydra_resource_reserved.registration_cursor;\n\\echo paused\n"
    locker.stdin.flush
    require ((← locker.stdout.getLine).trimAscii == "paused") "cursor did not pause"
    await (do return (← waiting) == "1") "idle scheduler did not return to its cursor"
    use
    require ((← waiting) == "1") "overlapping or abandoned registration sweep"
    locker.stdin.putStr "ROLLBACK;\n\\q\n"
    locker.stdin.flush
    require ((← locker.wait) == 0) "cursor did not resume"
  finally
    if (← locker.tryWait).isNone then locker.kill
    discard <| locker.wait

-- Identical operation, claimant and request numbers on independent
-- histories. Only the second writer has an admitted worker.
open Controller.NamedRealizationConsumer.Postgres.ManagedObservation in
private def polling (psql service profile directory scheduler : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let dir := directory / "execution"
  discard <| Boundary.openNew dir
  let port ← unusedPort
  let actor ← IO.ofExcept (WorkerInstance.parse "serving")
  let stale ← IO.ofExcept (WorkerInstance.parse "stale")
  let setup := fun (name : String) (tag : Char) => do
    let postgres : Hydra.Sql.Postgres.ServiceTarget := ⟨name, profile⟩
    let db := postgres.connection psql
    let tx := db.transaction
    let fleet ← Managed.provision tx ⟨"", String.ofList (List.replicate 64 tag), "warm",
      #[⟨"cpu", 1⟩], String.ofList (List.replicate 64 'a'), #[19]⟩
    let pool ← Managed.reopen tx fleet 19
    let (handle, origin, query) ← enroll tx pool fleet
    let id : Controller.ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
    Controller.ExecutorDirectory.Postgres.provision tx id
    let provider ← Controller.ExecutorDirectory.Postgres.openWith tx id
    require (← provider.update id (.realization 19) 0 (.register actor ⟨"127.0.0.1", port.toNat⟩))
      "missing worker advertisement"
    let path := directory / (name ++ ".json")
    let config := schedulerConfig postgres fleet port (some origin)
    IO.FS.writeFile path (config.setObjVal! "interval" (toJson (100 : Nat))).compress
    return (db, fleet, pool, handle, path, query)
  let (blocked, closed, idle, unused, first, ⟨other, _, _⟩) ← setup "idle" 'b'
  let (db, fleet, pool, handle, second, ⟨reader, item, call⟩) ← setup "active" 'c'
  require (closed.history != fleet.history && unused == handle) "expected the same request in distinct pools"
  let scaler ← Managed.openLedger db.transaction fleet
  scaler.reopen 19 actor
  let file := directory / "worker.json"
  IO.FS.writeFile file (settings ⟨"active", profile⟩ fleet dir port "fixture-system").compress
  let ready := await (Grpc.RouteCheck.client ⟨"127.0.0.1", port, 2000⟩ (fleet.route 19)) "missing worker route"
  let entered := directory / "entered"
  let revision := fun (db : Hydra.Sql.Postgres.Service) (table : String) => do
    let text ← db.transaction s!"SELECT revision FROM hydra_resource_reserved.{table}_cursor" true
    let some value := text.toNat? | throw (IO.userError "missing revision")
    return value
  let decode := fun h bytes => NativeResult.read h bytes .named
  let initial ← progress reader item call
  require (initial.entry == .unknown && initial.winner.isNone &&
    (← readResult decode reader item call 0).isNone) "observation created a comparison"
  withPoller scheduler first do
    await (do return (← revision blocked "registration") ≥ 2) "closed gate prevented cursor wrap"
    withPausedCursor blocked do
      withWorker (startArgs service file directory stale) do
        ready
        withPoller scheduler second do
          await (do return (← revision db "held") ≥ 2) "failed held visits stopped the next sweep"
      let before ← revision db "held"
      require ((← pool.store.dispatch handle.key) == some handle.dispatch &&
        (← pool.journal.read handle) == .unrecorded && !(← entered.pathExists))
        "failed visits changed the grant or started work"
      let pending ← progress reader item call
      require (pending.entry == .pending (some 0) && pending.charged == some true &&
        (← readResult decode reader item call 0).isNone) "unstarted worker reported success"
      withWorker (startArgs service file directory actor) do
        ready
        -- Only the configured logical worker differs. The same live actor
        -- and held dispatch must remain available to the original placement.
        let changed := directory / "other-worker.json"
        let fields ← IO.ofExcept (Json.parse (← IO.FS.readFile second))
        IO.FS.writeFile changed (fields.setObjVal! "worker" (toJson "other-worker")).compress
        withPoller scheduler changed do
          await (do return (← revision db "held") ≥ before + 2) "changed worker did not revisit the hold"
        let retained ← revision db "held"
        require ((← pool.store.dispatch handle.key) == some handle.dispatch &&
          (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)] &&
          (← pool.journal.read handle) == .unrecorded && !(← entered.pathExists))
          "a different registered worker consumed the original hold"
        withPoller scheduler second do
          await entered.pathExists "replacement scheduler did not launch the original grant"
          require ((← pool.store.held) == #[(handle.key, handle.dispatch.assignment)]) "wrong active hold"
          IO.FS.writeFile (directory / "finish-build") ""
          await (do return (← pool.store.held).isEmpty) "continuous scheduler did not settle"
          let .terminal (.succeeded bytes) ← pool.store.read handle.key
            | throw (IO.userError "missing managed result")
          require ((NativeResult.read handle bytes .named).isSome && (← revision db "held") > retained &&
            ((← IO.FS.readFile entered).splitOn "\n").length == 2) "wrong receipt, cursor or launch count"
    let .unknown ← idle.store.authority unused.key | throw (IO.userError "crossed ledger reservation")
    require ((← idle.store.held).isEmpty && (← Managed.admitted blocked.transaction closed 19).isNone)
      "closed worker acquired a grant"
  -- The worker and both pollers are gone. The active dispatch has retired.
  let .terminal (.succeeded bytes) ← pool.store.read handle.key
    | throw (IO.userError "missing settled receipt")
  require ((← pool.store.dispatch handle.key).isNone && (← pool.store.held).isEmpty)
    "active dispatch or hold survived settlement"
  let terminal ← progress reader item call
  let some proof ← readResult decode reader item call 0 | throw (IO.userError "missing historical success")
  require (terminal.entry == .terminal 0 .succeeded && terminal.charged == some false &&
    proof.encode == bytes && proof.result.path == output && (← readResult decode reader item call 1).isNone &&
    (← readResult decode other item call 0).isNone) "wrong historical assignment or charge"
  let reject := fun r i c => do
    let refused ← try
      discard <| readResult decode r i c 0
      pure false
    catch _ => pure true
    require refused "unconfirmed destination accepted"
  reject {reader with source := other.source} item call
  reject {reader with ledger := other.ledger} item call
  reject reader {item with ordinal := item.ordinal + 1} call
  reject reader item {call with operation := call.operation + 1}
  reject {reader with source := fun _ _ => throw (IO.userError "registry offline")} item call
  require ((← readResult decode reader item call 0).isSome &&
    ((← IO.FS.readFile entered).splitOn "\n").length == 2) "historical checks disturbed recorded work"
  IO.println "Managed schedulers kept separate histories through a blocked poll and listener replacement"

private def remote (port : UInt16) : Json :=
  .mkObj [("host", "127.0.0.1"), ("port", toJson port.toNat)]

-- A raw Plan response can claim success with the wrong correlation.
-- The ordinary server would reject it before testing the client.
private def rejectedAdvice (reject : Json → String → IO Unit) : IO Nat := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    let .v4 address ← listener.getSockName | throw (IO.userError "missing planner socket")
    let config := remote address.port
    reject config "remote planner:"
    let budget (limit : Nat) := config.setObjVal! "requestBytes" (toJson limit)
    let serve (service method : String) (handler : _root_.Grpc.UnaryHandler) (cfg : Json) (expected : String) := do
      let accepted ← listener.accept.asTask
      let server := Hydra.Transport.Grpc.registerUnary _root_.Grpc.Server.empty service method handler
      let peer ← IO.asTask (prio := .dedicated) (do
        let socket ← Async.ofAsyncTask accepted
        try H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor
        finally socket.close : Async Unit).block
      try reject cfg expected
      finally IO.cancel peer
    let observed ← IO.mkRef (0, ByteArray.empty)
    listener.listen 1
    serve "hydra.scheduler.v1.Scheduler" "Plan" (fun bytes => do
      let request ← IO.ofExcept (hydra_scheduler_v1.PlanRequest.decode bytes)
      require (!request.requests.isEmpty) "planner did not receive the offered work"
      observed.set (bytes.size, {request with requests := ByteArray.empty}.encode)
      let reply : hydra_scheduler_v1.PlanReply := ⟨request.snapshot_id ++ "/crossed", ByteArray.empty⟩
      return (reply.encode, .ok)) config "reply snapshot differs from request"
    let (size, snapshot) ← observed.get
    -- One byte below Plan still permits upload. Only a bound below Finish
    -- rules out both transports for this single-request snapshot.
    let finish := (hydra_scheduler_v1.UploadPosition.mk (String.ofList (List.replicate 64 '0')) "1").encode.size
    let header := (hydra_scheduler_v1.UploadHeader.mk snapshot "1").encode
    require (header.size < finish && finish < size) "unexpected managed planner envelope"
    reject (budget (finish - 1)) "scheduler request is too large"
    serve "hydra.scheduler.v1.SnapshotUpload" "Begin" (fun bytes => do
      require (bytes == header) "upload did not preserve the observed planning snapshot"
      return (ByteArray.empty, .resourceExhausted "warm fixture refused Begin"))
      (budget (size - 1)) "gRPC status 8: warm fixture refused Begin"
    return size
  finally
    listener.close

private def withHighs (program : System.FilePath) (run : Json → IO Unit) : IO Unit := do
  let port ← unusedPort
  let proc ← IO.Process.spawn {
    cmd := program.toString, args := #[s!"127.0.0.1:{port}"], stderr := .piped }
  try
    await (do
      if (← proc.tryWait).isSome then throw (IO.userError "HiGHS planner stopped")
      let probe ← TCP.Socket.Client.mk
      try
        (probe.connect (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, port⟩)).block
        return true
      catch _ => return false
      finally probe.close) "HiGHS planner did not listen"
    run (remote port)
  finally
    if (← proc.tryWait).isNone then proc.kill
    discard proc.wait
  let log ← proc.stderr.readToEnd
  require ((log.splitOn "\n").any fun line => (Json.parse line).toOption.any fun report =>
    report.getObjValAs? String "snapshot" == .ok "12/managed-warm/0" &&
    report.getObjValAs? Nat "selected" == .ok 1)
    s!"no HiGHS selection for the initial managed batch: {log}"

private def exercise (psql service profile directory : System.FilePath)
    (scheduler highs : Option System.FilePath := none) (controlled : Bool := false) : IO Unit := do
  IO.FS.createDirAll directory
  let dir := directory / "execution"
  let boundary ← Boundary.openNew dir
  let postgres : Hydra.Sql.Postgres.ServiceTarget := ⟨"fixture", profile⟩
  let tx := (postgres.connection psql).transaction
  let provision := if controlled then Managed.Intake.provision else Managed.provision
  let fleet ← provision tx ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    #[⟨"cpu", 2⟩], String.ofList (List.replicate 64 'a'), #[19, 20]⟩
  let pool ← Managed.reopen tx fleet 19
  let intake ← if controlled then some <$> Managed.Intake.acquire tx fleet else pure none
  let scaler ← match intake with
    | some owner => pure owner.ledger
    | none => Managed.openLedger tx fleet
  let route := fleet.route 19
  let stale ← IO.ofExcept (WorkerInstance.parse "obsolete-host-start")
  let actor ← IO.ofExcept (WorkerInstance.parse "initial-host-start")
  let successor ← IO.ofExcept (WorkerInstance.parse "replacement-host-start")
  let echo : Evidence := ⟨derivation, "out", output⟩
  let (handle, origin) ← if scheduler.isSome then do
      let (handle, origin, _) ← enroll tx pool fleet
      pure (handle, some origin)
    else do pure (← proposal pool ⟨9223372036854775808, 1⟩ echo, none)
  let identity := boundary.identity handle
  let some journal := pool.journal.managed | throw (IO.userError "missing warm journal")
  let file := directory / "worker.json"
  let port ← unusedPort
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", port, 2000⟩
  let ready := await (Grpc.RouteCheck.client endpoint route) "managed warm worker route did not open"
  let call := readReply endpoint route.scope handle
  let entered := directory / "entered"
  let release := directory / "finish-build"
  IO.FS.writeFile file (settings postgres fleet dir port "fixture-system").compress

  let usingPlanner := fun (planner : Option Json) (source : Option Controller.DurableQueue.RegistrationOrigin)
      (success : Bool) (expected : String) => do
    let some program := scheduler | throw (IO.userError "missing scheduler")
    let config := directory / "scheduler.json"
    let command := if source.isSome then "schedule-managed-warm" else "visit-managed-warm"
    let fields := schedulerConfig postgres fleet port source
    let fields := if controlled && source.isSome then fields.setObjVal! "controlledIntake" true else fields
    let fields := if let some p := planner then fields.setObjVal! "remotePlanner" p else fields
    IO.FS.writeFile config fields.compress
    let result ← IO.Process.output {
      cmd := program.toString, args := #[command, config.toString, "--once"]
      env := #[("PATH", some "")] }
    require ((result.exitCode == 0) == success && (if success then result.stdout else result.stderr).contains expected)
      s!"unexpected warm scheduler visit: {result.stdout} {result.stderr}"
  let invoke := usingPlanner none
  let visit := invoke none
  let id : Controller.ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let register := fun revision who => do
    let provider ← Controller.ExecutorDirectory.Postgres.openWith tx id
    require (← provider.update id (.realization 19) revision (.register who ⟨"127.0.0.1", port.toNat⟩))
      "warm directory comparison failed"
  if scheduler.isSome then
    Controller.ExecutorDirectory.Postgres.provision tx id
    register 0 actor
  scaler.reopen 19 actor
  if let some owner := intake then
    require (← owner.publish 19 (← owner.read 19).revision (some actor)) "could not enable intake"
  withWorker (startArgs service file directory stale) do
    ready
    if let some o := origin then
      let positions := tx "SELECT r.revision::text || ':' || h.revision::text
        FROM hydra_resource_reserved.registration_cursor r, hydra_resource_reserved.held_cursor h" true
      let pristine := do
        let .unknown ← pool.store.authority handle.key | throw (IO.userError "unexpected reserve")
        require ((← pool.store.held).isEmpty && (← positions) == "0:0" &&
          (← tx "SELECT count(*) FROM hydra_grant_proposals.calls" true) == "0")
          "changed proposals, holds or cursors"
      pristine
      invoke (some ⟨o.realization, o.evaluation⟩) false "missing or changed registration source"
      pristine
      let grant := fun planner => usingPlanner planner origin false "no confirmed managed warm progress"
      if let some program := highs then
        let size ← rejectedAdvice fun config error => do
          usingPlanner (some config) origin false error
          pristine
        withHighs program fun config =>
          grant (some (config.setObjVal! "requestBytes" (toJson size)))
      else grant none
      require ((← pool.store.dispatch handle.key) == some handle.dispatch &&
        (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)] && (← positions) == "1:1")
        "failed visit lost or changed the original grant or cursor"
      visit false "no confirmed managed warm progress"
    require ((← call .bind) == .binding .bound) "stale listener could not bind for the negative test"
    require ((← call .start) == .start .unavailable) "stale instance started a managed action"
    require ((← pool.journal.read handle) == .unrecorded &&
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
    require ((← pool.journal.read handle) == .unrecorded)
      "the refused external Claim consumed the pending hold"
    if scheduler.isSome then
      register 1 stale
      visit false "unconfirmed managed warm directory route"
      require ((← pool.journal.read handle) == .unrecorded &&
        (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)] && !(← entered.pathExists))
        "crossed directory actor spent the original hold"
      register 2 actor
      let finished := "managed warm admission and held visit finished"
      if highs.isSome then
        -- The initial adviser has exited. This pass must start the retained
        -- grant even though its new planner name supplies no usable address.
        let durable := tx "SELECT row_to_json(g)::text FROM hydra_resource_reserved.recoverable_grants g" true
        let granted ← durable
        let missing := (remote 50080).setObjVal! "host" "adviser.example.invalid"
        usingPlanner (some missing) origin true finished
        require (!granted.isEmpty && (← durable) == granted &&
          (← pool.store.dispatch handle.key) == some handle.dispatch &&
          (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)] &&
          (← pool.capacity) == #[⟨"cpu", 2, 1⟩])
          "planner replacement changed the committed grant, dispatch or charge"
      else invoke origin true finished
    else
      require ((← call .bind) == .binding .bound) "current worker did not bind"
      require ((← call .start) == .start .started) "current worker did not claim and start"
    await entered.pathExists "detached entry did not reach the instrumented build"
    if let some owner := intake then
      let prior ← owner.read 19
      require (prior.actor == some actor && (← owner.publish 19 prior.revision none))
        "did not suspend the admitted worker"
      let held ← scaler.observe 19
      require (held == ⟨true, some actor, 1⟩ && !(← scaler.closeIdle 19 1))
        "suspension lost the charged worker or allowed closure"
      -- The ongoing visitor has no need to acquire a new admission ticket.
      let (blocked, capacity) ← Managed.Intake.attach tx fleet 19
      let next : Key := ⟨handle.key.request + 1, 1⟩
      blocked.reserve next
      let request : GrantRecovery.Request UInt64 String := ⟨19, none, handle.dispatch.descriptor⟩
      let .error denied ← (blocked.grant next 4 request).toBaseIO
        | throw (IO.userError "suspended worker accepted a new comparison")
      require (denied.toString.contains "missing or stale warm intake comparison" &&
        (← blocked.lookupGrantReceipt next 4 request).isNone && (← capacity) == #[⟨"cpu", 2, 1⟩])
        "fresh proposal failed for the wrong reason or consumed capacity"
    if scheduler.isSome then visit true "1 active, 0 evidenced"
    let some permission ← journal.read handle
      | throw (IO.userError "started without a protected occurrence")
    require (permission.identity == identity && permission.quiescence.isNone &&
      (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)])
      "running occurrence lacked its exact held charge"
    require ((← call .start) == .start .existing) "another Start executed the same permission"
    if ← (directory / "interrupt").pathExists then
      await (directory / "interrupted").pathExists "did not interrupt the build manager"
      IO.FS.writeFile release ""
      await (directory / "executor-failed").pathExists "interrupted manager reported completion"
      let some pending ← journal.read handle
        | throw (IO.userError "interrupted manager lost the launch permission")
      require ((← boundary.observesUnjoinedAdmission handle) && (← boundary.retire handle).isNone &&
        pending.identity == identity && pending.quiescence.isNone &&
        (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)])
        "manager loss allowed retirement or lost the original hold"
      return
    IO.FS.writeFile release ""
    let (bytes, receipt) ← completeHeld pool boundary handle call echo
      (scheduler.map fun _ => visit true "0 active, 1 evidenced")
    if scheduler.isSome then visit true "0 active, 0 evidenced"
    require (receipt.result.narHash == "sha256-warm-fixture") "retained fixture evidence changed"
    IO.FS.writeBinFile (directory / "original-receipt") bytes

  if ← (directory / "interrupt").pathExists then return
  if let some owner := intake then
    require ((← owner.read 19).actor.isNone && (← scaler.closeIdle 19 1))
      "joined occurrence did not close under suspended intake"
  scaler.reopen 19 successor
  withWorker (startArgs service file directory successor) do
    ready
    replay pool handle call echo (← IO.FS.readBinFile (directory / "original-receipt"))
  require (((← IO.FS.readFile entered).splitOn "\n").length == 2)
    "the instrumented build ran more than once"
  if scheduler.isSome && !controlled then
    -- A successful receipt and a hold survive takeover. Neither permits
    -- sending the old dispatch, even with identical launch bytes.
    let prior ← proposal pool ⟨handle.key.request + 1, 1⟩ echo
    let .grant (.recorded (.granted next)) ← pool.store.grant prior.key 4
      ⟨20, some prior.dispatch.assignment, prior.dispatch.descriptor⟩
      | throw (IO.userError "could not replace the unused warm assignment")
    visit true "0 active, 0 evidenced"
    let held ← pool.store.held
    require (held.size == 2 && held.contains (prior.key, prior.dispatch.assignment) &&
      held.contains (prior.key, next) && (← pool.journal.read prior) == .unrecorded)
      "visit changed the superseded or foreign assignment"
  IO.println "Managed warm worker ran one scoped occurrence, retained evidence, released it and replayed after replacement"

-- The same retained proposal must reach dispatch only on an admitted
-- instance at the configured address. Exercise a never-registered role
-- and a previously advertised Service retained through contraction.
open Hydra.Controller Hydra.Controller.DurableQueue PostgresAdmission.Identity in
private def enrollAnother (tx : Hydra.Sql.Postgres.Transaction) (query : HistoricalQuery) :
    IO Hydra.Completion.Key := do
  let registry ← PostgresRealizationRegistration.openWith tx firstRealization lastRealization
  let item := {query.item with origin := {query.item.origin with name := ["another"]}}
  let .registered key ← registry.ensure item | throw (IO.userError "missing second registration")
  require (key != query.call.key) "registration did not allocate a new request"
  retainUsing .managedWarm tx tx query.reader.config {query.call with key}
    ⟨.realization item, "local", "worker"⟩
  return key

private def cold (psql service profile directory scheduler : System.FilePath) (retained : Bool) : IO Unit := do
  IO.FS.createDirAll directory
  let dir := directory / "execution"
  let boundary ← Boundary.openNew dir
  let postgres : Hydra.Sql.Postgres.ServiceTarget := ⟨"fixture", profile⟩
  let tx := (postgres.connection psql).transaction
  let limit := if retained then 2 else 1
  let fleet ← Managed.provision tx ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    #[⟨"cpu", limit⟩], String.ofList (List.replicate 64 'a'), #[19]⟩
  let pool ← Managed.reopen tx fleet 19
  let scaler ← Managed.openLedger tx fleet
  let (handle, origin, query) ← enroll tx pool fleet
  let id : Controller.ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  Controller.ExecutorDirectory.Postgres.provision tx id
  let routes ← Controller.ExecutorDirectory.Postgres.openWith tx id
  let role := Controller.ExecutorDirectory.Role.realization 19
  let update := fun revision change => do
    require (← routes.update id role revision change) "cold directory comparison failed"
  let old ← IO.ofExcept (WorkerInstance.parse "old-worker")
  let actor ← IO.ofExcept (WorkerInstance.parse "admitted-worker")
  let port ← unusedPort
  let address : Controller.ExecutorDirectory.Address := ⟨"127.0.0.1", port.toNat⟩
  let live := schedulerConfig postgres fleet port (some origin)
  let enabled := live.setObjVal! "reserveWhileCold" true
  let file := directory / "scheduler.json"
  let attempt := fun fields flags => do
    IO.FS.writeFile file (Json.compress fields)
    IO.Process.output {
      cmd := scheduler.toString, args := #["schedule-managed-warm", file.toString] ++ flags}
  let run := fun fields => do
    let result ← attempt fields #["--once"]
    require (result.exitCode == 0) s!"cold admission failed: {result.stdout}{result.stderr}"
  let heldCursor := tx "SELECT revision FROM hydra_resource_reserved.held_cursor" true
  let registration := tx "SELECT revision FROM hydra_resource_reserved.registration_cursor" true
  let entered := directory / "entered"
  let unspent := do
    require ((← heldCursor) == "0" && !(← entered.pathExists) &&
      (← tx "SELECT count(*) FROM hydra_resource_reserved.launches" true) == "0")
      "an unusable route advanced the held cursor or consumed a launch"
  let receipt := pool.store.lookupGrantReceipt handle.key query.call.operation query.call.request
  let withheld := do
    unspent
    require ((← receipt).isNone && (← pool.store.held).isEmpty && (← pool.capacity) == #[⟨"cpu", limit, 0⟩])
      "unexpected cold reservation"
  let held := do
    unspent
    require ((← receipt) == some (.recorded (.granted 0)) &&
      (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)] &&
      (← pool.capacity) == #[⟨"cpu", limit, 1⟩] &&
      (← tx "SELECT count(*) FROM hydra_resource_reserved.recoverable_grants" true) == "1")
      "expected one exact cold reservation and charge"
  let term : Managed.Intake.Lease.Term := ⟨fleet.history, fleet.scope, 19, fleet.wireHistory, 0⟩
  for (config, reason) in #[
      (enabled.setObjVal! "controlledIntake" true, "conflicts with reserveWhileCold"),
      (enabled.setObjVal! "controllerTerm" (toJson term), "expected controlled intake")] do
    for flags in #[#["--once"], #[]] do
      let bad ← attempt config flags
      require (bad.exitCode != 0 && bad.stderr.contains reason && (← registration) == "0")
        "incompatible policy did not fail at startup"
      withheld
  run live
  withheld
  if retained then
    update 0 (.register old address)
    run (enabled.setObjVal! "route" ((← IO.ofExcept (enabled.getObjVal? "route")).setObjVal!
      "host" "127.0.0.2"))
    withheld
    update 1 .drain
    run enabled
    withheld
    update 2 .withdraw
    run enabled
    withheld
    update 3 (.register old address)
    scaler.reopen 19 actor
    run enabled
    withheld
    scaler.reopen 19 old
    require (← scaler.closeIdle 19 0) "idle closure failed"
    require ((← routes.read).revision role == 4) "contraction changed the advertised Service"
  let before ← registration
  if retained then run enabled
  else
    -- Fail after local planning, before preparation. Sequence increments
    -- survive rollback and show that the same poller retried the update.
    discard <| tx "CREATE SEQUENCE public.failed_visits;
      CREATE FUNCTION public.block_visit() RETURNS trigger LANGUAGE plpgsql AS $$
      BEGIN
        PERFORM nextval('public.failed_visits');
        RAISE EXCEPTION 'registration comparison unavailable';
      END $$;
      CREATE TRIGGER block_visit BEFORE UPDATE ON hydra_resource_reserved.registration_cursor
        FOR EACH ROW EXECUTE FUNCTION public.block_visit()" false
    IO.FS.writeFile file enabled.compress
    withPoller scheduler file do
      await (do return (← tx "SELECT last_value >= 2 FROM public.failed_visits" true) == "t")
        "scheduler did not retry a failed registration comparison"
      withheld
      require ((← registration) == before && (← pool.store.authority handle.key) == .unknown &&
        (← tx "SELECT count(*) FROM hydra_grant_proposals.calls" true) == "0")
        "failed registration comparison advanced or prepared a grant"
      discard <| tx "DROP TRIGGER block_visit ON hydra_resource_reserved.registration_cursor" false
      await (do return (← tx "SELECT count(*) FROM hydra_grant_proposals.calls
        WHERE receipt IS NOT NULL" true) == "1") "poller did not settle after registration recovery"
      held
  held
  require ((← registration) != before) "cold reservation did not advance registration"
  run enabled
  held
  require ((← Managed.admitted tx fleet 19).isNone &&
    (← routes.read).revision role == (if retained then 4 else 0)) "reservation changed the gate or directory"
  let worker := directory / "worker.json"
  IO.FS.writeFile worker (settings postgres fleet dir port "fixture-system").compress
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨address.host, port, 2000⟩
  withWorker (startArgs service worker directory actor) do
    await (Grpc.RouteCheck.client endpoint (fleet.route 19)) "missing cold worker listener"
    scaler.reopen 19 actor
    let next ← if retained then some <$> enrollAnother tx query else pure none
    -- The fresh cut wraps to the first request while the actor still disagrees.
    run enabled
    held
    unless retained do
      update 0 (.register old address)
      run enabled
      held
    update (if retained then 4 else 1) (.register actor address)
    let visit ← if let some second := next then do
        for bad in #[enabled.setObjVal! "admissionBatch" (toJson (0 : Nat)),
            enabled.setObjVal! "worker" " "] do
          let result ← attempt bad #["--once"]
          require (result.exitCode != 0 && result.stderr.contains "invalid managed warm admission scope")
            "invalid scheduler attempted a held visit"
          held
        let crossed := (enabled.setObjVal! "evaluationOrigin" (toJson origin.realization)).setObjVal!
          "realizationOrigin" (toJson origin.evaluation)
        let refused ← attempt crossed #["--once"]
        require (refused.exitCode != 0 && refused.stderr.contains "missing or changed registration source" &&
          refused.stderr.contains "held visit:") "crossed origin did not fail the protected recheck"
        held
        let config := query.reader.config
        let scope := Controller.DurableQueue.PostgresAdmission.Identity.scope tx tx config .managedWarm
        let page ← Controller.DurableQueue.PostgresRegistration.Cursor.page tx scope
          (Controller.DurableQueue.PostgresAdmission.Identity.read tx config) 1
        require (page.work.map (·.key) == #[second]) "planner did not face the second request"
        let previous ← registration
        let planner := (remote (← unusedPort)).setObjVal! "requestBytes" (toJson (1 : Nat))
        let blocked := enabled.setObjVal! "remotePlanner" planner
        let tryVisit := fun fields both => do
          let before ← heldCursor
          let result ← attempt fields #["--once"]
          require (result.exitCode != 0 && result.stderr.contains "scheduler request is too large" &&
            result.stderr.contains "held visit:" == both && result.stderr.contains "admission:" == both &&
            (← registration) == previous &&
            (← heldCursor) != before &&
            (← pool.store.lookupGrantReceipt second query.call.operation query.call.request).isNone)
            s!"unexpected independent scheduler outcome: {result.stdout} {result.stderr}"
        tryVisit (blocked.setObjVal! "worker" "crossed") true
        require (!(← entered.pathExists) &&
          (← tx "SELECT count(*) FROM hydra_resource_reserved.launches" true) == "0")
          "a failed planner bypassed the original worker check"
        pure (tryVisit blocked false)
      else pure (run enabled)
    visit
    await entered.pathExists "the newly admitted route never started the held assignment"
    IO.FS.writeFile (directory / "finish-build") ""
    let call := readReply endpoint fleet.scope handle
    let echo : Evidence := ⟨derivation, "out", output⟩
    let (original, _) ← completeHeld pool boundary handle call echo (some visit)
    replay pool handle call echo original
  require (((← IO.FS.readFile entered).splitOn "\n").length == 2 &&
    (← receipt) == some (.recorded (.granted 0)) && (← scaler.closeIdle 19 1))
    "cold replay changed the occurrence, lost its receipt or blocked idle closure"
  IO.println "Cold reservation reached one joined execution after active route confirmation"

private structure StockConfig where
  psql : System.FilePath
  profile : System.FilePath
  directory : System.FilePath
  systemctl : System.FilePath
  journalctl : System.FilePath
  locateFIFO : System.FilePath
  nix : System.FilePath
  nixStore : System.FilePath
  unit : String
  port : Nat
  connectHost : String
  system : String
  derivation : String
  output : String
  contents : String
  registration : Option System.FilePath := none
  promotion : Option System.FilePath := none
  deriving FromJson

private def StockConfig.systemd (config : StockConfig) (args : Array String) : IO String :=
  IO.Process.run {cmd := config.systemctl.toString, args}

private def StockConfig.invocation (config : StockConfig) : IO WorkerInstance := do
  let raw ← config.systemd #["show", "--property=InvocationID", "--value", config.unit]
  IO.ofExcept (WorkerInstance.parse raw.trimAscii.toString)

private def StockConfig.withWorker {α : Type} (config : StockConfig)
    (run : WorkerInstance → IO α) : IO α := do
  let requireStopped := do
    let pid ← config.systemd #["show", "--property=MainPID", "--value", config.unit]
    require (pid.trimAscii.toString == "0") "the previous systemd worker is still running"
  requireStopped
  discard <| config.systemd #["start", config.unit]
  try
    run (← config.invocation)
  finally
    discard <| config.systemd #["stop", config.unit]
    requireStopped

private def StockConfig.notify (config : StockConfig) (phase : String)
    (workerJson : System.FilePath) (actor : WorkerInstance) : IO Unit := do
  let some hook := config.registration | return ()
  discard <| IO.Process.run {
    cmd := hook.toString
    args := #[phase, workerJson.toString, config.connectHost, actor.text]}

private def StockConfig.promotionCut (config : StockConfig) (phase : String)
    (actor : WorkerInstance) (executor build : String) : IO Unit := do
  let some hook := config.promotion | return ()
  discard <| IO.Process.run {cmd := hook.toString, args := #[phase, actor.text, executor, build]}

-- The fixture client sees a correlated Start reply, then discards it at the
-- application boundary. PostgreSQL and the detached worker stay live.
private def discardStart (call : Command → IO Reply) : IO Unit := do
  let response ← (do
    require ((← call .start) == .start .started) "stock worker did not claim and start"
    throw (IO.userError "discarded committed Start reply") : IO Unit).toBaseIO
  let .error cause := response | throw (IO.userError "expected an unobserved Start reply")
  require (cause.toString.contains "discarded committed Start reply") cause.toString

private def StockConfig.buildGate (config : StockConfig) (build : String) : IO System.FilePath := do
  for _ in [:300] do
    let result ← IO.Process.output {cmd := config.locateFIFO.toString, args := #[build]}
    if result.exitCode == 0 then return ⟨result.stdout.trimAscii.toString⟩
    IO.sleep 100
  throw (IO.userError "no sandbox FIFO for the exact managed build")

-- The journal records the exact units across the cold read. The transient
-- units are collected, so their later ControlGroup is immaterial.
private def StockConfig.unitJournal (config : StockConfig)
    (executor build : String) : IO (List String × List String) := do
  discard <| IO.Process.run {cmd := config.journalctl.toString, args := #["--sync"]}
  let read := fun unit => do
    let text ← IO.Process.run {
      cmd := config.journalctl.toString
      args := #["--no-pager", "--quiet", "--output=json", "--unit", unit]}
    let rows := (text.splitOn "\n").filter (!·.isEmpty)
    rows.mapM fun row => IO.ofExcept ((Json.parse row).bind (·.getObjValAs? String "__CURSOR"))
  return (← read executor, ← read build)

-- Start with the operator command's actual destination and registration
-- pins. Supply a selected intent directly so this check needs no evaluator.
private def installation (psql setup scheduler profile template directory : System.FilePath) : IO Unit := do
  let base ← IO.ofExcept (Json.parse (← IO.FS.readFile template))
  let file := directory / "config.json"
  let target := fun (name : String) => (⟨name, profile⟩ : Hydra.Sql.Postgres.ServiceTarget)
  let attempt := fun (fields : Json) => do
    IO.FS.writeFile file fields.compress
    IO.Process.output {cmd := setup.toString, args := #[file.toString]}
  let targets := fun (mode : String) =>
    #["source", "ledger", "managed"].foldl (fun j role =>
      j.setObjVal! role (toJson (target (mode ++ role)))) base
  let elastic := (targets "elastic").setObjVal! "reserveWhileCold" true
  let issue := Json.mkObj [("installation", toJson (String.ofList (List.replicate 64 'a'))),
    ("holder", toJson (String.ofList (List.replicate 64 'b')))]
  for (fields, reason) in #[
      (elastic.setObjVal! "issue" issue, "issue conflicts"),
      (elastic.setObjVal! "controlledIntake" true, "controlledIntake must agree"),
      (elastic.setObjVal! "controllerTerm" issue, "cannot accept an existing controllerTerm"),
      ((targets "elastic").setObjVal! "controlledIntake" false, "controlledIntake must agree")] do
    let result ← attempt fields
    require (result.exitCode != 0 && result.stderr.contains reason) s!"expected {reason}, got {result.stderr}"
  -- Reusing all three databases also checks that rejected modes left them fresh.
  for (mode, fields) in #[("elastic", elastic), ("host", targets "host"),
      ("lease", (targets "lease").setObjVal! "issue" issue)] do
    let result ← attempt fields
    require (result.exitCode == 0) s!"{mode} setup failed: {result.stderr}"
    let pins ← IO.ofExcept (Json.parse result.stdout)
    require (!(pins.getObjVal? "groupedManaged").isOk) "unexpected grouped profile"
    let legacy ← IO.ofExcept (pins.getObjVal? "managedWarmQueue")
    for name in ["evaluator", "destination"] do
      let h ← IO.ofExcept (legacy.getObjVal? name)
      require (!(h.getObjVal? "registry").isOk && !(h.getObjVal? "ledger").isOk)
        "unexpected service references in single-worker receipt"
    let postgres := target (mode ++ "managed")
    let tx := (postgres.connection psql).transaction
    let epoch ← tx "SELECT epoch FROM hydra_resource_reserved.warm_fleet" true
    let triggers ← tx "SELECT count(*) FROM pg_trigger WHERE tgname = 'guard_intake'
      AND tgrelid = 'hydra_resource_reserved.recoverable_grants'::regclass" true
    require ((pins.getObjVal? "controllerTerm").isOk == (mode == "lease")) "wrong lease profile"
    if mode != "elastic" then
      require (epoch == "1" && triggers == "1" && !(pins.getObjVal? "reserveWhileCold").isOk &&
        (← tx "SELECT count(*) FROM hydra_resource_reserved.warm_intake
          WHERE revision = 0 AND instance IS NULL" true) == "1") "missing suspended host intake"
      continue
    require (epoch == "0" && triggers == "0" &&
      (← IO.ofExcept (pins.getObjValAs? Bool "reserveWhileCold"))) "elastic setup acquired host ownership"
    let queue ← IO.ofExcept (pins.getObjVal? "managedWarmQueue")
    let dest ← IO.ofExcept (queue.getObjVal? "destination")
    let field := fun (j : Json) key => IO.ofExcept (j.getObjValAs? String key)
    let fleet : Config := ⟨← field dest "ledgerHistory", ← field queue "wireHistory",
      ← field dest "pool", ← IO.ofExcept (dest.getObjValAs? _ "resourceLimits"), ← field queue "scope", #[19]⟩
    let pool ← Managed.reopen tx fleet 19
    let acquired ← try
      discard <| Managed.Intake.acquire tx fleet
      pure true
    catch _ => pure false
    require (!acquired && (← tx "SELECT epoch FROM hydra_resource_reserved.warm_fleet" true) == "0")
      "an incompatible host controller took the elastic fleet epoch"
    let (handle, origin, query) ← enroll tx pool fleet (installed := some
      ⟨← field dest "evaluationOrigin", ← field dest "realizationOrigin"⟩)
    let config := (schedulerConfig postgres fleet (← unusedPort) (some origin)).setObjVal! "reserveWhileCold" true
    IO.FS.writeFile file config.compress
    discard <| IO.Process.run {cmd := scheduler.toString, args := #["schedule-managed-warm", file.toString, "--once"]}
    require ((← pool.store.lookupGrantReceipt handle.key query.call.operation query.call.request) ==
        some (.recorded (.granted 0)) && (← pool.capacity) == #[⟨"cpu", 1, 1⟩] &&
      (← Managed.admitted tx fleet 19).isNone &&
      (← tx "SELECT count(*) FROM hydra_resource_reserved.launches" true) == "0")
      "installed destination did not reserve the cold request without a launch"
  IO.println "Fresh elastic setup supported a cold grant and both host modes retained suspended intake"

private inductive StockManager where
  | systemd
  | scoped

private def stock (file : System.FilePath) (manager : StockManager := .systemd) : IO Unit := do
  let config : StockConfig ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind Lean.fromJson?)
  unless 0 < config.port && config.port < UInt16.size do
    throw (IO.userError "expected a stock worker port in 1 through 65535")
  if let .scoped := manager then
    unless config.promotion.isNone && config.registration.isNone do
      throw (IO.userError "the local stock fixture does not manage external routes or promotion")
  let port := config.port.toUInt16
  let dir := config.directory / "execution"
  let boundary ← Boundary.reopen dir
  let postgres : Hydra.Sql.Postgres.ServiceTarget := ⟨"fixture", config.profile⟩
  let tx := (postgres.connection config.psql).transaction
  let fleet ← Managed.provision tx ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    #[⟨"cpu", 2⟩], String.ofList (List.replicate 64 'a'), #[19, 20]⟩
  let pool ← Managed.reopen tx fleet 19
  let scaler ← Managed.openLedger tx fleet
  let route := fleet.route 19
  let echo : Evidence := ⟨config.derivation, "out", config.output⟩
  let handle ← proposal pool ⟨9223372036854775808, 1⟩ echo
  let identity := boundary.identity handle
  let some journal := pool.journal.managed | throw (IO.userError "missing stock warm journal")
  let executor := NixExecutionBoundary.executorUnitName identity
  let build := NixExecutionBoundary.buildUnitName identity
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨config.connectHost, port, 5000⟩
  let ready := await (Grpc.RouteCheck.client endpoint route) "stock managed worker route did not open"
  let call := readReply endpoint route.scope handle
  let workerJson := config.directory / "worker.json"
  let output := System.FilePath.mk config.output
  IO.FS.writeFile workerJson (settings postgres fleet dir port config.system).compress
  let selected ← IO.Process.run {
    cmd := config.nixStore.toString
    args := #["--store", "local", "--query", "--outputs", config.derivation]}
  require (selected.trimAscii.toString == config.output &&
    (← (System.FilePath.mk config.derivation).pathExists) && !(← output.pathExists))
    "expected the staged derivation and its unrealized stock output"

  let (actor, original) ← config.withWorker fun actor => do
    ready
    config.notify "register" workerJson actor
    require ((← config.invocation) == actor) "the first worker instance changed during registration"
    require ((← call .bind) == .binding .bound) "stock worker did not bind"
    require ((← call .start) == .start .unavailable) "the closed gate accepted Start"
    require ((← pool.journal.read handle) == .unrecorded)
      "closed-gate Start consumed the pending grant"
    scaler.reopen 19 actor
    if config.promotion.isSome then
      config.promotionCut "pending" actor executor build
      discardStart call
    else
      require ((← call .start) == .start .started) "stock worker did not claim and start"
    let gate ← config.buildGate build
    if let .systemd := manager then
      let statuses ← config.systemd #["is-active", executor, build]
      require (statuses.trimAscii.toString.splitOn "\n" == ["active", "active"])
        "the exact build and executor units were not both active"
    let some running ← journal.read handle
      | throw (IO.userError "the stock worker started without a protected occurrence")
    require (running.identity == identity && running.quiescence.isNone &&
      (← config.invocation) == actor && (← pool.readInstance handle identity) == some actor &&
      (← boundary.observesUnjoinedAdmission handle) &&
      (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)] && !(← output.pathExists))
      "running stock work lacked its exact actor, unjoined occurrence or held charge"
    if config.promotion.isSome then
      let properties := #["show", "--property=InvocationID,MainPID,ActiveState", config.unit, executor, build]
      let originalUnits ← config.systemd properties
      let originalJournal ← config.unitJournal executor build
      config.promotionCut "claimed" actor executor build
      let promoted ← Managed.reopen tx fleet 19
      require ((← promoted.admission.claimAt route actor handle identity) == .alreadyClaimed)
        "reopened writer granted another physical occurrence"
      let premature ← IO.ofExcept (WorkerInstance.parse "fixture-premature-replacement")
      let .error blocked ← (scaler.reopen 19 premature).toBaseIO
        | throw (IO.userError "replacement admitted while the original occurrence was live")
      require (blocked.toString.contains "unconfirmed warm gate activation" &&
        (← Managed.admitted tx fleet 19) == some actor &&
        (← promoted.store.held) == #[(handle.key, handle.dispatch.assignment)] &&
        (← promoted.readInstance handle identity) == some actor)
        "handoff changed the admitted actor or exact held occurrence"
      require ((← call .start) == .start .existing && (← config.systemd properties) == originalUnits &&
        (← config.unitJournal executor build) == originalJournal && (← config.buildGate build) == gate)
        "replaying Start after promotion changed the live units or their activity"
    else
      require ((← call .start) == .start .existing) "another Start consumed the stock permission"
    IO.FS.writeFile gate "release\n"
    let (original, receipt) ← completeHeld pool boundary handle call echo
    let client : Store.Nix.Client := ⟨config.nixStore, "local"⟩
    let (artifact, _) ← Store.PublicationEvidence.captureAt config.nix client
      ⟨"local", "stock-warm-worker-fixture", "/nix/store"⟩ config.output
    require (receipt.result.artifact == artifact && (← IO.FS.readFile output) == config.contents)
      "the stock NAR or realized bytes differ from the checked receipt"
    ready
    require ((← config.invocation) == actor) "the first worker instance changed before drain"
    config.notify "drain" workerJson actor
    return (actor, original)

  let observed ← config.unitJournal executor build
  match manager with
  | .systemd =>
    require (!observed.1.isEmpty && !observed.2.isEmpty) "the journal did not record both original managed units"
  | .scoped =>
    require (observed.1.isEmpty && observed.2.isEmpty) "the local execution started a transient unit"
  let some joined ← boundary.recoverResult handle | throw (IO.userError "missing original joined result")
  config.withWorker fun successor => do
    require (successor != actor) "systemd did not supply a new supervisor instance"
    ready
    config.notify "replace" workerJson successor
    require ((← config.invocation) == successor) "the successor worker instance changed during registration"
    scaler.reopen 19 successor
    if config.promotion.isSome then
      require ((← call .bind) == .binding .bound && (← call .start) == .start .unavailable &&
        (← pool.readInstance handle identity) == some actor)
        "replacement could start the consumed occurrence or changed its historical actor"
    replay pool handle call echo original
  require ((← config.unitJournal executor build) == observed)
    "the cold completion visit added activity to the original managed units"
  require ((← boundary.recoverResult handle) == some joined) "replacement changed the joined result"
  match manager with
  | .systemd => IO.println "Stock Nix and systemd completed one managed warm occurrence and replayed it after replacement"
  | .scoped => IO.println "Stock Nix completed a scoped local build and replayed the joined result after replacement"

-- Keep both controllers fenced, including while an orphaned psql may
-- still commit. Only the exact positive comparison permits a new mount.
private def transferHost (service : Hydra.Sql.Postgres.Service) (state scheduler : System.FilePath)
    (fields : Json) (prior : Managed.Intake.Lease.Term) : IO System.FilePath := do
  let original := (state / "host.json").toString
  let wanted := String.ofList (List.replicate 64 'e')
  let desired := state / "journal.desired"
  let tx := service.transaction
  let run := fun args => IO.Process.run {cmd := scheduler.toString, args}
  let inspect := do return (← run #["inspect-managed-host", original]).trimAscii.toString
  let failed := fun args (why : String) => do
    let result ← IO.Process.output {cmd := scheduler.toString, args}
    require (result.exitCode != 0 && result.stderr.contains why) s!"expected {why}, got {result.stderr}"
  let command := fun name holder => do return #[name, original, ← inspect, holder]
  let confirm := command "confirm-managed-host" wanted
  let transfer := command "transfer-managed-host" wanted
  let epoch := tx "SELECT epoch FROM hydra_resource_reserved.warm_fleet" true
  let before ← epoch
  IO.FS.writeFile desired (Json.mkObj [("fromTerm", toJson prior), ("toHolder", wanted)]).compress
  failed (← confirm) "unconfirmed managed handoff"
  failed (← command "transfer-managed-host" prior.holder) "different managed handoff intent"
  let client ← service.client
  let block ← IO.Process.spawn {client with
    args := client.args ++ #["-XqAtw", "-v", "ON_ERROR_STOP=1"],
    stdin := .piped, stdout := .piped}
  try
    block.stdin.putStrLn "BEGIN; LOCK TABLE hydra_resource_reserved.warm_lease IN ACCESS EXCLUSIVE MODE;
      SELECT pg_backend_pid();"
    block.stdin.flush
    let some pid := (← block.stdout.getLine).trimAscii.toString.toNat?
      | throw (IO.userError "missing handoff blocker")
    let child ← IO.Process.spawn {cmd := scheduler.toString, args := ← transfer}
    try
      await (do return (← tx s!"SELECT EXISTS (SELECT FROM pg_locks WHERE NOT granted
        AND {pid}=ANY(pg_blocking_pids(pid)))" true) == "t") "missing delayed transfer"
    finally
      if (← child.tryWait).isNone then child.kill
    require ((← child.wait) != 0) "issuer survived the interruption"
    require ((← epoch) == before) "controller already transferred"
  finally
    block.stdin.putStrLn "ROLLBACK;\n\\q"
    block.stdin.flush
    require ((← block.wait) == 0) "failed to release handoff blocker"
  -- The server may commit or roll back after the issuer dies. A negative
  -- answer permits retrying this exact request while fenced, never resuming.
  failed #["reconcile-managed-host", original, ← inspect, "--once"] "expected running or stopped"
  let check ← IO.Process.output {cmd := scheduler.toString, args := ← confirm}
  if check.exitCode != 0 then
    require (check.stderr.contains "unconfirmed managed handoff") check.stderr
    discard <| run (← transfer)
  let reply ← run (← confirm)
  let issued : Managed.Intake.Lease.Term ← IO.ofExcept ((Json.parse reply).bind Lean.fromJson?)
  require (issued == prior.next wanted && (← epoch).toNat? == before.toNat?.map (· + 1))
    "wrong handoff receipt or epoch"
  let next := state / "successor.json"
  IO.FS.writeFile next (fields.setObjVal! "controllerTerm" (toJson issued)).compress
  failed #["reconcile-managed-host", next.toString, ← inspect, "--once"] "expected running or stopped"
  IO.FS.writeFile desired "stopped"
  let after ← epoch
  let crossed := (state / "crossed.json").toString
  let reject := fun (t : Managed.Intake.Lease.Term) why => do
    IO.FS.writeFile crossed (fields.setObjVal! "controllerTerm" (toJson t)).compress
    failed #["inspect-managed-host", crossed] why
  reject {issued with installation := prior.holder} "expected one fixed managed host"
  reject {issued with claimant := 20} "crossed managed holder assignment"
  failed #["reconcile-managed-host", original, ← inspect, "--once"] "missing or stale managed holder term"
  let missing := state / "unleased.json"
  IO.FS.writeFile missing fields.compress
  failed #["reconcile-managed-host", missing.toString, ← inspect, "--once"] "missing or stale managed holder term"
  require ((← epoch) == after) "stale or unstamped controller reached the writer"
  return next

private inductive LifecycleMode where
  | stock
  | leased
  | nativeLease
  deriving BEq

-- The operator changes the durable goal only between invocations.
-- The scheduler owns all post-installation directory, gate and unit writes.
private def lifecycle (file scheduler : System.FilePath) (mode : LifecycleMode) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let c : StockConfig ← IO.ofExcept (Lean.fromJson? json)
  let state := c.directory
  let dir := state / "execution"
  let boundary ← if mode == .nativeLease then do
    IO.FS.writeFile (state / "lease-wait") ""
    Boundary.openNew dir
  else Boundary.reopen dir
  let pg : Hydra.Sql.Postgres.ServiceTarget := ⟨"fixture", c.profile⟩
  let tx := (pg.connection c.psql).transaction
  let fresh : Config := ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    #[⟨"cpu", 2⟩], String.ofList (List.replicate 64 'a'), #[19]⟩
  let actuator ← IO.ofExcept (json.getObjVal? "actuator")
  let (fleet, term) ← if mode != .stock then do
    let installation ← IO.ofExcept (actuator.getObjValAs? String "installation")
    let (f, t) ← Managed.Intake.Lease.provision tx fresh installation (String.ofList (List.replicate 64 'd'))
    pure (f, some t)
  else do pure (← Managed.Intake.provision tx fresh, none)
  let pool ← Managed.reopen tx fleet 19
  let id : Controller.ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  Controller.ExecutorDirectory.Postgres.provision tx id
  let directory ← Controller.ExecutorDirectory.Postgres.openWith tx id
  let role := Controller.ExecutorDirectory.Role.realization 19
  let port := c.port.toUInt16
  let (handle, origin, _) ← enroll tx pool fleet c.derivation c.output
  let identity := boundary.identity handle
  let executor := NixExecutionBoundary.executorUnitName identity
  let build := NixExecutionBoundary.buildUnitName identity
  let some journal := pool.journal.managed | throw (IO.userError "missing stock journal")
  IO.FS.writeFile (state / "worker.json") (settings pg fleet dir port c.system).compress
  let config := state / "host.json"
  let fields := (schedulerConfig pg fleet port (some origin)).setObjVal! "controlledIntake" true
  let fields := (fields.setObjVal! "actuator" actuator).setObjVal! "ss" (← IO.ofExcept (json.getObjVal? "ss"))
  let host := term.elim fields fun t => fields.setObjVal! "controllerTerm" (toJson t)
  let batch := fun (n : Nat) => host.setObjVal! "realizationBatch" (toJson n)
  -- Reject before installing a journal or trying the unavailable writer.
  for n in [0, 1024] do
    let unavailable := (batch n).setObjVal! "postgres" (toJson {pg with serviceFile := state / "absent"})
    IO.FS.writeFile config unavailable.compress
    for args in #[#["install-managed-host", config.toString], #["visit-managed-warm", config.toString, "--once"]] do
      let result ← IO.Process.output {cmd := scheduler.toString, args}
      require (result.exitCode != 0 && result.stderr.contains "expected a managed warm batch" &&
        !(← (state / "journal").pathExists)) s!"unexpected batch {n} result for {args}: {result.stderr}"
  -- A whole-inventory visit reserves one row for overflow detection.
  IO.FS.writeFile config (batch 1023).compress
  let page := state / "page.json"
  IO.FS.writeFile page (batch 1024).compress
  let run := fun args => IO.Process.run {cmd := scheduler.toString, args}
  let inspect := do return (← run #["inspect-managed-host", config.toString]).trimAscii.toString
  let args := fun version => #["reconcile-managed-host", config.toString, version, "--once"]
  let step := fun (host : System.FilePath) expected => do
    let version := (← run #["inspect-managed-host", host.toString]).trimAscii.toString
    let text ← run #["reconcile-managed-host", host.toString, version, "--once"]
    require ((text.trimAscii.toString.splitOn "\n").getLast? == some expected) s!"unexpected host turn: {text}"
  let turn := step config
  let epoch := tx "SELECT epoch FROM hydra_resource_reserved.warm_fleet" true
  let suspended := tx "SELECT instance IS NULL FROM hydra_resource_reserved.warm_intake" true
  let checkActive := fun (actor : WorkerInstance) (revision : Nat) => do
    let snapshot ← directory.read
    require (snapshot.revision role == revision && (snapshot.lookup role).any (fun entry =>
      !entry.draining && entry.worker == actor && entry.route == ⟨c.connectHost, c.port⟩) &&
      (← Managed.admitted tx fleet 19) == some actor && (← c.invocation) == actor)
      "changed worker gate, directory or supervisor lifetime"
  let desired := state / "journal.desired"
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨c.connectHost, port, 5000⟩
  let ready := await (Grpc.RouteCheck.client endpoint (fleet.route 19)) "missing managed host listener"
  let call := readReply endpoint fleet.scope handle
  IO.FS.writeFile desired "running"
  discard <| run #["visit-managed-warm", config.toString, "--once"]
  discard <| run #["install-managed-host", config.toString]
  turn "pending"
  ready
  let actor ← c.invocation
  IO.FS.writeFile (state / "wrong-pid") ""
  turn "pending"
  require ((← suspended) == "t" && (← Managed.admitted tx fleet 19).isNone &&
    (← directory.read).revision role == 0) "a foreign socket owner enabled a worker"
  IO.FS.removeFile (state / "wrong-pid")
  turn "running"
  checkActive actor 1
  discard <| run #["schedule-managed-warm", page.toString, "--once"]
  let gate ← if mode == .nativeLease then do
    await (state / "entered").pathExists "mock build missed the handoff gate"
    pure (state / "finish-build")
  else c.buildGate build
  let props := #["show", "--property=InvocationID,MainPID,ActiveState", c.unit, executor, build]
  let units ← c.systemd props
  let live := do
    checkActive actor 1
    let some running ← journal.read handle | throw (IO.userError "absent busy claim")
    require (running.identity == identity && running.quiescence.isNone &&
      (← pool.readInstance handle identity) == some actor &&
      (← boundary.observesUnjoinedAdmission handle) &&
      (← pool.store.held) == #[(handle.key, handle.dispatch.assignment)] &&
      (← c.systemd props) == units &&
      (← if mode == .nativeLease then do pure !(← gate.pathExists) else do pure ((← c.buildGate build) == gate)) &&
      !(← (System.FilePath.mk c.output).pathExists)) "busy worker or exact occurrence changed"
  live
  IO.FS.writeFile desired "stopped"
  let before ← inspect
  IO.FS.writeFile (state / "pause-probe") ""
  let child ← IO.Process.spawn {cmd := scheduler.toString, args := args before}
  try
    await (state / "probing").pathExists "coordinator missed the suspension cut"
    require ((← suspended) == "t") "coordinator reached cut before suspending"
    live
    if let some t := term then
      let blocked ← IO.Process.output {
        cmd := scheduler.toString,
        args := #["transfer-managed-host", config.toString, before, t.holder]}
      require (blocked.exitCode != 0 && blocked.stderr.contains "worker actuator busy")
        "transfer reached a live turn"
  finally
    if (← child.tryWait).isNone then child.kill
    IO.FS.removeFile (state / "pause-probe")
  require ((← child.wait) != 0) "coordinator survived the interruption"
  let turn ← match term with
    | none => pure turn
    | some t => do
      let next ← transferHost (pg.connection c.psql) state scheduler fields t
      live
      pure (step next)
  let originalEpoch ← epoch
  turn "pending"
  require ((← epoch).toNat? == (originalEpoch.toNat?.map (· + 1)) && (← suspended) == "t")
    "missing successor epoch or resumed admission"
  let after ← epoch
  let old ← IO.Process.output {cmd := scheduler.toString, args := args before}
  require (old.exitCode != 0 && old.stderr.contains "superseded worker turn" && (← epoch) == after)
    "stale host observation reached the writer"
  live
  IO.FS.writeFile gate "release\n"
  let echo : Evidence := ⟨c.derivation, "out", c.output⟩
  let (original, receipt) ← completeHeld pool boundary handle call echo (some (turn "pending"))
  if mode == .nativeLease then
    require (receipt.result.narHash == "sha256-warm-fixture" &&
      ((← IO.FS.readFile (state / "entered")).splitOn "\n").length == 2)
      "wrong mock build receipt or duplicate launch"
  else
    let client : Store.Nix.Client := ⟨c.nixStore, "local"⟩
    let (artifact, _) ← Store.PublicationEvidence.captureAt c.nix client
      ⟨"local", "stock-warm-worker-fixture", "/nix/store"⟩ c.output
    require (receipt.result.artifact == artifact && (← IO.FS.readFile c.output) == c.contents)
      "wrong managed host receipt or realized output"
  checkActive actor 1
  turn "stopped"
  let tombstone ← directory.read
  require (tombstone.revision role == 3 && (tombstone.lookup role).isNone &&
    (← Managed.admitted tx fleet 19).isNone && (← suspended) == "t" &&
    (← c.systemd #["show", "-p", "ActiveState", "--value", c.unit]).trimAscii == "inactive")
    "missing withdrawal or closed gate"
  let observed ← c.unitJournal executor build
  IO.FS.writeFile desired "running"
  turn "pending"
  ready
  turn "running"
  let successor ← c.invocation
  checkActive successor 4
  require (successor != actor && (← suspended) == "f") "replacement lacked a fresh admitted identity"
  replay pool handle call echo original
  require (!observed.1.isEmpty && !observed.2.isEmpty && (← c.unitJournal executor build) == observed &&
    (← pool.readInstance handle identity) == some actor)
    "replay changed the original execution"
  if mode == .nativeLease then
    IO.println "Transferred controller responsibility across one gated mock build and replayed its receipt"
  else
    IO.println "Managed host settled one stock occurrence and replayed it after withdrawal and reactivation"

open Controller.NamedDelivery in
-- Reopen the original receiver after the confirmed probe reply was lost.
-- Its own protected order stays available while the sender files are offline.
private def restartReceiver (program directory : System.FilePath) (order : Order)
    (reference : String) (profile : Json) (invoke : Json → String → IO IO.Process.Output) : IO Unit := do
  let port ← unusedPort
  let target := profile.setObjVal! "port" (toJson port.toNat)
  let file := directory / "resume-only.json"
  let approved := directory / "receiver-order"
  IO.FS.writeFile approved (toJson order).compress
  let config := Json.mkObj [("host", "127.0.0.1"), ("port", toJson port.toNat), ("maxBytes", 1048576),
    ("receiver", order.receiver), ("directory", order.directory), ("resumeOnly", true)]
  let pins := System.FilePath.mk order.directory
  let claim ← IO.ofExcept order.check
  let marker := pins / (claim.key ++ ".delivery.json")
  let original ← IO.FS.readFile marker
  let root := pins / (claim.key ++ ".root-0")
  let args : IO.Process.SpawnArgs := {
    cmd := program.toString
    args := #["--serve-named-receiver", file.toString, approved.toString] }
  let refuse := fun (why : String) => do
    let out ← IO.Process.output args
    require (out.exitCode != 0 && out.stderr.contains why) s!"expected {why}: {out.stderr}"
  for (bad, why) in [(config.setObjVal! "receiver" "other", "invalid named delivery route or receiver"),
      (config.setObjVal! "directory" (toJson directory), "unexpected receiving directory"),
      (config.setObjVal! "preStaged" true, "expected exactly one receiving")] do
    IO.FS.writeFile file bad.compress
    refuse why
  IO.FS.writeFile file config.compress
  IO.FS.rename pins (directory / "original-pins")
  try
    refuse "expected the existing receiving registry"
    require (!(← pins.pathExists)) "resume created a missing volume"
    IO.FS.createDir pins
    refuse "expected the existing receiving registry"
    require (← pins.readDir).isEmpty "resume populated an empty volume"
    IO.FS.removeDir pins
  finally IO.FS.rename (directory / "original-pins") pins
  IO.FS.rename root (directory / "detached")
  try refuse "destination retention is not active"
  finally IO.FS.rename (directory / "detached") root
  let challenge := fun action => Controller.NamedDelivery.Grpc.client ⟨"127.0.0.1", port, 10000⟩ 1048576
    ⟨order, String.ofList (List.replicate 64 'b'), action⟩
  withWorker args do
    await (do
      let .ok reply ← (challenge .probe).toBaseIO | return false
      let .confirmed current := reply.outcome | return false
      return (← IO.ofExcept (order.checkReport current)) == reference) "recovered receiver unavailable"
    let .refused := (← challenge .install).outcome | throw (IO.userError "resume accepted Install")
    let record ← IO.ofExcept (Json.parse original)
    let report ← IO.ofExcept (record.getObjVal? "report")
    for changed in [Json.null, report.setObjVal! "tag" "replaced"] do
      let bytes := (record.setObjVal! "report" changed).compress
      IO.FS.writeFile marker bytes
      try
        require ((← invoke target "resume").exitCode != 0 && (← IO.FS.readFile marker) == bytes)
          "resume accepted or repaired a changed marker"
      finally IO.FS.writeFile marker original
    IO.FS.rename root (directory / "detached")
    try
      require ((← invoke target "resume").exitCode != 0 && !(← root.pathExists))
        "resume restored a detached root"
    finally IO.FS.rename (directory / "detached") root
    let confirmed ← invoke target "resume"
    require (confirmed.exitCode == 0 && confirmed.stdout.trimAscii == "confirmed")
      s!"missing grouped confirmation: {confirmed.stderr}"
    let observed ← invoke target "observe"
    require (observed.exitCode == 0 && (← IO.FS.readFile marker) == original)
      s!"missing grouped receiver observation: {observed.stderr}"
  let skipped ← invoke target "resume"
  require (skipped.exitCode == 0 && skipped.stdout.trimAscii == "skipped") "grouped replay contacted receiver"
  require ((← invoke target "observe").exitCode != 0) "offline receiver supplied a live observation"

open Controller.NamedDelivery Store in
-- The replacement has no worker configuration, order file or upload route.
-- A real receiving registry answers each separate invocation over gRPC.
private def groupedPublication (issuer directory nixStore receiverProgram : System.FilePath)
    (queue : Json) (server : Sql.Postgres.ServiceTarget) (tx : Sql.Postgres.Transaction)
    (event : Issuance.Stored) : IO Unit := do
  let file := directory / "publication.json"
  let order := directory / "order"
  let saved := directory / "order.issuance"
  let identity ← Postgres.Journal.provision tx
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    let .v4 addr ← listener.getSockName | throw (IO.userError "missing publication listener")
    listener.listen 1
    let profile := Json.mkObj [("postgres", toJson server), ("identity", identity),
      ("project", "demo"), ("jobset", "ci"), ("groupedManaged", true), ("managedWarmQueue", queue),
      ("receiver", event.order.receiver), ("directory", event.order.directory),
      ("host", "127.0.0.1"), ("port", toJson addr.port.toNat), ("maxBytes", 1048576), ("deadlineMs", 15000)]
    let invoke := fun (cfg : Json) (action : String) => do
      IO.FS.writeFile file cfg.compress
      let args := #[s!"--{action}-publication", file.toString, "ready"]
      IO.Process.output {
        cmd := issuer.toString
        args := if action == "reserve" then args.push order.toString else args}
    let reject := fun cfg action (reason : String) => do
      let result ← invoke cfg action
      require (result.exitCode != 0 && result.stderr.contains reason) s!"expected {reason}: {result.stderr}"
    let original ← IO.FS.readBinFile saved
    try
      IO.FS.writeFile saved (toJson {event with registration? := some (Json.mkObj [])}).compress
      reject profile "reserve" "wrong named publication issue"
    finally IO.FS.writeBinFile saved original
    reject (profile.setObjVal! "archive" .null) "reserve" "unsupported grouped issuer field"
    reject (profile.setObjVal! "groupedManaged" false) "reserve" "expected one managed offer"
    require ((← tx "SELECT count(*) FROM hydra_named_publication.issues" true) == "0")
      "accepted a crossed grouped registration"
    for _ in [:2] do
      let reserved ← invoke profile "reserve"
      require (reserved.exitCode == 0) s!"missing grouped reservation: {reserved.stderr}"
    let claim ← IO.ofExcept event.order.check
    let some bin := nixStore.parent | throw (IO.userError "missing Nix binary directory")
    let nix := bin / "nix"
    let receiver := s!"local?root={directory}/receiver-store"
    let (registry, _) ← Retention.openLocal nix ⟨nixStore, "local"⟩ (directory / "pins")
      claim.destination "/nix/store"
    let receive ← NamedReceipt.Receiver.openCallWith event.order registry (fun _ _ _ => pure ())
    let actions ← IO.mkRef (#[] : Array Action)
    let dropped ← IO.mkRef (none : Option String)
    let exchange := fun action (lose : Bool) => do
      let accepted ← listener.accept.asTask
      let handler := Controller.NamedDelivery.Grpc.handler 1048576 fun request => do
        actions.modify (·.push request.action)
        let reply ← receive request
        if lose then
          let .confirmed report := reply.outcome | throw (IO.userError "missing probe confirmation")
          dropped.set (some (← IO.ofExcept (event.order.checkReport report)))
          throw (IO.userError "lost grouped confirmation")
        return reply
      let peer ← IO.asTask (prio := .dedicated) (do
        let socket ← Async.ofAsyncTask accepted
        try H2.serveTransportAsync (H2.tcpTransportAsync socket) handler
        finally socket.close : Async Unit).block
      try invoke profile action
      finally IO.cancel peer
    IO.FS.rename order (directory / "offline")
    IO.FS.rename saved (directory / "offline.issuance")
    try
      reject (profile.setObjVal! "directory" (toJson directory)) "resume" "wrong named publication issue"
      reject (profile.setObjVal! "identity" "other") "resume" "wrong named publication history"
      let need ← exchange "resume" false
      require (need.exitCode != 0 && need.stderr.contains "publication requires original uploader")
        s!"unresolved grouped upload: {need.stderr}"
      discard <| IO.Process.run {cmd := nix.toString, args := #["copy", "--from",
        s!"local?root={directory}/source-store", "--to", receiver, claim.root.path]}
      let installed ← receive ⟨event.order, String.ofList (List.replicate 64 'a'), .install⟩
      let .confirmed report := installed.outcome | throw (IO.userError "grouped installation failed")
      let reference ← IO.ofExcept (event.order.checkReport report)
      IO.FS.writeFile (directory / "reference") reference
      let lost ← exchange "resume" true
      require (lost.exitCode != 0 && (← dropped.get) == some reference &&
        (← actions.get) == #[.probe, .probe] &&
        (← tx "SELECT count(*) FROM hydra_named_publication.confirmations" true) == "0")
        "lost grouped probe became a confirmation"
      restartReceiver receiverProgram directory event.order reference profile invoke
      let observed ← exchange "observe" false
      require (observed.exitCode == 0 && (← actions.get) == #[.probe, .probe, .observe reference])
        s!"changed grouped observation challenge: {observed.stderr}"
    finally
      IO.FS.rename (directory / "offline") order
      IO.FS.rename (directory / "offline.issuance") saved
  finally listener.close
  IO.println "Grouped publication confirmed after a lost receiver reply and rechecked the original reference"

open Controller Controller.NamedEvaluationMaterialization.Postgres
  Controller.NamedRealizationConsumer.Postgres.ManagedObservation in
-- Continue a real grouped setup, after the evaluator has stopped. Only the
-- worker manager and build commands are simulated. Nix owns the actual roots.
private def groupedIssue (psql service issuer input directory nixStore receiverProgram : System.FilePath) : IO Unit := do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile input))
  let queue ← IO.ofExcept (config.getObjVal? "managedWarmQueue")
  let c : ScheduledConfig.Config ← IO.ofExcept (Lean.fromJson? queue)
  let scope := (toJson ("demo", "ci")).compress
  let e ← c.evaluator.open psql #[scope] .ordinary
  let d ← c.destination.open psql #[] .managedWarm
  let server := c.destination.ledger
  let tx := (server.connection psql).transaction
  let link : ManagedWarm.GroupLink :=
    ⟨⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩,
      ⟨tx, tx, d.config⟩, ⟨c.wireHistory, c.scope⟩, c.rule⟩
  let render := NamedPlacement.encodeOffer d.config.limits
  let id ← IO.ofExcept (Evaluator.JournalAuthority.parse c.rule.authority)
  let some (_, some (item, key)) ← ScheduledObservation.inspectGroup link render scope "ready".toUTF8
      c.evaluationPlacement id | throw (IO.userError "missing registered group")
  let group ← observe (tx · true) d.config c.wireHistory c.scope c.rule item key
  let #[a, b] := Array.ofFn (fun i => (group.inputs i).call) | throw (IO.userError "expected two offers")
  let fleet := NamedDelivery.Postgres.Managed.originalFleet d.config c.wireHistory c.scope group
  let pool ← Managed.reopen tx fleet 20
  let gate ← Managed.openLedger tx fleet
  let actor ← IO.ofExcept (WorkerInstance.parse "original-20")
  let next ← IO.ofExcept (WorkerInstance.parse "replacement-20")
  let endpoint : Transport.Grpc.Endpoint := ⟨"127.0.0.1", ← unusedPort, 5000⟩
  let dir := directory / "execution"
  let boundary ← Boundary.openNew dir
  let worker := directory / "worker.json"
  let cfg := ((settings server fleet dir endpoint.port "fixture-system").setObjVal! "claimant" (toJson (20 : UInt64))).setObjVal!
    "launchScopes" (.arr #[.mkObj [("key", "ci"), ("systems", toJson #["fixture-system"])]])
  IO.FS.writeFile worker cfg.compress
  let target : NamedDelivery.Issue.Target := ⟨"receiver", (directory / "pins").toString⟩
  let policy := (((config.setObjVal! "worker" (toJson worker)).setObjVal! "workerInstance" actor.text).setObjVal!
    "registry" (toJson (directory / "worker-pins"))).setObjVal! "destination" (toJson target)
  let file := directory / "issuer.json"
  let order := directory / "order"
  let stored := directory / "order.issuance"
  let issue := fun (p : Json) (reason : Option String) => do
    IO.FS.writeFile file p.compress
    let run ← IO.Process.output {cmd := issuer.toString, args := #[file.toString, "ready", order.toString]}
    match reason with
    | none => require (run.exitCode == 0) s!"grouped issuance failed: {run.stderr}"
    | some msg =>
      require (run.exitCode != 0 && run.stderr.contains msg && !(← order.pathExists))
        s!"expected refusal {msg}: {run.stderr}"
  issue policy (some "missing successful grouped placement")
  let .grant (.recorded .rejected) ← pool.store.grant key a.operation a.request
    | throw (IO.userError "expected first refusal")
  pool.store.reserve key
  let .grant (.recorded (.granted 0)) ← pool.store.grant key b.operation b.request
    | throw (IO.userError "expected second grant")
  issue policy (some "missing successful grouped placement")
  gate.reopen 20 actor
  let h := b.handle 0
  let call := readReply endpoint fleet.scope h
  let selected := (← IO.FS.readFile (directory / "selected")).trimAscii.toString
  withWorker (startArgs service worker directory actor) do
    await (Grpc.RouteCheck.client endpoint (fleet.route 20)) "grouped worker unavailable"
    require ((← call .bind) == .binding .bound && (← call .start) == .start .started)
      "grouped worker could not start"
    IO.FS.writeFile (directory / "finish-build") ""
    discard <| completeHeld pool boundary h call ⟨derivation, "out", selected⟩
  gate.reopen 20 next
  let .terminal (.succeeded bytes) ← pool.store.read key | throw (IO.userError "missing managed result")
  let alter := fun sql => discard <| tx s!"UPDATE hydra_resource_reserved.recoverable_requests
    SET {sql} WHERE request_id = {key.request} AND generation = {key.generation}" false
  try
    alter "state = 'failed', success_reference = NULL"
    issue policy (some "missing successful grouped placement")
  finally alter s!"state = 'succeeded', success_reference = decode('{Sql.encodeBlob bytes}', 'hex')"
  issue (policy.setObjVal! "workerInstance" next.text) (some "different grouped worker assignment")
  issue (policy.setObjVal! "controlledIntake" true) (some "incompatible grouped issuer")
  let dest ← IO.ofExcept (queue.getObjVal? "destination")
  issue (policy.setObjVal! "managedWarmQueue" (queue.setObjVal! "destination"
    (dest.setObjVal! "admissionPolicy" .null))) (some "unsupported grouped issuer")
  issue (policy.setObjVal! "managedWarmQueue" (queue.setObjVal! "scope" (toJson c.wireHistory)))
    (some "managed issuance belongs to another fleet")
  IO.FS.writeFile worker (cfg.setObjVal! "claimants" (toJson (#[20, 19] : Array UInt64))).compress
  try issue policy (some "invalid grouped issuer roster")
  finally IO.FS.writeFile worker cfg.compress
  issue (policy.setObjVal! "groupedManaged" false) (some "expected one managed offer")
  IO.FS.writeFile worker (cfg.setObjVal! "claimant" (toJson (19 : UInt64))).compress
  try issue policy (some "different grouped worker assignment")
  finally IO.FS.writeFile worker cfg.compress
  let root := System.FilePath.mk (← IO.FS.readFile (directory / "output-link")).trimAscii.toString
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid managed receipt")
  let terminal ← IO.ofExcept (Json.parse text)
  let result ← IO.ofExcept (terminal.getObjVal? "result")
  let crossed := terminal.setObjVal! "result" (result.setObjVal! "narHash" "changed")
  let receipt := fun value => alter s!"success_reference = decode('{Sql.encodeBlob value}', 'hex')"
  try
    receipt crossed.compress.toUTF8
    issue policy (some "named source differs from terminal artifact")
  finally receipt bytes
  require ((← root.symlinkMetadata).type == .symlink && !(← stored.pathExists))
    "group refusal handed off provisional protection"
  issue policy none
  let accepted : NamedDelivery.Issuance.Stored ← NamedDelivery.Command.readExact stored
  let claim ← IO.ofExcept accepted.order.check
  let some winner := accepted.winner? | throw (IO.userError "missing grouped winner")
  require (accepted.citation.offers == Array.ofFn (NamedDelivery.Postgres.Managed.placementOffer group) &&
    winner.handle == h && accepted.order.receiver == target.receiver &&
    accepted.order.directory == target.directory && claim.root.path == selected &&
    claim.table.size == 2 && !(← root.symlinkMetadata.toBaseIO).isOk) "changed grouped placement"
  let original ← IO.FS.readBinFile stored
  IO.FS.removeFile order
  for changed in [{target with receiver := "other"}, {target with directory := dir.toString}] do
    issue (policy.setObjVal! "destination" (toJson changed)) (some "changed managed issuance event")
  discard <| IO.Process.run {cmd := nixStore.toString, args := #["--store",
    s!"local?root={directory}/source-store", "--gc"]}
  issue policy none
  require ((← IO.FS.readBinFile stored) == original && (← NamedDelivery.Command.readExact order) == accepted.order)
    "grouped replay changed the issuance"
  groupedPublication issuer directory nixStore receiverProgram queue server tx accepted
  IO.println "Grouped issuer retained the original second placement across replacement, GC and replay"

def main : List String → IO Unit
  | ["grouped-issue", psql, service, issuer, input, directory, nixStore, receiverProgram] =>
    groupedIssue psql service issuer input directory nixStore receiverProgram
  | ["installation", psql, setup, scheduler, profile, template, directory] =>
    installation psql setup scheduler profile template directory
  | ["leased-native", file, scheduler] => lifecycle file scheduler .nativeLease
  | ["leased", file, scheduler] => lifecycle file scheduler .leased
  | ["lifecycle", file, scheduler] => lifecycle file scheduler .stock
  | ["stock-local", file] => stock file .scoped
  | ["stock", file] => stock file
  | ["cold", psql, service, profile, directory, scheduler] =>
    cold psql service profile directory scheduler false
  | ["retained", psql, service, profile, directory, scheduler] =>
    cold psql service profile directory scheduler true
  | ["controlled", psql, service, profile, directory, scheduler] =>
    exercise psql service profile directory (some scheduler) none true
  | ["poll", psql, service, profile, directory, scheduler] => polling psql service profile directory scheduler
  | ["highs", psql, service, profile, directory, scheduler, highs] =>
    exercise psql service profile directory (some scheduler) (some highs)
  | [psql, service, profile, directory, scheduler] =>
    exercise psql service profile directory (some scheduler)
  | [psql, service, profile, directory] => exercise psql service profile directory
  | _ => throw (IO.userError "expected stock CONFIG or PostgreSQL, service, libpq profile and fixture directory")
