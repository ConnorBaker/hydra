import HydraSqlPostgres.Service
import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
import HydraRegistryRpc.JobsetRunRegistry.Grpc
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistrySQLite.JobsetRunRegistry
import HydraTransport.Grpc
import Lean.Data.Json
import HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import HydraTestSupport.Assertions

open Hydra.Controller Lean Std.Async Std.Net
open Hydra.Controller.JobsetRunRegistry (Registration Run)
open Hydra.TestSupport (require)

private abbrev RPC := JobsetRunRegistry.Grpc.ByteRegistry
private abbrev Endpoint := JobsetRunRegistry.Grpc.Endpoint

private def scope := ByteArray.mk #[255, 0, 4]
private def otherScope := "other scope".toUTF8
private def authority := "joint-trigger-history"
private def trigger := ByteArray.mk #[200, 10, 0, 255]
private def cutTrigger := ByteArray.mk #[0, 2]
private def freshTrigger := ByteArray.mk #[0, 3]
private def freshSubmission := "next revision".toUTF8
private def submission := ByteArray.mk #[128, 0]
private def binding := ByteArray.mk #[0, 255, 38, 58]
private def candidate := "different source resolution".toUTF8
private def serviceName := "trigger-registry-test"

private def waitFor (description : String) (check : IO Bool) : IO Unit := do
  for _ in [:600] do
    if (← check.toBaseIO) matches .ok true then return ()
    IO.sleep 50
  throw (IO.userError ("timed out " ++ description))

private def registryFor (backend : String) (executable locator : System.FilePath) : IO RPC := do
  if backend == "sqlite" then
    SQLiteJobsetRunRegistry.openRegistry executable locator
  else
    let target : Hydra.Sql.Postgres.ServiceTarget := ⟨serviceName, locator⟩
    PostgresJobsetRunRegistry.openWith (target.connection executable).transaction

private def service := "hydra.registry.v1.JobsetRunRegistry"

private def envelope (scope : ByteArray) : ByteArray :=
  Proto.Wire.encodeBytes (Proto.Wire.encodeBytes ByteArray.empty 1 authority.toUTF8) 2 scope

private def serveCut (backend : String) (executable locator marker : System.FilePath) (port : UInt16) : IO Unit := do
  let registry ← registryFor backend executable locator
  let listener := JobsetRunRegistry.Grpc.register Grpc.Server.empty authority.toUTF8 registry
  -- Interrupt only after the installed callback has produced the response,
  -- before handing it back to the transport. Publish the entire body atomically.
  let request := Proto.Wire.encodeBytes (Proto.Wire.encodeBytes
    (Proto.Wire.encodeBytes (envelope scope) 3 cutTrigger) 4 submission) 5 binding
  let methods := listener.methods.map fun entry =>
    match entry.handler with
    | .clientStream callback =>
      if entry.service == service && entry.method == "Register" then
        { entry with handler := .clientStream fun frames => do
          let response ← callback frames
          if frames == #[request] then
            require (response.2.code == .ok) "registration did not return a successful status before the cut"
            let temp := marker.addExtension "tmp"
            IO.FS.writeBinFile temp response.1
            IO.FS.rename temp marker
            IO.sleep 60000
          return response }
      else entry
    | _ => entry
  let listener := { listener with methods }
  JobsetRunRegistry.Grpc.serveH2c listener { host := "127.0.0.1", port }

private def localhost (port : UInt16) : SocketAddress :=
  .v4 ⟨IPv4Addr.ofParts 127 0 0 1, port⟩

private def localhost6 (port : UInt16) : SocketAddress :=
  .v6 ⟨IPv6Addr.ofParts 0 0 0 0 0 0 0 1, port⟩

private def freePort (address := localhost 0) : IO UInt16 := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind address
    return (← socket.getSockName).port
  finally
    socket.close

private def openAt (port : UInt16) (timeoutMs := 5000) : RPC :=
  JobsetRunRegistry.Grpc.client authority.toUTF8 (pure ⟨"127.0.0.1", port, timeoutMs⟩)

private def stop {stdio : IO.Process.StdioConfig} (child : IO.Process.Child stdio) : IO Unit := do
  if (← child.tryWait).isNone then child.kill
  discard child.wait

private def rejectExtraRequest (port : UInt16) : IO Unit := do
  let connect : SocketAddressV4 := ⟨IPv4Addr.ofParts 127 0 0 1, port⟩
  let deadline := (← IO.monoMsNow) + 5000
  let headers := #[Grpc.Metadata.methodPost, Grpc.Metadata.schemeHttp,
    ⟨":authority".toUTF8, "localhost".toUTF8⟩, Grpc.Metadata.path service "Register",
    Grpc.Metadata.contentTypeGrpc, Grpc.Metadata.teTrailers]
  let request := Proto.Wire.encodeBytes (envelope scope) 3 "multiframe".toUTF8
  Hydra.Transport.Grpc.withConnectionBefore connect deadline fun connection => do
    let body ← Grpc.Message.encodeIO request
    let response ← H2.Client.unaryAsync connection headers (body ++ body)
    let status := Grpc.Client.statusFromHeaders response.headers response.trailers
    unless status.code == .invalidArgument do throw (IO.userError "registry accepted an extra unary request frame")

private def configFor (backend : String) (executable locator : System.FilePath) : Json :=
  -- Exercise the packaged SQLite listener with its default backend.
  let backendFields := if backend == "sqlite" then [("database", toJson locator)]
    else [("backend", toJson backend),
      ("postgres", Json.mkObj [("service", toJson serviceName), ("serviceFile", toJson locator)])]
  Json.mkObj ([("authority", toJson authority), ("executable", toJson executable)] ++ backendFields)

private def endpointProbe (port : UInt16) (executable config directory : System.FilePath) : IO Unit := do
  let endpoint : Endpoint := ⟨"localhost", port, 5000⟩
  let named := JobsetRunRegistry.Grpc.client authority.toUTF8 (pure endpoint)
  require (← (named.lookup scope trigger).map Option.isNone) "system hostname lookup failed"
  let v6 : Endpoint := ⟨"::1", port, 5000⟩
  require (v6.authority == s!"[::1]:{port}" && endpoint.authority == s!"localhost:{port}")
    "gRPC authority did not preserve the requested host and port"
  require ((← (Hydra.Transport.Grpc.systemResolve v6.host port).block) == #[localhost6 port])
    "IPv6 literal changed in resolution"
  let delayed := JobsetRunRegistry.Grpc.client authority.toUTF8 (pure { endpoint with timeoutMs := 30 })
    fun _ _ => do
      Std.Async.sleep (.ofNat 150)
      return #[localhost port]
  let .error (.timeExpired ..) ← (delayed.lookup scope trigger).toBaseIO
    | throw (IO.userError "address resolution escaped the call deadline")
  let unattached := directory / "local-only.json"
  IO.FS.writeFile unattached (Json.mkObj [("authority", toJson authority),
    ("backend", toJson "sqlite"), ("colocatedGateway", toJson true)]).compress
  for bind in ["0.0.0.0:50080", "[::]:50080", "[::1]:50080"] do
    let result ← IO.Process.output { cmd := executable.toString, args := #[unattached.toString, bind] }
    require (result.exitCode != 0 && result.stderr.contains "requires a loopback bind address")
      s!"expected colocated IPv4 loopback rejection at {bind}, got {result.stderr}"
  let .ok port6 ← (freePort (localhost6 0)).toBaseIO
    | return ← IO.println "IPv6 loopback unavailable, skipping native IPv6 listener"
  let listener ← IO.Process.spawn {
    cmd := executable.toString
    args := #[config.toString, s!"[::1]:{port6}"] }
  try
    let client := JobsetRunRegistry.Grpc.client authority.toUTF8 (pure { v6 with port := port6 })
    waitFor "opening the IPv6 listener" ((·.isNone) <$> client.lookup scope trigger)
  finally
    stop listener
  IO.println "Native registry resolved localhost and reached a numeric IPv6 listener"

private abbrev Receipt := Run ByteArray ByteArray

private def sameRun (a b : Receipt) : Bool :=
  a.attempt == b.attempt && a.request == b.request && a.binding == b.binding

private def race (first second : RPC) : IO Receipt := do
  let left ← IO.asTask (prio := .dedicated) (first.ensure scope trigger submission binding)
  let right ← IO.asTask (prio := .dedicated) (second.ensure scope trigger submission candidate)
  let a ← IO.ofExcept (← IO.wait left)
  let b ← IO.ofExcept (← IO.wait right)
  let (accepted, replayed, winner) ← match a, b with
    | .accepted a, .replayed b => pure (a, b, binding)
    | .replayed b, .accepted a => pure (a, b, candidate)
    | _, _ => throw (IO.userError "two physical replicas did not accept only one scoped trigger")
  require (sameRun accepted replayed && accepted.binding == winner && accepted.request == submission)
    "cross-process exact replay changed the run"
  return accepted

private def checkLatest (client : RPC) (fresh : Receipt) : IO Unit := do
  let some (last, latest) ← client.latest scope | throw (IO.userError "scope lost its latest run")
  require (last == freshTrigger && sameRun latest fresh) "fresh revision lost latest position"

private def checkHistory (client : RPC) (first original fresh : Receipt) : IO Unit := do
  let expected := #[(trigger, first), (cutTrigger, original), (freshTrigger, fresh)]
  let inventory ← client.inventory scope
  require (inventory.size == expected.size) "wrong scoped inventory size"
  let mut cursor := (0 : UInt64)
  for (key, run) in expected do
    require (inventory.any fun (k, r) => k == key && sameRun r run) "missing receipt in inventory"
    let #[(k, r)] ← client.page scope cursor 1
      | throw (IO.userError "expected one entry per recovery page")
    require (k == key && sameRun r run && cursor < r.attempt.invocation)
      "recovery page changed the receipt or invocation order"
    cursor := r.attempt.invocation
  let #[(last, tailRun)] ← client.page scope original.attempt.invocation 900
    | throw (IO.userError "exclusive recovery page crossed the scope or skipped the fresh receipt")
  require (last == freshTrigger && sameRun tailRun fresh) "large page changed the new revision"
  require ((← client.page scope cursor 1).isEmpty && (← client.page scope 0 0).isEmpty)
    "tail page or zero limit returned a run"
  checkLatest client fresh

-- A second database can reproduce the cursor, allocated attempt and Latest
-- under the same authority while retaining a different binding in between.
private def independentHistory (tool executable directory : System.FilePath)
    (initial durable fresh : Receipt) : IO Unit := do
  let port ← freePort
  let config := directory / "independent.json"
  IO.FS.writeFile config (configFor "sqlite" tool (directory / "independent.sqlite")).compress
  let listener ← IO.Process.spawn {
    cmd := executable.toString
    args := #[config.toString, s!"127.0.0.1:{port}"] }
  try
    let client := openAt port
    waitFor "opening an independent registry" ((·.isNone) <$> client.lookup scope trigger)
    let .accepted first ← client.ensure scope trigger submission initial.binding
      | throw (IO.userError "independent registry did not start empty")
    require (sameRun first initial) "independent history did not reproduce the first cursor"
    let .accepted other ← client.ensure scope cutTrigger submission candidate
      | throw (IO.userError "independent registry did not accept the alternate binding")
    let .accepted _ ← client.ensure scope freshTrigger freshSubmission candidate
      | throw (IO.userError "independent registry did not advance")
    checkLatest client fresh
    let #[(key, row)] ← client.page scope initial.attempt.invocation 1
      | throw (IO.userError "independent registry lost the middle row")
    let .replayed replay ← client.ensure scope cutTrigger submission candidate
      | throw (IO.userError "independent registry did not replay its own row")
    require (key == cutTrigger && sameRun row other && sameRun row replay &&
      row.attempt == durable.attempt && row.request == durable.request &&
      row.binding == candidate && row.binding != durable.binding)
      "matching invocation and latest receipt failed to expose the different history"
  finally
    stop listener

/-- Keep one opened route while the installed listener restarts on
the same address, with the same configured authority and database path.
All file operations happen between processes on a closed database. -/
private def replacementProbe (sqlite executable directory : System.FilePath) : IO Unit := do
  let database := directory / "replacement.sqlite"
  let saved := directory / "original.sqlite"
  let config := directory / "attached.json"
  IO.FS.writeFile config ((configFor "sqlite" sqlite database).setObjVal! "colocatedGateway" (toJson true)).compress
  let port ← freePort
  let route : JobsetRunRegistry.ColocatedSQLite.Route :=
    { authority, listeners := #[{ port := port.toNat, timeoutMs := some 5000 }] }
  let serve {α : Type} (test : JobsetRunRegistry.ColocatedSQLite.History → RPC → IO α) : IO α := do
    let history ← JobsetRunRegistry.ColocatedSQLite.openRegistry sqlite database authority
    let child ← IO.Process.spawn { cmd := executable.toString, args := #[config.toString, s!"127.0.0.1:{port}"] }
    try
      waitFor "opening attached registry" do
        discard (route.open history)
        return true
      test history (← route.open history)
    finally
      stop child
  let (original, pinned, first) ← serve fun history client => do
    let .accepted row ← client.ensure scope trigger submission binding
      | throw (IO.userError "missing first attached receipt")
    return (history, client, row)
  let stale ← IO.FS.readBinFile database
  let cursor := first.attempt.invocation
  let next ← serve fun history _ => do
    require (history.authority == original.authority) "reattachment changed wire identity"
    let .accepted row ← pinned.ensure scope cutTrigger submission candidate
      | throw (IO.userError "missing second attached receipt")
    return row
  let current := fun (_ : JobsetRunRegistry.ColocatedSQLite.History) (_ : RPC) => do
    let #[(key, row)] ← pinned.page scope cursor 1
      | throw (IO.userError "reattachment lost the continuation")
    require (key == cutTrigger && sameRun row next) "wrong continuation after reattachment"
  serve current
  IO.FS.rename database saved
  serve fun history fresh => do
    require (history.authority != original.authority && (← fresh.page scope 0 1).isEmpty)
      "expected a new empty history at the same path"
    let .error cause ← (pinned.page scope cursor 1).toBaseIO
      | throw (IO.userError "pinned route read from an independent history")
    require (cause.toString.contains "observation unconfirmed: 9 different trigger registry authority")
      "wrong replacement refusal"
  IO.FS.writeBinFile database stale
  serve fun history _ => do
    let #[(key, row)] ← pinned.page scope 0 1
      | throw (IO.userError "stale copy lost the original prefix")
    require (history.authority == original.authority && key == trigger && sameRun row first &&
      (← pinned.page scope cursor 1).isEmpty) "expected the copied attachment to admit a stale tail"
  IO.FS.rename saved database
  serve current

private def exercise (backend : String) (tool locator executable interpreter fixture directory : System.FilePath) :
    IO Unit := do
  let firstPort ← freePort
  let secondPort ← freePort
  require (firstPort != secondPort) "the fixture assigned the same port twice"
  let marker := directory / "after-commit"
  let config := directory / "service.json"
  IO.FS.writeFile config (configFor backend tool locator).compress
  let faulted ← IO.Process.spawn {
    cmd := interpreter.toString
    args := #["-DwarningAsError=true", "--run", fixture.toString, "cut", backend,
      tool.toString, locator.toString, marker.toString, toString firstPort] }
  try
    let survivor ← IO.Process.spawn {
      cmd := executable.toString
      -- A fixed service must ignore ambient libpq settings, even a startup option
      -- that would cause PostgreSQL to reject every connection.
      env := #[("PGOPTIONS", some "-c hydra_invalid_parameter=1")]
      args := #[config.toString, s!"127.0.0.1:{secondPort}"] }
    try
      let first := openAt firstPort
      let second := openAt secondPort
      waitFor "opening the first listener" ((·.isNone) <$> first.lookup scope trigger)
      waitFor "opening the second listener" ((·.isNone) <$> second.lookup scope trigger)
      endpointProbe secondPort executable config directory
      let initial ← race first second
      -- Both addresses are live. Resending after losing the first reply
      -- would silently turn the failed observation into an exact replay.
      let answers ← IO.mkRef #[localhost firstPort, localhost secondPort]
      let route := pure (⟨"registry.example", firstPort, 5000⟩ : Endpoint)
      let client := JobsetRunRegistry.Grpc.client authority.toUTF8 route fun host port => do
        unless host == "registry.example" && port == firstPort do
          throw (IO.userError "resolver lost the configured endpoint")
        answers.get
      let unconfirmed ← IO.asTask (prio := .dedicated) (client.ensure scope cutTrigger submission binding)
      waitFor "waiting for the backend to commit before its reply" marker.pathExists
      let some durable ← second.lookup scope cutTrigger
        | throw (IO.userError "concurrent replica could not see the committed trigger")
      let some (last, high) ← second.latest scope
        | throw (IO.userError "latest missed the pending registration")
      let #[(key, next)] ← second.page scope initial.attempt.invocation 1
        | throw (IO.userError "page missed the pending registration")
      let inventory ← second.inventory scope
      require (last == cutTrigger && key == last && sameRun high durable && sameRun next high &&
        inventory.size == 2 &&
        (inventory.any fun (k, r) => k == trigger && sameRun r initial) &&
        (inventory.any fun (k, r) => k == key && sameRun r durable))
        "replica reads disagreed during the reply gap"
      let encode := JobsetRunRegistry.Grpc.encodeReply authority.toUTF8 scope
      let expected ← IO.ofExcept (encode .accepted #[(cutTrigger, durable)])
      let replay ← IO.ofExcept (encode .replayed #[(cutTrigger, durable)])
      let interrupted ← IO.FS.readBinFile marker
      require (interrupted == expected && interrupted != replay)
        "interrupted Register body did not distinguish fresh acceptance from replay of the same run"
      stop faulted
      require ((← IO.wait unconfirmed) matches .error _) "lost reply supplied a registration result"
      -- The caller retries explicitly. A refused TCP connection can now
      -- fall through to the survivor without sending the request twice.
      let some visible ← client.lookup scope cutTrigger
        | throw (IO.userError "refused connection did not fall through to the second address")
      require (sameRun visible durable && durable.request == submission && durable.binding == binding)
        "address fallback changed the committed receipt"
      answers.set #[]
      require ((← (client.lookup scope cutTrigger).toBaseIO) matches .error _)
        "empty resolution reused an earlier address or supplied an observation"
      answers.set #[localhost secondPort]
      -- Advance this scope before retrying. The new resolution is the fresh
      -- trigger's binding and must not replace the original receipt.
      let .accepted fresh ← client.ensure scope freshTrigger freshSubmission candidate
        | throw (IO.userError "surviving listener did not admit a new revision")
      require (fresh.request == freshSubmission && fresh.binding == candidate &&
        durable.attempt.invocation < fresh.attempt.invocation) "wrong fresh receipt"
      checkLatest client fresh
      let .replayed recovered ← client.ensure scope cutTrigger submission candidate
        | throw (IO.userError "retry through the surviving listener did not recover the original")
      require (sameRun recovered durable) "retry changed the original receipt"
      let .conflict ← client.ensure scope cutTrigger candidate binding
        | throw (IO.userError "changed submission recovered the earlier receipt")
      let .accepted elsewhere ← client.ensure otherScope cutTrigger submission candidate
        | throw (IO.userError "an unrelated scope shared the trigger")
      require (elsewhere.attempt != recovered.attempt) "different scopes shared the durable invocation"
      checkHistory client initial durable fresh
      if backend == "sqlite" then independentHistory tool executable directory initial durable fresh
      let wrong := JobsetRunRegistry.Grpc.client "wrong authority".toUTF8 (pure ⟨"127.0.0.1", secondPort, 5000⟩)
      require ((← (wrong.lookup scope trigger).toBaseIO) matches .error _)
        "registry served an observation under another logical authority"
      let huge := ByteArray.mk (Array.replicate (64 * 1024) 1)
      require ((← (client.ensure scope "oversized".toUTF8 submission huge).toBaseIO) matches .error _)
        "oversized registry request was accepted"
      require (← (client.lookup scope "oversized".toUTF8).map Option.isNone)
        "oversized call changed the registry"
      rejectExtraRequest secondPort
      require (← (client.lookup scope "multiframe".toUTF8).map Option.isNone)
        "first frame of an invalid unary request registered work"
      IO.println s!"Native gRPC recovered exact trigger receipts across {backend} listener processes"
    finally
      stop survivor
  finally
    stop faulted
  if backend == "sqlite" then replacementProbe tool executable directory

private def volumeRows (count : Nat) (kib : Nat := 60) : Array (ByteArray × Run ByteArray ByteArray) :=
  let payload := ByteArray.mk (Array.replicate (kib * 1024) 171)
  (List.range count).toArray.map fun index =>
    ⟨(toString index).toUTF8, ⟨submission, payload, ⟨(index + 1).toUInt64, 0⟩⟩⟩

private def observedRows (key : ByteArray) : Array (ByteArray × Run ByteArray ByteArray) :=
  let row (id : ByteArray) (n : UInt64) (attempt := 0) :=
    (id, (⟨submission, binding, ⟨n, attempt⟩⟩ : Run ByteArray ByteArray))
  let a := row ByteArray.empty 1
  let b := row trigger 2
  if key == "repeat-trigger".toUTF8 then #[a, b, row ByteArray.empty 3]
  else if key == "repeat-invocation".toUTF8 then #[a, b, row cutTrigger 1 1]
  else if key == "unordered".toUTF8 then #[b, a]
  -- Pre-existing provider rows can exceed the RPC Register input limit.
  else if key == "large-page".toUTF8 then volumeRows 256 70
  else volumeRows (if key == otherScope then 300 else 256)

-- Size, order and key uniqueness are independent. The first refusal is
-- observable even if all three checks would fail. A plain inventory has no cursor.
open JobsetRunRegistry.Grpc in
#guard Id.run do
  let rows := observedRows "repeat-trigger".toUTF8
  let failure {α : Type} (r : Except String α) := match r with
    | .error m => m
    | .ok _ => ""
  let page := fun after limit => failure (accept (.page after limit) (.observed, rows))
  let fresh := Command.register trigger submission candidate
  let old := (trigger, (⟨submission, binding, ⟨1, 0⟩⟩ : Run ByteArray ByteArray))
  return page 1 2 == "trigger registry returned more than the requested page" &&
    page 1 3 == "trigger registry page is not ordered after the exclusive cursor" &&
    page 0 3 == "trigger registry repeated a trigger or invocation" &&
    (accept .inventory (.observed, observedRows "unordered".toUTF8)).isOk &&
    failure (accept fresh (.accepted, #[old])) == "fresh trigger registry reply changed the candidate binding" &&
    (accept fresh (.replayed, #[old])).isOk

private def serveVolume (port : UInt16) (multiframe := false) : IO Unit := do
  let database : RPC := {
    ensure := fun _ _ _ _ => pure .conflict
    lookup := fun _ _ => pure none
    latest := fun _ => pure none
    inventory := fun scope => pure (observedRows scope)
    page := fun scope after count => do
      if scope == "outage".toUTF8 then throw (IO.userError "registry offline")
      let start := after.toNat
      return (observedRows scope).extract start
        (start + count) }
  let normal := JobsetRunRegistry.Grpc.register Grpc.Server.empty authority.toUTF8 database
  let server ← if multiframe then do
      let payload := Proto.Wire.encodeUInt32 (envelope scope) 3 1
      let peer := Grpc.Server.empty.registerServerStream service "Latest" (fun _ => pure (#[payload, payload], .ok))
      -- Break request pairing deliberately. Return a real empty reply
      -- for cursor 256 even when this client requests cursor zero.
      let some ⟨_, _, .clientStream page⟩ := normal.methods.find? (fun m => m.service == service && m.method == "Page")
        | throw (IO.userError "missing registry Page listener")
      let tail := Proto.Wire.encodeUInt32 (Proto.Wire.encodeUInt32 (envelope scope) 6 256) 7 1
      pure (Hydra.Transport.Grpc.registerUnary peer service "Page" (fun _ => page #[tail]))
    else pure normal
  -- Require identity encoding for Inventory. Otherwise the repeated bytes
  -- compress to a few reads and never exercise the 200-receive cutoff.
  let inventory := Grpc.Metadata.path service "Inventory"
  let handler : H2.StreamHandler := server.handlerFor
  Hydra.Transport.Grpc.listenH2c { host := "127.0.0.1", port } fun stream headers data ended sent =>
    let headers := if headers.any (fun h => h.name == inventory.name && h.value == inventory.value)
      then headers.filter (·.name != "grpc-accept-encoding".toUTF8) else headers
    handler stream headers data ended sent

private def checkListenerWidth : IO Unit := do
  let calls ← IO.mkRef #[]
  let database : RPC := {
    ensure := fun _ _ _ _ => pure .conflict
    lookup := fun _ _ => pure none
    latest := fun _ => pure none
    inventory := fun _ => pure #[]
    pageCeiling := some ⟨255, by decide⟩
    page := fun _ _ width => do
      calls.modify (·.push width)
      return #[] }
  let server := JobsetRunRegistry.Grpc.register Grpc.Server.empty authority.toUTF8 database
  let some ⟨_, _, .clientStream page⟩ := server.methods.find? (fun m => m.service == service && m.method == "Page")
    | throw (IO.userError "missing registry Page listener")
  let request := fun width => Proto.Wire.encodeUInt32 (Proto.Wire.encodeUInt32 (envelope scope) 6 1) 7 width
  let (_, accepted) ← page #[request 255]
  require (accepted.code == .ok && (← calls.get) == #[255]) "listener refused the supported page width"
  let (body, refused) ← page #[request 256]
  require (refused.code == .unavailable && body.isEmpty && (← calls.get) == #[255])
    "listener dispatched or answered an unsupported page width"
  let (invalid, large) ← page #[ByteArray.mk (Array.replicate (JobsetRunRegistry.Grpc.maxRequestBytes + 1) 255)]
  require (invalid.isEmpty && large == .resourceExhausted "unary request exceeds its size limit" &&
      (← calls.get) == #[255]) "oversized Page was decoded or dispatched"

private def volumeProbe (interpreter fixture : System.FilePath) : IO Unit := do
  checkListenerWidth
  let normal ← freePort
  let multiframe ← freePort
  require (normal != multiframe) "the volume fixture reassigned its port"
  let launch := fun mode port => IO.Process.spawn {
    cmd := interpreter.toString
    args := #["-DwarningAsError=true", "--run", fixture.toString, mode, toString port] }
  let server ← launch "serve-volume" normal
  try
    let client := openAt normal
    waitFor "opening the larger response listener" ((·.isNone) <$> client.lookup scope trigger)
    -- Two rows for one trigger can pass both cursor and size checks.
    let rejects := fun read => do
      let .error cause ← (read : IO (Array (ByteArray × Run ByteArray ByteArray))).toBaseIO
        | throw (IO.userError "accepted a repeated trigger or invocation")
      require (cause.toString.contains "repeated a trigger or invocation")
        s!"unexpected registry error {cause}"
    rejects (client.page "repeat-trigger".toUTF8 0 3)
    rejects (client.inventory "repeat-trigger".toUTF8)
    rejects (client.inventory "repeat-invocation".toUTF8)
    let shuffled ← client.inventory "unordered".toUTF8
    require (shuffled.map (·.2.attempt.invocation) == #[2, 1])
      "inventory check changed the supplied listing"
    let page ← client.page scope 0 80
    require (page.size == 80 && page.foldl (fun n entry => n + entry.2.binding.size) 0 > 4 * 1024 * 1024)
      "a complete recovery page above the library's default unary limit was not readable"
    -- Allow 20 seconds only for the uncompressed 15 MiB transfer under
    -- concurrent builds. This checks completeness across more than 200 reads.
    let inventoryTimeoutMs := 20000
    let inventory ← try (openAt normal inventoryTimeoutMs).inventory scope
      catch cause => throw (IO.userError s!"15 MiB registry inventory failed: {cause}")
    require (inventory.size == 256 && inventory.back?.any (fun entry => entry.2.attempt.invocation == 256) &&
        inventory.foldl (fun n entry => n + entry.2.binding.size) 0 == 15 * 1024 * 1024)
      "a snapshot requiring more than 200 receives lost entries"
    let buffered := openAt normal inventoryTimeoutMs
    let large := "large-page".toUTF8
    let .error tooLarge ← (buffered.page large 0 256).toBaseIO
      | throw (IO.userError "oversized Page supplied an observation")
    require (tooLarge.toString.contains "observation unconfirmed: 8" &&
      tooLarge.toString.contains "reply exceeds its size limit") "wrong oversized Page refusal"
    let .error unavailable ← (client.page "outage".toUTF8 0 1).toBaseIO
      | throw (IO.userError "unavailable Page supplied an observation")
    require (unavailable.toString.contains "observation unconfirmed: 14") "wrong Page outage status"
    let retry ← buffered.page large 0 2
    require (retry.map (·.2.attempt.invocation) == #[1, 2] &&
      (← buffered.page large 256 1).isEmpty) "lost rows or invented a tail after refusal"
    require ((← client.page scope 0 1).map (·.2.attempt.invocation) == #[1] &&
      (← client.page scope 256 1).isEmpty) "wrong cursor controls"
    let .error oversized ← (client.inventory otherScope).toBaseIO
      | throw (IO.userError "oversized inventory supplied an observation")
    require (oversized.toString.contains "reply exceeds its size limit")
      "oversized inventory was not distinguished from a complete observation"
    let capped ← (openAt normal inventoryTimeoutMs).page otherScope 0 300
    require (capped.size == 256 && capped.back?.any (fun entry => entry.2.attempt.invocation == 256))
      "the v1 page limit did not preserve the first 256 entries"
    let tail ← client.page otherScope 280 40
    require (tail.size == 20 && tail.back?.any (fun entry => entry.2.attempt.invocation == 300))
      "oversized snapshot did not retain the valid cursor pages"
  finally
    stop server
  let peer ← launch "serve-multiframe" multiframe
  try
    let client := openAt multiframe
    waitFor "opening the multiframe peer" do
      let .error cause ← (client.latest scope).toBaseIO | return false
      return cause.toString.contains "requires one unary reply"
    require ((← client.page scope 0 1).isEmpty) "unpaired empty reply was distinguishable by cursor"
    let .error crossed ← (client.page otherScope 0 1).toBaseIO
      | throw (IO.userError "accepted an empty reply for a different scope")
    require (crossed.toString.contains "different authority or scope") "wrong crossed scope refusal"
  finally
    stop peer
  IO.println "Native registry reads a 15 MiB inventory and rejects oversized or multiframe observations"

private def attachmentProbe (sqlite directory : System.FilePath) : IO Unit := do
  let database := directory / "guarded-registry.sqlite"
  let retired := directory / "guarded-registry-before.sqlite"
  let (prior, bindingBefore) ← SQLiteJobsetRunRegistry.openAttachedRegistry sqlite database authority.toUTF8
  let history : JobsetRunRegistry.ColocatedSQLite.History := ⟨prior, bindingBefore⟩
  for host in ["127.0.0.2", "::1", "0.0.0.0"] do
    let route : JobsetRunRegistry.ColocatedSQLite.Route :=
      { authority, listeners := #[{ host := some host, port := 50080 }] }
    let .error cause ← (route.open history).toBaseIO
      | throw (IO.userError s!"attached trigger route accepted {host}")
    require (cause.toString.contains "require a loopback address")
      s!"attached trigger route attempted a connection to {host}"
  let .accepted original ← prior.ensure scope trigger submission binding
    | throw (IO.userError "guarded SQLite registration failed")
  let (reopened, exact) ← SQLiteJobsetRunRegistry.openAttachedRegistry sqlite database authority.toUTF8
  require (bindingBefore.identity == exact.identity) "reattachment changed the original SQLite history binding"
  let .replayed replayed ← reopened.ensure scope trigger submission candidate
    | throw (IO.userError "guarded SQLite reopening did not recover the original invocation")
  require (replayed.attempt == original.attempt && replayed.binding == binding)
    "guarded SQLite reopening changed attribution"
  require ((← (SQLiteJobsetRunRegistry.openAttachedRegistry sqlite database "another name".toUTF8).toBaseIO)
    matches .error _) "reattachment renamed the retained logical authority"
  IO.FS.rename database retired
  let (substitute, different) ← SQLiteJobsetRunRegistry.openAttachedRegistry sqlite database authority.toUTF8
  require (different.identity != exact.identity) "the replacement file reused the retired registry's identity"
  require ((← (prior.ensure scope cutTrigger submission candidate).toBaseIO) matches .error _)
    "an already open attachment wrote to a replacement file at the same path"
  require ((← (prior.lookup scope trigger).toBaseIO) matches .error _)
    "an already open attachment read absence from another registry"
  require (← (substitute.inventory scope).map Array.isEmpty) "the mismatched attachment changed the replacement history"
  let (retained, _) ← SQLiteJobsetRunRegistry.openAttachedRegistry sqlite retired authority.toUTF8
  let some recovered ← retained.lookup scope trigger | throw (IO.userError "the original registration disappeared")
  require (recovered.attempt == original.attempt && recovered.binding == original.binding)
    "the failed operation modified the original registry"

open Hydra.Controller.JobsetRunRegistry (InvocationRange ScopeOwner ScopeOwners AdmissionPolicy Allocation Assignment)

private def withPostgresOwner (seed : Bool) (tool listener directory : System.FilePath)
    (owner : String) (check : RPC → IO Unit) : IO Unit := do
  let ranges : Array InvocationRange := #[⟨"east", 101, 102⟩, ⟨"west", 201, 202⟩]
  let allocation ← IO.ofExcept (Allocation.reserve owner ranges)
  let owners : Array ScopeOwner := #[⟨"app", "jobs", "east"⟩, ⟨"tools", "jobs", "west"⟩]
  let plan ← IO.ofExcept (ScopeOwners.check owner ranges (toJson owners))
  let quota := Json.mkObj [("pool", toJson "shared"), ("authority", toJson "worker"), ("slots", toJson 1)]
  let policy : AdmissionPolicy := ⟨String.ofList (List.replicate 64 'a'), ScopeOwners.bind (some plan) quota⟩
  let pin ← IO.ofExcept (Assignment.qualified allocation policy)
  let config := directory / s!"{owner}.json"
  let settings := Json.mkObj [("authority", toJson owner), ("backend", toJson "postgres"),
    ("executable", toJson tool), ("invocationRanges", toJson ranges), ("admissionPolicy", toJson policy),
    ("postgres", Json.mkObj [("service", toJson owner), ("serviceFile", toJson (directory / "service.conf"))])]
  let port ← freePort
  let args := #[config.toString, s!"127.0.0.1:{port}"]
  if !seed && owner == "east" then
    -- The local scopes are identical. Only the other owner's scope changed.
    let changed := owners.set! 1 ⟨"tools", "other", "west"⟩
    let drift := { policy with quota := quota.setObjVal! "scopeOwners" (toJson changed) }
    IO.FS.writeFile config (settings.setObjVal! "admissionPolicy" (toJson drift)).compress
    let rejected ← IO.Process.output { cmd := listener.toString, args }
    require (rejected.exitCode != 0 && rejected.stderr.contains "Jobset registry invocation assignment differs")
      s!"PostgreSQL failed to reject changed peer ownership: {rejected.stderr}"
  IO.FS.writeFile config settings.compress
  if seed then
    discard (IO.Process.run { cmd := listener.toString, args := #["--initialize", config.toString] })
  let child ← IO.Process.spawn { cmd := listener.toString, args }
  try
    let client := JobsetRunRegistry.Grpc.client pin.binding (pure ⟨"127.0.0.1", port, 5000⟩)
    waitFor s!"opening the {owner} registry" ((·.isNone) <$> client.lookup plan.probe freshTrigger)
    check client
  finally
    stop child

private def crossed (action : IO α) : IO Unit := do
  let .error cause ← action.toBaseIO | throw (IO.userError "listener answered for another owner's scope")
  require (cause.toString.contains "trigger registry operation could not be confirmed")
    s!"unexpected crossed scope failure: {cause}"

private def postgresOwners (phase : String) (tool listener directory : System.FilePath) : IO Unit := do
  require (phase == "seed" || phase == "recover") "expected seed or recover"
  let seed := phase == "seed"
  let serve := withPostgresOwner seed tool listener directory
  serve "east" fun east => serve "west" fun west => do
    let app := (toJson ("app", "jobs")).compress.toUTF8
    let tools := (toJson ("tools", "jobs")).compress.toUTF8
    let routes : List (RPC × ByteArray × ByteArray × Receipt) := [
      (east, app, tools, ⟨submission, binding, ⟨101, 0⟩⟩),
      (west, tools, app, ⟨submission, candidate, ⟨201, 0⟩⟩)]
    -- After PostgreSQL restart, observe both registrations before any retry.
    for (client, localScope, _, expected) in routes do
      if seed then
        let .accepted actual ← client.ensure localScope trigger submission expected.binding
          | throw (IO.userError "PostgreSQL refused a local registration")
        require (sameRun actual expected) "wrong original scoped receipt"
      let some retained ← client.lookup localScope trigger | throw (IO.userError "missing scoped registration")
      require (sameRun retained expected) "PostgreSQL lookup changed the original receipt"
    for (client, localScope, foreign, expected) in routes do
      crossed (client.lookup foreign trigger)
      crossed (client.ensure foreign trigger submission binding)
      let .replayed original ← client.ensure localScope trigger submission ByteArray.empty
        | throw (IO.userError "local scoped retry failed")
      require (sameRun original expected) "local scoped retry changed attribution"
      let .conflict ← client.ensure localScope trigger freshSubmission candidate
        | throw (IO.userError "changed submission replaced the original")
      if !seed then
        let .accepted next ← client.ensure localScope freshTrigger freshSubmission candidate
          | throw (IO.userError "crossed registration consumed a local invocation")
        let #[(a, first), (b, last)] ← client.page localScope 0 2
          | throw (IO.userError "missing local registrations")
        require (a == trigger && b == freshTrigger && sameRun first expected && sameRun last next &&
          sameRun next ⟨freshSubmission, candidate, ⟨expected.attempt.invocation + 1, 0⟩⟩)
          "wrong retained or fresh receipt after PostgreSQL restart"
  IO.println s!"{phase}: two PostgreSQL listeners retained scoped registrations and refused crossed routes"

def main : List String → IO Unit
  | ["postgres-owners", phase, tool, executable, directory] =>
    postgresOwners phase ⟨tool⟩ ⟨executable⟩ ⟨directory⟩
  | ["cut", backend, executable, locator, marker, port] => do
    let some parsed := port.toNat? | throw (IO.userError "expected numeric fixture port")
    serveCut backend ⟨executable⟩ ⟨locator⟩ ⟨marker⟩ parsed.toUInt16
  | ["exercise", backend, tool, locator, executable, interpreter, fixture, directory] =>
    exercise backend ⟨tool⟩ ⟨locator⟩ ⟨executable⟩ ⟨interpreter⟩ ⟨fixture⟩ ⟨directory⟩
  | [mode, port] => do
    let some parsed := port.toNat? | throw (IO.userError "expected numeric fixture port")
    if mode == "serve-volume" || mode == "serve-multiframe" then
      serveVolume parsed.toUInt16 (multiframe := mode == "serve-multiframe")
    else throw (IO.userError "expected a volume fixture server mode")
  | ["volume", interpreter, fixture] => volumeProbe ⟨interpreter⟩ ⟨fixture⟩
  | ["attachment", sqlite, directory] => attachmentProbe ⟨sqlite⟩ ⟨directory⟩
  | _ => throw (IO.userError "expected cut or exercise with private registry fixture paths")
