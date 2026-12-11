import Hydra.Agent.RecoveryPostgres
import Hydra.Controller.JobsetRunRegistry.Grpc
import Hydra.Controller.PostgresJobsetRunRegistry
import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Transport.Grpc
import Lean.Data.Json

open Hydra.Controller Lean Std.Async Std.Net
open Hydra.Controller.JobsetRunRegistry (Registration Run)

private abbrev RPC := JobsetRunRegistry.Grpc.ByteRegistry
private abbrev Endpoint := JobsetRunRegistry.Grpc.Endpoint

private def scope := ByteArray.mk #[255, 0, 4]
private def otherScope := "other scope".toUTF8
private def authority := "joint-trigger-history"
private def trigger := ByteArray.mk #[200, 10, 0, 255]
private def cutTrigger := ByteArray.mk #[0, 2]
private def submission := ByteArray.mk #[128, 0]
private def binding := ByteArray.mk #[0, 255, 38, 58]
private def candidate := "different source resolution".toUTF8
private def serviceName := "trigger-registry-test"

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def waitFor (description : String) (check : IO Bool) : IO Unit := do
  for _ in [:100] do
    if (← check.toBaseIO) matches .ok true then return ()
    IO.sleep 50
  throw (IO.userError ("timed out " ++ description))

private def registryFor (backend : String) (executable locator : System.FilePath) : IO RPC := do
  if backend == "sqlite" then
    SQLiteJobsetRunRegistry.openRegistry executable locator
  else
    let target : Hydra.Agent.RecoveryPostgres.Target := ⟨serviceName, locator⟩
    PostgresJobsetRunRegistry.openWith (target.connection executable).transaction

private def serveCut (backend : String) (executable locator marker : System.FilePath) (port : UInt16) : IO Unit := do
  let registry ← registryFor backend executable locator
  let cut := { registry with ensure := fun scope offered request candidate => do
    let outcome ← registry.ensure scope offered request candidate
    if offered == cutTrigger then
      if outcome matches .accepted _ then
        IO.FS.writeFile marker "committed before reply"
        IO.sleep 60000
    return outcome }
  let listener := JobsetRunRegistry.Grpc.register Grpc.Server.empty authority.toUTF8 cut
  JobsetRunRegistry.Grpc.serveH2c listener { host := "127.0.0.1", port }

private def freePort : IO UInt16 := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    let .v4 address ← socket.getSockName | throw (IO.userError "expected IPv4 fixture address")
    return address.port
  finally
    socket.close

private def openAt (port : UInt16) : RPC :=
  JobsetRunRegistry.Grpc.client authority.toUTF8 (pure ⟨"127.0.0.1", port, 5000⟩)

private def stop {stdio : IO.Process.StdioConfig} (child : IO.Process.Child stdio) : IO Unit := do
  if (← child.tryWait).isNone then child.kill
  discard child.wait

private def service := "hydra.registry.v1.JobsetRunRegistry"

private def envelope (scope : ByteArray) : ByteArray :=
  Proto.Wire.encodeBytes (Proto.Wire.encodeBytes ByteArray.empty 1 authority.toUTF8) 2 scope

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
  let backendFields := if backend == "sqlite" then [("database", toJson locator)]
    else [("postgres", Json.mkObj [("service", toJson serviceName), ("serviceFile", toJson locator)])]
  Json.mkObj ([("authority", toJson authority), ("backend", toJson backend),
    ("executable", toJson executable)] ++ backendFields)

private def race (first second : RPC) : IO Unit := do
  let left ← IO.asTask (prio := .dedicated) (first.ensure scope trigger submission binding)
  let right ← IO.asTask (prio := .dedicated) (second.ensure scope trigger submission binding)
  let a ← IO.ofExcept (← IO.wait left)
  let b ← IO.ofExcept (← IO.wait right)
  let (accepted, replayed) ← match a, b with
    | .accepted a, .replayed b | .replayed b, .accepted a => pure (a, b)
    | _, _ => throw (IO.userError "two physical replicas did not accept only one scoped trigger")
  require (accepted.attempt == replayed.attempt && replayed.binding == binding && replayed.request == submission)
    "cross-process exact replay changed the run"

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
      args := #[config.toString, s!"127.0.0.1:{secondPort}"] }
    try
      let first := openAt firstPort
      let second := openAt secondPort
      waitFor "opening the first listener" ((·.isNone) <$> first.lookup scope trigger)
      waitFor "opening the second listener" ((·.isNone) <$> second.lookup scope trigger)
      race first second
      let route ← IO.mkRef (⟨"127.0.0.1", firstPort, 5000⟩ : Endpoint)
      let client := JobsetRunRegistry.Grpc.client authority.toUTF8 route.get
      let unconfirmed ← IO.asTask (prio := .dedicated) (client.ensure scope cutTrigger submission binding)
      waitFor "waiting for the backend to commit before its reply" marker.pathExists
      let some durable ← second.lookup scope cutTrigger
        | throw (IO.userError "concurrent replica could not see the committed trigger")
      stop faulted
      require ((← IO.wait unconfirmed) matches .error _) "lost reply supplied a registration result"
      route.set ⟨"127.0.0.1", secondPort, 5000⟩
      let .replayed recovered ← client.ensure scope cutTrigger submission candidate
        | throw (IO.userError "retry through the surviving listener did not recover the original")
      require (recovered.attempt == durable.attempt && recovered.binding == binding)
        "retry changed the committed binding"
      let .conflict ← client.ensure scope cutTrigger candidate binding
        | throw (IO.userError "changed submission recovered the earlier receipt")
      let .accepted elsewhere ← client.ensure otherScope cutTrigger submission candidate
        | throw (IO.userError "an unrelated scope shared the trigger")
      require (elsewhere.attempt != recovered.attempt) "different scopes shared the durable invocation"
      let #[(firstTrigger, firstRun)] ← client.page scope 0 1
        | throw (IO.userError "expected one entry on the first page")
      require (firstTrigger == trigger) "first page lost exact trigger bytes"
      let #[(secondTrigger, secondRun)] ← client.page scope firstRun.attempt.invocation 900
        | throw (IO.userError "exclusive recovery page crossed the scope or skipped the committed receipt")
      require (secondTrigger == cutTrigger && secondRun.attempt == recovered.attempt)
        "recovery page did not retain the original invocation"
      require ((← client.page scope secondRun.attempt.invocation 1).isEmpty &&
        (← client.page scope 0 0).isEmpty && (← client.inventory scope).size == 2)
        "tail page, zero limit or inventory changed the observation"
      let some (last, latest) ← client.latest scope | throw (IO.userError "scope lost its latest run")
      require (last == cutTrigger && latest.attempt == recovered.attempt) "latest crossed the scope"
      let wrong := JobsetRunRegistry.Grpc.client "wrong authority".toUTF8 route.get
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

private def volumeRows (count : Nat) : Array (ByteArray × Run ByteArray ByteArray) :=
  let payload := ByteArray.mk (Array.replicate (60 * 1024) 171)
  (List.range count).toArray.map fun index =>
    ⟨(toString index).toUTF8, ⟨submission, payload, ⟨(index + 1).toUInt64, 0⟩⟩⟩

private def serveVolume (port : UInt16) (multiframe := false) : IO Unit := do
  let database : RPC := {
    ensure := fun _ _ _ _ => pure .conflict
    lookup := fun _ _ => pure none
    latest := fun _ => pure none
    inventory := fun scope => pure (volumeRows (if scope == otherScope then 300 else 80))
    page := fun scope after count => do
      let start := after.toNat
      return (volumeRows (if scope == otherScope then 300 else 80)).extract start
        (start + min count JobsetRunRegistry.maxPageSize) }
  let server := if multiframe then
      let payload := Proto.Wire.encodeUInt32 (envelope scope) 3 1
      Grpc.Server.empty.registerServerStream service "Latest" (fun _ => pure (#[payload, payload], .ok))
    else JobsetRunRegistry.Grpc.register Grpc.Server.empty authority.toUTF8 database
  JobsetRunRegistry.Grpc.serveH2c server { host := "127.0.0.1", port }

private def volumeProbe (interpreter fixture : System.FilePath) : IO Unit := do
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
    let page ← client.page scope 0 80
    require (page.size == 80 && page.foldl (fun n entry => n + entry.2.binding.size) 0 > 4 * 1024 * 1024)
      "a complete recovery page above the library's default unary limit was not readable"
    let inventory ← client.inventory scope
    require (inventory.size == 80 && inventory.back?.any (fun entry => entry.2.attempt.invocation == 80))
      "a complete snapshot above the default unary limit lost entries"
    let .error oversized ← (client.inventory otherScope).toBaseIO
      | throw (IO.userError "oversized inventory supplied an observation")
    require (oversized.toString.contains "reply exceeds its size limit")
      "oversized inventory was not distinguished from a complete observation"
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
  finally
    stop peer
  IO.println "Native registry reads complete replies above 4 MiB and rejects oversized or multiframe observations"

def main : List String → IO Unit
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
  | _ => throw (IO.userError "expected cut or exercise with private registry fixture paths")
