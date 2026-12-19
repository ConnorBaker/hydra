import HydraCompletionApi.ResourceReservation.Json
import HydraTransport.Grpc.Gzip
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.NamedAuthority.Managed.Codec
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraWorkerRpcLaws.NamedAuthority.Managed.Codec
import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import HydraTransportLaws.Grpc.Gzip

/-! Start the packaged worker with an empty PATH and let a clean manager
invoke the executor it selected. A real loopback peer uses pinned gzip for
its authority replies, including a dynamic-Huffman managed read. -/

open Lean (Json toJson)
open Std.Net Std.Async
open Hydra Hydra.Agent Hydra.Agent.NamedAuthority
open Hydra.Agent.Control (DispatchHandle)

private def require (test : Bool) (message : String) : IO Unit := do
  unless test do throw (IO.userError message)

private def route : Route := ⟨String.ofList (List.replicate 64 'a'),
  String.ofList (List.replicate 64 'b'), 4⟩

private def workerPort : IO UInt16 := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    let .v4 address ← socket.getSockName | throw (IO.userError "expected a loopback socket")
    return address.port
  finally
    socket.close

private def serve (callback : H2.StreamHandler) (run : UInt16 → IO Unit) : IO Unit := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    socket.listen 8
    let .v4 address ← socket.getSockName | throw (IO.userError "expected a loopback socket")
    let first ← socket.accept.asTask
    let task ← IO.asTask (prio := .dedicated) (do
      let mut pending := first
      repeat
        let connection ← Async.ofAsyncTask pending
        pending ← socket.accept.asTask
        background (prio := .dedicated) do
          try
            H2.serveTransportAsync (H2.tcpTransportAsync connection) callback
          finally
            connection.close : Async Unit).block
    try run address.port finally IO.cancel task
  finally
    socket.close

private def server (grant : DispatchHandle) (managedReads : IO.Ref Nat) : _root_.Grpc.Server := Id.run do
  let base := Agent.Grpc.RouteCheck.register _root_.Grpc.Server.empty (some route.history)
    ⟨pure (route.history, some route.scope), route.claimant⟩
  let common := NamedAuthority.Grpc.register base fun submitted command => do
    require (submitted == route) "wrong authority route"
    match command with
    | .verify => return .verified
    | .permission h =>
      require (h == grant) "wrong permission"
      return .permission .unrecorded
    | .current h => return .current (h == grant)
    | _ => throw (IO.userError "unexpected ordinary command")
  return Hydra.Transport.Grpc.registerUnary common "hydra.authority.v1.ManagedAuthority" "Invoke" fun bytes => do
    let command ← IO.ofExcept (Managed.decodeRequest route bytes)
    let answer ← match command with
      | .scan .. => pure (Managed.Result.scan #[])
      | .claim h _ _ => do
        require (h.request == grant.key.request && h.descriptor == grant.dispatch.descriptor) "wrong claim"
        pure .acquired
      | .read h => do
        require (h.request == grant.key.request && h.descriptor == grant.dispatch.descriptor) "wrong readback"
        managedReads.modify (· + 1)
        let evidence := String.join (List.replicate 120 "checked retained execution result ")
        pure (.read (some ("different-boundary", "1-1-0", some evidence)))
      | _ => throw (IO.userError "unexpected managed command")
    return (Managed.encodeReply bytes answer, .ok)

private def compressed (gzip : System.FilePath) (server : _root_.Grpc.Server)
    (dynamicReplies : IO.Ref Nat) : H2.StreamHandler := fun stream headers bytes closed sent => do
  let acceptEncoding := _root_.Grpc.Metadata.ascii "grpc-accept-encoding"
  let response ← (server.handlerFor : H2.StreamHandler) stream (headers.filter (·.name != acceptEncoding)) bytes closed sent
  if response.body.isEmpty then return response
  require (response.body[0]? == some 0) "fixture expected uncompressed input"
  let payload := response.body.extract 5 response.body.size
  let result ← IO.Process.binOutput { cmd := gzip.toString, args := #["-c", "-n"] } (some payload)
  require (result.exitCode == 0 && result.stdout.size > 10) "pinned peer gzip failed"
  if payload.size > 1024 then
    require (result.stdout[10]! &&& 6 == 4) "managed read must exercise dynamic-Huffman decoding"
    dynamicReplies.modify (· + 1)
  return Hydra.Transport.Grpc.Gzip.response result.stdout

private def runCheck (worker routeFile : System.FilePath) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := worker.toString
    args := #["--check-route", routeFile.toString]
    env := #[("PATH", some ""), ("LEAN_GRPC_ZLIB_HELPER", none)]
  }

private def awaitStarted (port : UInt16) : IO Unit := do
  for _ in [:120] do
    let ok ← Agent.Grpc.RouteCheck.client ⟨"127.0.0.1", port, 1000⟩ route
    if ok then return
    IO.sleep 25
  throw (IO.userError "worker did not start")

private def awaitLog (file : System.FilePath) : IO String := do
  for _ in [:120] do
    if ← file.pathExists then return ← IO.FS.readFile file
    IO.sleep 25
  throw (IO.userError "worker did not launch the detached executor")

private def exercise (worker raw gzip manager root : System.FilePath) : IO Unit := do
  IO.FS.createDirAll root
  let path := "/nix/store/selected.drv"
  let output := "/nix/store/expected"
  let selected ← IO.ofExcept (LaunchDescriptor.encode ⟨"fixture", path, "out", some output,
    some "/nix/store", some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode
    ⟨selected, #[⟨"cpu", 1⟩]⟩)
  let grant : DispatchHandle := ⟨⟨1, 1⟩, ⟨4, route.claimant, 0, descriptor⟩⟩
  let reads ← IO.mkRef 0
  let dynamic ← IO.mkRef 0
  serve (compressed gzip (server grant reads) dynamic) fun peer => do
    let routeFields := Json.mkObj [("history", toJson route.history), ("scope", toJson route.scope),
      ("host", toJson "127.0.0.1"), ("port", toJson peer.toNat), ("timeoutMs", toJson (2000 : Nat))]
    let routeFile := root / "route.json"
    IO.FS.writeFile routeFile (routeFields.setObjVal! "claimant" (toJson (toString route.claimant))).compress
    let denied ← runCheck raw routeFile
    require (denied.exitCode == 1 && denied.stdout.contains "\"responded\":false")
      "raw worker found an unpinned decoder on an empty PATH"
    let foreground ← runCheck worker routeFile
    require (foreground.exitCode == 0 && foreground.stdout.contains "\"responded\":true")
      s!"packaged worker could not read the peer's compressed reply: {foreground.stderr}"
    let boundary := root / "executor"
    let init ← IO.Process.output {
      cmd := worker.toString
      args := #["--init-managed-nix", boundary.toString]
      env := #[("PATH", some ""), ("LEAN_GRPC_ZLIB_HELPER", none)]
    }
    require (init.exitCode == 0) s!"failed to initialize execution boundary: {init.stderr}"
    let config := root / "worker.json"
    let profiles := #[Json.mkObj [("key", toJson "fixture"), ("originStore", toJson "local"),
      ("targetStore", toJson "local"), ("derivationPath", toJson path), ("outputName", toJson "out"),
      ("outputPath", toJson output)]]
    IO.FS.writeFile config (Json.mkObj [
      ("namedAuthority", routeFields.setObjVal! "claimant" (toJson route.claimant)),
      ("managedNix", Json.mkObj [("directory", toJson boundary), ("systemdRun", toJson manager),
        ("retentionDirectory", toJson (root / "retention"))]),
      ("profiles", toJson profiles), ("enableRouteCheck", toJson true)]).compress
    let port ← workerPort
    let transcript := root / "detached.log"
    let child ← IO.Process.spawn {
      cmd := worker.toString
      args := #[config.toString, s!"127.0.0.1:{port}"]
      env := #[("PATH", some ""), ("LEAN_GRPC_ZLIB_HELPER", none),
        ("HYDRA_TEST_EXECUTOR", some worker.toString), ("HYDRA_TEST_LOG", some transcript.toString)]
    }
    try
      awaitStarted port
      let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", port, 2000⟩
      let client := Hydra.Controller.WorkerDispatch.Client.viaGrpc
        (Hydra.Controller.WorkerDispatch.ScopedTransport.endpointCall endpoint) route.scope
      let .ok (.binding .bound) ← client.send grant .bind
        | throw (IO.userError "managed worker could not bind through compressed authority")
      let .ok (.start .started) ← client.send grant .start
        | throw (IO.userError "managed worker did not start its detached executor")
      let report ← awaitLog transcript
      require (report.contains "managed Nix launch permission belongs to another execution boundary" &&
        (← reads.get) > 0 && (← dynamic.get) > 0)
        s!"clean detached executor did not decode and validate the dynamic gzip reply: {report}"
    finally
      child.kill
      discard child.wait

def main : List String → IO Unit
  | [worker, raw, gzip, manager, root] => do
    exercise worker raw gzip manager root
    IO.println "The packaged worker and its detached executor used the pinned gzip decoder with an empty PATH"
  | _ => throw (IO.userError "expected packaged worker, raw worker, gzip, manager, and a fresh directory")
