import HydraEvaluationRpc.Grpc.Client
import HydraEvaluationRpc.Grpc.Start

open Hydra.Evaluator Std.Async Std.Net
open hydra_evaluator_v1 (StartRequest StartReply)

private def withListener (action : TCP.Socket.Server → UInt16 → IO Unit) : IO Unit := do
  let server ← TCP.Socket.Server.mk
  try
    server.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    server.listen 8
    let .v4 address ← server.getSockName | throw (IO.userError "expected an IPv4 fixture socket")
    action server address.port
  finally
    server.close

private def checkSilentHandshake : IO Unit := withListener fun server port => do
  let peer ← IO.asTask (prio := .dedicated) do
    let socket ← server.accept.block
    try
      let (preface, _) ← H2.recvExact (H2.tcpTransport socket) H2.clientPreface.size
      unless preface == H2.clientPreface do throw (IO.userError "client did not send the HTTP/2 preface")
      -- Keep the socket open and send no SETTINGS. The client's deadline must close it.
      while (← (socket.recv? 4096).block).isSome do pure ()
    finally
      socket.close
  let endpoint : Grpc.Endpoint := { host := "127.0.0.1", port, timeoutMs := 500 }
  let .error (.timeExpired ..) ← ((Grpc.reader endpoint).readPage ⟨1, 1⟩ 0 1).toBaseIO
    | throw (IO.userError "a silent HTTP/2 handshake did not cut the report read at its deadline")
  IO.ofExcept (← IO.wait peer)

private def request : Profiles.Request := ⟨⟨41, 7⟩, "deadline-fixture"⟩
private def binding : ByteArray := "retained profile binding".toUTF8
private def operation : ByteArray := ⟨Array.replicate 32 7⟩

private def serve (listener : TCP.Socket.Server) (server : _root_.Grpc.Server) : IO Unit := do
  let socket ← listener.accept.block
  try
    (H2.serveTransportAsync (H2.tcpTransportAsync socket) (Grpc.Start.handlerFor server)).block
  finally
    socket.close

private def checkLateStart : IO Unit := withListener fun listener port => do
  let calls ← IO.mkRef (0 : Nat)
  let release ← IO.Promise.new (α := Unit)
  let server := _root_.Grpc.Server.empty.register "hydra.evaluator.v1.JobsetEvaluation" "Start" fun payload => do
    let incoming ← IO.ofExcept (StartRequest.decode payload)
    unless incoming.invocation == toString request.attempt.invocation &&
        incoming.attempt == toString request.attempt.number && incoming.profile == request.profile &&
        incoming.expected_binding == binding && incoming.operation == operation do
      throw (IO.userError "start retry changed its retained request")
    let first ← calls.modifyGet fun count => (count == 0, count + 1)
    -- Account for the first request before the caller can observe its result.
    if first then IO.wait release.result!
    let reply : StartReply := ⟨incoming.invocation, incoming.attempt, incoming.profile,
      if first then 1 else 2, incoming.operation⟩
    return (reply.encode, .ok)
  let peer ← IO.asTask (prio := .dedicated) do
    try serve listener server catch _ => pure ()
    serve listener server
  let endpoint : Grpc.Endpoint := { host := "127.0.0.1", port, timeoutMs := 1500 }
  let first ← Grpc.Start.startAttributedOn endpoint request binding operation
  release.resolve ()
  let .error (.transport (.timeExpired ..)) := first
    | throw (IO.userError "a committed Start with an unobserved reply did not produce a deadline cut")
  unless (← calls.get) == 1 do throw (IO.userError "the first request was not recorded before the cut")
  let .ok .existing ← Grpc.Start.startAttributedOn { endpoint with timeoutMs := 5000 } request binding operation
    | throw (IO.userError "the exact retry did not get its own observation after the late reply")
  unless (← calls.get) == 2 do throw (IO.userError "the exact retry did not reach the authority separately")
  IO.ofExcept (← IO.wait peer)

-- Send identical qualified requests. The first two refusals precede the
-- managed callback. The third trusts an injected conflict without storage.
private def checkStartRefusals (listener : TCP.Socket.Server) (endpoint : Grpc.Endpoint)
    (journal : Journal.Store ByteArray ByteArray ByteArray) (profile : Profiles.Profile) : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let openWorker := fun configured => Profiles.openService journal "/bin/iets" #[configured]
    (managedIets := some fun _ _ _ _ => do
      calls.modify (· + 1)
      return .conflict)
  let worker ← openWorker profile
  let changed ← openWorker { profile with source := "/other.nix" }
  let id ← JournalAuthority.fresh
  let other ← JournalAuthority.fresh
  for (authority, service, count) in [(other, worker, 0), (id, changed, 0), (id, worker, 1)] do
    let server := Grpc.Start.register _root_.Grpc.Server.empty service
      (some (authority, fun _ _ _ => throw (IO.userError "unexpected prelaunch")))
    let peer ← IO.asTask (prio := .dedicated) (serve listener server)
    let .error (.status status) ← Grpc.Start.startAtAuthorityOn endpoint id request
        (profile.binding "/bin/iets") operation
      | throw (IO.userError "expected a qualified Start refusal")
    IO.ofExcept (← IO.wait peer)
    unless status.code == .failedPrecondition && (← calls.get) == count do
      throw (IO.userError "qualified Start misclassified a refusal or invoked the wrong callback")

-- Exercise both endpoints with two individually valid but incompatible messages.
private def checkStartHandlers : IO Unit := withListener fun listener port => do
  let service := "hydra.evaluator.v1.JobsetEvaluation"
  let endpoint : Grpc.Endpoint := { host := "127.0.0.1", port }
  let profile : Profiles.Profile := ⟨request.profile, "/fixture.nix", #[], some ManagedIets.profileDescriptor⟩
  let expected := profile.binding "/bin/iets"
  let calls ← IO.mkRef (0 : Nat)
  let unexpected := IO.userError "unexpected journal operation"
  let journal : Journal.Store ByteArray ByteArray ByteArray :=
    ⟨fun _ _ => throw unexpected, fun _ _ _ => throw unexpected, fun _ _ => throw unexpected,
      ⟨fun _ _ _ => throw unexpected⟩⟩
  checkStartRefusals listener endpoint journal profile
  let worker ← Profiles.openService journal "/bin/iets" #[profile] (managedIets := some fun _ _ _ _ => do
    calls.modify (· + 1)
    return .created)
  let peer ← IO.asTask (prio := .dedicated) (serve listener (Grpc.Start.register _root_.Grpc.Server.empty worker))
  let headers := #[_root_.Grpc.Metadata.methodPost, _root_.Grpc.Metadata.schemeHttp,
    ⟨":authority".toUTF8, "localhost".toUTF8⟩, _root_.Grpc.Metadata.path service "Start",
    _root_.Grpc.Metadata.contentTypeGrpc, _root_.Grpc.Metadata.teTrailers]
  let encode := fun attempt => StartRequest.encode
    ⟨"41", attempt, request.profile, expected, operation⟩
  let two := (← _root_.Grpc.Message.encodeIO (encode "7")) ++ (← _root_.Grpc.Message.encodeIO (encode "8"))
  Hydra.Transport.Grpc.withConnectionBefore ⟨IPv4Addr.ofParts 127 0 0 1, port⟩
      (← endpoint.deadline) fun connection => do
    let response ← H2.Client.unaryAsync connection headers two
    let status := _root_.Grpc.Client.statusFromHeaders response.headers response.trailers
    unless status.code == .invalidArgument && (← calls.get) == 0 do
      throw (IO.userError "a two-message Start must fail before any begin")
    let control ← _root_.Grpc.Client.unaryCallAsync connection service "Start" "localhost" (encode "7")
    unless control.status.code == .ok && (← calls.get) == 1 do
      throw (IO.userError "a single Start did not reach the managed callback")
  IO.ofExcept (← IO.wait peer)

  let reply := fun code => StartReply.encode ⟨"41", "7", request.profile, code, operation⟩
  let server := _root_.Grpc.Server.empty.registerServerStream service "Start" fun _ =>
    pure (#[reply 1, reply 2], .ok)
  let peer ← IO.asTask (prio := .dedicated) (serve listener server)
  let .error (.invalidReply _) ← Grpc.Start.startAttributedOn endpoint request expected operation
    | throw (IO.userError "a two-message reply confirmed a Start")
  IO.ofExcept (← IO.wait peer)

-- Each DATA fragment is followed by a PING. Waiting for its ACK before
-- sending the next fragment prevents TCP coalescing from hiding the number
-- of reads. The whole response fits below the first flow-control update.
private def serveFragments (listener : TCP.Socket.Server) (server : _root_.Grpc.Server)
    (width : Nat := 48) : IO Unit := do
  let socket ← listener.accept.block
  try
    let wire := H2.tcpTransportAsync socket
    let fragmented := { wire with send := fun bytes => do
      let (frame, _) ← IO.ofExcept (H2.Frame.decode (Bytes.Slice.ofByteArray bytes))
      if frame.type != .data then return ← wire.send bytes
      let parts := H2.Frame.dataFragmented frame.streamId frame.payload
        (frame.flags.has .endStream) width
      unless parts.size > 200 do throw (IO.userError "reply did not cross the 200-read limit")
      for part in parts do
        let token := "fragment".toUTF8
        wire.send (part.encode ++ (H2.Frame.ping token).encode)
        let expected := (H2.Frame.ping token true).encode
        let (ack, extra) ← H2.recvExactAsync wire expected.size
        unless ack == expected && extra.isEmpty do
          throw (IO.userError "expected a PING acknowledgment after each fragment") }
    let identityOnly : H2.StreamHandler := fun stream fields =>
      server.handlerFor none false stream (fields.filter (·.name != "grpc-accept-encoding".toUTF8))
    (H2.serveTransportAsync fragmented identityOnly).block
  finally
    socket.close

private def checkFragmentedMutations : IO Unit := withListener fun listener port => do
  let authority ← JournalAuthority.fresh
  let profile : Profiles.Profile := ⟨request.profile, "/fixture.nix",
    #[String.ofList (List.replicate 10240 'x')], none⟩
  let large := profile.binding "/bin/iets"
  let server := hydra_evaluator_v1.registerJobsetEvaluationStartAtAuthority _root_.Grpc.Server.empty
    fun r => pure (⟨r.invocation, r.attempt, r.profile, r.expected_binding, r.operation, r.authority, 2⟩, .ok)
  let server := hydra_evaluator_v1.registerJobsetEvaluationPrelaunch server
    fun r => pure (⟨r.invocation, r.attempt, r.profile, r.expected_binding, r.operation, 3, r.authority⟩, .ok)
  let endpoint : Grpc.Endpoint := { host := "127.0.0.1", port }
  -- The extra reads must still respect both caller limits. The server
  -- waiting for its next PING acknowledgment can see the connection close.
  let payload := hydra_evaluator_v1.StartAtAuthorityRequest.encode
    ⟨toString request.attempt.invocation, toString request.attempt.number,
      request.profile, large, operation, authority.val⟩
  let limited := fun deadline => endpoint.responseBefore deadline
    "hydra.evaluator.v1.JobsetEvaluation" "StartAtAuthority" payload 1024
  let .error (.timeExpired ..) ← (limited 0).toBaseIO
    | throw (IO.userError "authority response ignored an expired deadline")
  let cutPeer ← IO.asTask (prio := .dedicated) (serveFragments listener server)
  let .error cause ← (limited (← endpoint.deadline)).toBaseIO
    | throw (IO.userError "authority response exceeded its HTTP/2 budget")
  unless cause.toString.contains "HTTP/2 receive budget exceeded" do throw cause
  discard <| IO.wait cutPeer

  let startPeer ← IO.asTask (prio := .dedicated) (serveFragments listener server)
  match ← Grpc.Start.startAtAuthorityOn endpoint authority request large operation with
  | .error (.transport cause) => throw cause
  | .ok reply =>
    let .existing := reply.value | throw (IO.userError "unexpected admission")
  | _ => throw (IO.userError "fragmented StartAtAuthority reply was rejected")
  IO.ofExcept (← IO.wait startPeer)
  let prelaunchPeer ← IO.asTask (prio := .dedicated) (serveFragments listener server)
  let control : Prelaunch.Request := ⟨request.attempt, request.profile, large, operation⟩
  match ← Grpc.Start.prelaunchOn endpoint authority control with
  | .error (.transport cause) => throw cause
  | .ok reply =>
    let .occupied := reply.value | throw (IO.userError "unexpected prelaunch disposition")
  | _ => throw (IO.userError "fragmented Prelaunch reply was rejected")
  IO.ofExcept (← IO.wait prelaunchPeer)

  let wide := { request with profile := String.ofList (List.replicate 225 'q') }
  let legacy := _root_.Grpc.Server.empty.register "hydra.evaluator.v1.JobsetEvaluation" "Start" fun _ =>
    pure (StartReply.encode ⟨"41", "7", wide.profile, 2, operation⟩, .ok)
  let legacyPeer ← IO.asTask (prio := .dedicated) (serveFragments listener legacy 1)
  let .ok .existing ← Grpc.Start.startAttributedOn endpoint wide binding operation
    | throw (IO.userError "fragmented Start reply was rejected")
  IO.ofExcept (← IO.wait legacyPeer)

def main : IO Unit := do
  checkSilentHandshake
  checkLateStart
  checkStartHandlers
  checkFragmentedMutations
  IO.println "evaluator gRPC deadlines passed"
