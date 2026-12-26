import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraAdmission.RemoteEvaluationWork.NamedCapacity
import HydraCompletionSQLite.ResourceReserved
import HydraEvaluationRpc.Grpc
import HydraEvaluationSQLite.Journal
import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationRpc.Grpc.Client
import HydraEvaluationRpc.Grpc.Start

open Hydra.Evaluator Std.Async Std.Net
open hydra_evaluator_v1 (StartRequest StartReply)

private def withListener {α : Type} (action : TCP.Socket.Server → UInt16 → IO α) : IO α := do
  let server ← TCP.Socket.Server.mk
  try
    server.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    server.listen 8
    let .v4 address ← server.getSockName | throw (IO.userError "expected an IPv4 fixture socket")
    action server address.port
  finally
    server.close

private def checkSilentHandshake : IO Unit := withListener fun server port => do
  let peer ← IO.asTask (prio := .dedicated) (do
    let socket ← server.accept
    try
      let (preface, _) ← H2.recvExactAsync (H2.tcpTransportAsync socket) H2.clientPreface.size
      unless preface == H2.clientPreface do throw (IO.userError "client did not send the HTTP/2 preface")
      -- Keep the socket open and send no SETTINGS. The client's deadline must close it.
      while (← socket.recv? 4096).isSome do pure ()
    finally
      socket.close : Async Unit).block
  let endpoint : Grpc.Endpoint := { host := "127.0.0.1", port, timeoutMs := 500 }
  let .error (.timeExpired ..) ← ((Grpc.reader endpoint).readPage ⟨1, 1⟩ 0 1).toBaseIO
    | throw (IO.userError "a silent HTTP/2 handshake did not cut the report read at its deadline")
  IO.ofExcept (← IO.wait peer)

private def request : Profiles.Request := ⟨⟨41, 7⟩, "deadline-fixture"⟩
private def binding : ByteArray := "retained profile binding".toUTF8
private def operation : ByteArray := ⟨Array.replicate 32 7⟩

private def serve (listener : TCP.Socket.Server) (server : _root_.Grpc.Server) : IO Unit :=
  (do
    let socket ← listener.accept
    try
      H2.serveTransportAsync (H2.tcpTransportAsync socket) (Grpc.Start.handlerFor server)
    finally
      socket.close : Async Unit).block

private def checkLateStart : IO Unit := withListener fun listener port => do
  let calls ← IO.mkRef (0 : Nat)
  let hidden ← IO.mkRef (none : Option ByteArray)
  let release ← IO.Promise.new (α := Unit)
  let server := _root_.Grpc.Server.empty.register "hydra.evaluator.v1.JobsetEvaluation" "Start" fun payload => do
    let incoming ← IO.ofExcept (StartRequest.decode payload)
    unless incoming.invocation == toString request.attempt.invocation &&
        incoming.attempt == toString request.attempt.number && incoming.profile == request.profile &&
        incoming.expected_binding == binding && incoming.operation == operation do
      throw (IO.userError "start retry changed its retained request")
    let first ← calls.modifyGet fun count => (count == 0, count + 1)
    -- Account for the first request before the caller can observe its result.
    let reply : StartReply := ⟨incoming.invocation, incoming.attempt, incoming.profile,
      if first then 1 else 2, incoming.operation⟩
    if first then
      hidden.set (some reply.encode)
      IO.wait release.result!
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

  -- The legacy response echoes the token but omits the binding.
  let some late ← hidden.get | throw (IO.userError "missing legacy admission")
  let stale := _root_.Grpc.Server.empty.register Grpc.Start.Wire.serviceName
    Grpc.Start.Wire.methodName (fun _ => pure (late, .ok))
  let replay := fun source token => do
    let peer ← IO.asTask (prio := .dedicated) (serve listener stale)
    let result ← Grpc.Start.startAttributedOn endpoint request source token
    IO.ofExcept (← IO.wait peer)
    return result
  let .ok .admitted ← replay binding operation | throw (IO.userError "lost stale admission control")
  let .ok .admitted ← replay "different".toUTF8 operation
    | throw (IO.userError "expected legacy echo to omit binding")
  let .error (.invalidReply _) ← replay binding (operation.set! 31 255)
    | throw (IO.userError "changed token accepted the old admission")

private def checkMutationStatuses : IO Unit := withListener fun listener port => do
  let id ← JournalAuthority.fresh
  let endpoint : Grpc.Endpoint := ⟨"127.0.0.1", port, 5000⟩
  let profile : Profiles.Profile := ⟨request.profile, "/fixture.nix", #[], some ManagedIets.profileDescriptor⟩
  let expected := profile.binding "/bin/iets"
  let q : Prelaunch.Request := ⟨request.attempt, request.profile, expected, operation⟩
  let calls := [do return (← Grpc.Start.startAttributedOn endpoint request expected operation).map (fun _ => ()),
    do return (← Grpc.Start.startAtAuthorityOn endpoint id request expected operation).map (fun _ => ()),
    do return (← Grpc.Start.prelaunchOn endpoint id q).map (fun _ => ())]
  for call in calls do
    for withData in [false, true] do
      let peer ← IO.asTask (prio := .dedicated) (do
        let socket ← listener.accept
        try
          let handler : H2.StreamHandler := fun _ _ _ ended _ => do
            unless ended do return { finished := false }
            let status : _root_.Grpc.Status := { code := .failedPrecondition, message := "conflict" }
            let body := if withData then _root_.Grpc.Message.encodeId ByteArray.empty else ByteArray.empty
            return {
              headers := _root_.Grpc.Metadata.http200
              body
              trailers := _root_.Grpc.Metadata.statusHeaders status }
          H2.serveTransportAsync (H2.tcpTransportAsync socket) handler
        finally socket.close : Async Unit).block
      let result ← call
      IO.ofExcept (← IO.wait peer)
      match result, withData with
      | .error (.status status), false =>
        unless status.code == .failedPrecondition do throw (IO.userError "wrong refusal")
      | .error (.invalidReply _), true => pure ()
      | _, _ => throw (IO.userError "mutation did not distinguish absent data from an empty message")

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

-- Change only the physical address. A protected listener with a different
-- journal must refuse the request even when another address would accept it.
private def checkReplacement : IO Unit := withListener fun first port => do
  let host := "hydra-evaluator.hydra.svc.cluster.local"
  let endpoint : Grpc.Endpoint := ⟨host, port, 5000⟩
  for bad in ["", "bad..svc", "host:123", "127.0.0.1\x00other", "host\x00other"] do
    if Hydra.Transport.Grpc.validClientHost bad then throw (IO.userError "accepted malformed host")
  let second ← TCP.Socket.Server.mk
  let closed ← TCP.Socket.Server.mk
  try
    let address := fun last => SocketAddress.v4 ⟨IPv4Addr.ofParts 127 0 0 last, port⟩
    second.bind (address 2)
    second.listen 2
    closed.bind (address 3)
    let id ← JournalAuthority.fresh
    let other ← JournalAuthority.fresh
    let profile : Profiles.Profile := ⟨request.profile, "/fixture.nix", #[], some ManagedIets.profileDescriptor⟩
    let q : Prelaunch.Request := ⟨request.attempt, request.profile, profile.binding "/bin/iets", operation⟩
    let packet := Grpc.Start.Authority.encode id q
    let calls ← IO.mkRef (#[] : Array UInt8)
    let unexpected := IO.userError "unexpected journal operation"
    let journal : Journal.Store ByteArray ByteArray ByteArray := {
      begin := fun _ _ => throw unexpected
      append := fun _ _ _ => throw unexpected
      «seal» := fun _ _ => throw unexpected
      reader := ⟨fun _ _ _ => throw unexpected⟩
    }
    let run := fun (listener : TCP.Socket.Server) (backend : UInt8) (authority : JournalAuthority.Id) => do
      let worker ← Profiles.openService journal "/bin/iets" #[profile] (managedIets := some fun _ _ _ _ => do
        calls.modify (·.push backend)
        return .created)
      let server := Grpc.Start.register _root_.Grpc.Server.empty worker
        (some (authority, fun _ _ _ => throw unexpected))
      (do
        let socket ← listener.accept
        try
          let handle : H2.StreamHandler := fun stream headers data ended sent => do
            unless headers.isEmpty do
              let names := headers.filterMap fun h =>
                if h.name == ":authority".toUTF8 then some h.value else none
              unless names == #[host.toUTF8] do throw (IO.userError "resolved address changed HTTP authority")
            Grpc.Start.handlerFor server stream headers data ended sent
          H2.serveTransportAsync (H2.tcpTransportAsync socket) handle
        finally socket.close : Async Unit).block
    let a ← IO.asTask (prio := .dedicated) do
      run first 1 id
      run first 1 id
    let b ← IO.asTask (prio := .dedicated) do
      run second 2 other
      run second 2 id
    let answers := #[#[address 1], #[], #[address 2, address 1], #[address 3, address 2], #[address 1]]
    let next ← IO.mkRef 0
    let resolve : Hydra.Transport.Grpc.AddressResolver := fun name number => do
      unless (name, number) == (host, port) do throw (IO.userError "changed evaluator route")
      let i ← next.modifyGet fun n => (n, n + 1)
      let some choices := answers[i]? | throw (IO.userError "extra lookup")
      return choices
    let send := fun (resolver : Hydra.Transport.Grpc.AddressResolver) (deadline : Nat) =>
      endpoint.withResponseBefore deadline Grpc.Start.Wire.serviceName Grpc.Start.Wire.authorityMethod
        packet 32768 (resolve := resolver) fun response => do
          Hydra.Transport.Grpc.unaryResult 4096 response
    let submit := do send resolve (← endpoint.deadline)
    let accepted := do
      let reply ← submit
      unless reply.status.code == .ok do throw (IO.userError "missing evaluator acceptance")
      discard <| IO.ofExcept (Grpc.Start.Authority.decodeReply id q reply.message)
    accepted
    let .error cause ← submit.toBaseIO | throw (IO.userError "empty resolution reached evaluator")
    unless cause.toString.contains "no addresses" do throw cause
    unless (← submit).status.code == .failedPrecondition && (← calls.get) == #[1] do
      throw (IO.userError "a crossed journal was accepted or retried")
    accepted
    accepted
    IO.ofExcept (← IO.wait a)
    IO.ofExcept (← IO.wait b)
    unless (← next.get) == answers.size && (← calls.get) == #[1, 2, 1] do
      throw (IO.userError "address change altered the evaluator call sequence")
    let began ← IO.mkRef false
    let finished ← IO.mkRef false
    let slow : Hydra.Transport.Grpc.AddressResolver := fun _ _ => do
      began.set true
      Std.Async.sleep (.ofNat 2000)
      finished.set true
      return #[address 1]
    let .error (.timeExpired ..) ← (send slow ((← IO.monoMsNow) + 200)).toBaseIO
      | throw (IO.userError "resolution outlived the original deadline")
    unless (← began.get) && !(← finished.get) do
      throw (IO.userError "the evaluator deadline did not interrupt lookup")
  finally
    second.close
    closed.close

-- Exercise both endpoints with two individually valid but incompatible messages.
private def checkStartHandlers : IO Unit := withListener fun listener port => do
  let service := "hydra.evaluator.v1.JobsetEvaluation"
  let endpoint : Grpc.Endpoint := { host := "127.0.0.1", port }
  let profile : Profiles.Profile := ⟨request.profile, "/fixture.nix", #[], some ManagedIets.profileDescriptor⟩
  let expected := profile.binding "/bin/iets"
  let calls ← IO.mkRef (0 : Nat)
  let unexpected := IO.userError "unexpected journal operation"
  let journal : Journal.Store ByteArray ByteArray ByteArray := {
    begin := fun _ _ => throw unexpected
    append := fun _ _ _ => throw unexpected
    «seal» := fun _ _ => throw unexpected
    reader := ⟨fun _ _ _ => throw unexpected⟩
  }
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
    (width : Nat := 48) : IO Unit :=
  (do
    let socket ← listener.accept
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
      H2.serveTransportAsync fragmented identityOnly
    finally
      socket.close : Async Unit).block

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

open Hydra.Completion Hydra.Controller Hydra.Controller.RemoteEvaluationWork

-- The leading whitespace and the job name differ between copies.
-- Switching after a full chunk leaves a third, still decodable line.
private def rangeLine (initial name : String) : String :=
  let pad := String.fromUTF8! (ByteArray.mk (Array.replicate Grpc.maxChunkBytes 120))
  initial ++ "{\"padding\":\"" ++ pad ++ "\",\"attrPath\":[\"" ++ name ++
    "\"],\"drvPath\":\"job.drv\",\"outputs\":{\"out\":null}}\n"

private def checkRange (id : JournalAuthority.Id) (journal rival : SQLiteJournal.Protected id)
    (worker : Profiles.Service) (ledger : ResourceReservation.Store) (call : GrantCall)
    (work : Descriptor) (splice : Bool) : IO Unit := withListener fun listener port => do
  let limits ← IO.mkRef (#[] : Array Nat)
  let offsets ← IO.mkRef (#[] : Array Nat)
  -- Simulate a server whose page budget refuses this row. Both range
  -- callbacks below read the actual SQLite records.
  let pages := Grpc.registerBounded _root_.Grpc.Server.empty (fun _ a n limit => do
    unless a == work.attempt && n == 2 do throw (IO.userError "different page requested")
    limits.modify (·.push limit)
    return none) (some id)
  let server := Grpc.registerBlobChunks pages { report? := some fun a n off size metadata => do
    offsets.modify (·.push off)
    if (← offsets.get).size == 2 then throw (IO.userError "interrupt the first suffix")
    let provider := if splice && off > 0 then rival else journal
    let result ← provider.reportChunks a n off size metadata
    if off == 0 && !splice then
      for handle in [journal, rival] do
        let .sealed ← handle.store.seal a ⟨3, IetsJournal.encodeTerminal .completed⟩
          | throw (IO.userError "could not seal between reads")
    return result } (some id)
  let peer ← IO.asTask (prio := .dedicated) do
    serve listener (Grpc.Start.register server worker (some (id, journal.prelaunch)))
    for _ in [:6] do serve listener server
  let route := Protected.grpc id 23 ⟨"127.0.0.1", port, 20000⟩
  let .ok .existing ← NamedCapacity.begin ledger (.bound route) call
    | throw (IO.userError "missing replay before ranged continuation")
  let .ok page ← Remote.pollFresh (IetsJournal.reader route.reader.reader) work.attempt work.source 2 none 5
    | throw (IO.userError "ranged continuation not accepted")
  unless (← limits.get) == #[5, 2, 1] && (← offsets.get) == #[0, Grpc.maxChunkBytes, Grpc.maxChunkBytes] do
    throw (IO.userError "changed fallback request schedule")
  IO.ofExcept (← IO.wait peer)
  let #[⟨2, ⟨name, .ok _⟩, line⟩] := page.reports
    | throw (IO.userError "expected the complete report at ordinal two")
  let expected := if splice then "rival" else "third"
  let marker := if splice then some ⟨3, IetsJournal.TerminalOutcome.completed⟩ else none
  unless name == [expected] && line == rangeLine " " expected && page.terminal == marker do
    throw (IO.userError "changed retained line or byte-zero observation")
  if splice && (line == rangeLine " " "third" || line == rangeLine "\t" "rival") then
    throw (IO.userError "the hybrid should differ from both stored lines")

-- The same unavailable response can precede a begin or hide its commit.
-- Resolve by replay on a reopened journal, then vary only the operation.
private def checkManagedStatuses (sqlite : System.FilePath) : IO Unit := IO.FS.withTempDir fun dir => do
  let db := dir / "journal.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite db
  let profile : Profiles.Profile := ⟨request.profile, "/fixture.nix", #[], some ManagedIets.profileDescriptor⟩
  let expected := profile.binding "/bin/iets"
  let changed := operation.set! 31 255
  let bytes := Grpc.Start.Legacy.encode request (some expected) (some operation)
  let decoded := Grpc.Start.Legacy.decodeRequest bytes
  unless decide (decoded = .ok (request, some expected, some operation)) &&
      decide (decoded ≠ .ok (request, some expected, some changed)) &&
      decide (decoded ≠ .ok (request, some binding, some operation)) do
    throw (IO.userError "local Start decode ignored a changed field")
  for committed in [false, true] do
    let req := { request with attempt.number := if committed then 9 else 8 }
    let submit := fun (token : ByteArray) (cut : Bool) => withListener fun listener port => do
      let journal ← SQLiteJournal.openProtected sqlite db id
      let service ← Profiles.openService journal.store "/bin/iets" #[profile]
        (managedIets := some fun key p exe op => do
          if cut && !committed then throw (IO.userError "before begin")
          let result ← journal.store.begin key (Profiles.journalBinding (p.binding exe) (some op))
          if cut then throw (IO.userError "after begin")
          return result)
      let server := Grpc.Start.register _root_.Grpc.Server.empty service (some (id, journal.prelaunch))
      let peer ← IO.asTask (prio := .dedicated) (serve listener server)
      let answer ← Grpc.Start.startAtAuthorityOn ⟨"127.0.0.1", port, 5000⟩ id req expected token
      IO.ofExcept (← IO.wait peer)
      return answer
    let .error (.status unavailable) ← submit operation true
      | throw (IO.userError "managed IO error lost its status")
    unless unavailable.code == .unavailable do throw (IO.userError "expected unavailable")
    let .ok retry ← submit operation false | throw (IO.userError "retry failed")
    unless retry.value = (if committed then .existing else .admitted) do
      throw (IO.userError "retry did not reflect durable begin")
    let .error (.status conflict) ← submit changed false
      | throw (IO.userError "accepted a conflicting begin")
    unless conflict.code == .failedPrecondition do throw (IO.userError "expected a retained conflict")
    let .ok last ← submit operation false | throw (IO.userError "lost original binding")
    unless last.value = .existing do throw (IO.userError "conflict replaced the winner")

-- A replay response checks the command but carries no physical call
-- number. Compare a recorded response with a fresh handler on a copy
-- made before this attempt existed. Both journals have the same label.
private def checkExistingOrigin {id : JournalAuthority.Id} (original : Profiles.Service)
    (empty : SQLiteJournal.Protected id) (profile : Profiles.Profile) : IO Unit := do
  let expected := profile.binding "/bin/iets"
  let submit := fun (server : _root_.Grpc.Server) (req : Profiles.Request) =>
    withListener fun listener port => do
      let peer ← IO.asTask (prio := .dedicated) (serve listener server)
      let answer ← Grpc.Start.startAtAuthorityOn ⟨"127.0.0.1", port, 5000⟩ id req expected operation
      IO.ofExcept (← IO.wait peer)
      return answer
  let saved ← IO.mkRef (none : Option ByteArray)
  let retained := _root_.Grpc.Server.empty.registerClientStream Grpc.Start.Wire.serviceName
    Grpc.Start.Wire.authorityMethod fun frames => do
      let answer ← Grpc.Start.Authority.handle original id frames
      saved.set (some answer.1)
      return answer
  let .ok replay ← submit retained request | throw (IO.userError "missing managed replay")
  unless replay.value = .existing do throw (IO.userError "original binding was not retained")
  let some bytes ← saved.get | throw (IO.userError "no replay bytes")
  let .unknown ← empty.store.reader.readPage request.attempt 0 1
    | throw (IO.userError "replacement already contained this attempt")
  let stub := _root_.Grpc.Server.empty.register Grpc.Start.Wire.serviceName
    Grpc.Start.Wire.authorityMethod (fun _ => pure (bytes, .ok))
  let .error (.invalidReply _) ← submit stub { request with attempt.number := 8 }
    | throw (IO.userError "replay crossed attempts")
  let .ok unpaired ← submit stub request | throw (IO.userError "exact replay bytes failed validation")
  unless unpaired.value = .existing do throw (IO.userError "recorded replay changed decision")
  let .unknown ← empty.store.reader.readPage request.attempt 0 1
    | throw (IO.userError "recorded response installed a binding")
  let service ← Profiles.openService empty.store "/bin/iets" #[profile]
    (managedIets := some fun key p exe token =>
      empty.store.begin key (Profiles.journalBinding (p.binding exe) (some token)))
  let live := Grpc.Start.register _root_.Grpc.Server.empty service (some (id, empty.prelaunch))
  let .ok fresh ← submit live request | throw (IO.userError "replacement failed to admit")
  unless fresh.value = .admitted do throw (IO.userError "fresh journal reported an existing attempt")
  let .page page ← empty.store.reader.readPage request.attempt 0 1
    | throw (IO.userError "fresh admission lost its binding")
  unless page.attempt == request.attempt && page.source == Profiles.journalBinding expected (some operation) &&
      page.reports.isEmpty && page.terminal.isNone do throw (IO.userError "wrong fresh admission")

-- A managed callback here records three positives and leaves the journal open.
-- No operating system process or execution boundary is assumed.
private def checkManagedRetry (sqlite : System.FilePath) : IO Unit := IO.FS.withTempDir fun dir => do
  let db := dir / "journal.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite db
  discard <| IO.Process.run {
    cmd := sqlite.toString, cwd := some dir
    args := #["journal.sqlite", "VACUUM INTO 'copy.sqlite'; VACUUM INTO 'rival.sqlite';"] }
  let profile : Profiles.Profile := ⟨request.profile, "/fixture.nix", #[], some ManagedIets.profileDescriptor⟩
  let expected := profile.binding "/bin/iets"
  let work ← IO.ofExcept (Descriptor.create request.attempt id.val profile.key expected operation true)
  let charged ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work.encode, #[⟨"cpu", 1⟩]⟩)
  let store ← ResourceReservedSQLite.openStore sqlite (dir / "pool.sqlite") "managed" #[⟨"cpu", 1⟩]
  let call : GrantCall := ⟨⟨41, 0⟩, 17, ⟨23, none, charged⟩⟩
  store.authority.reserve call.key
  let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
    | throw (IO.userError "missing original evaluation grant")
  let route := fun port timeout => Endpoint.grpcProtected id 23 ⟨"127.0.0.1", port, timeout⟩
  let report := "{\"attrPath\":[\"job\"],\"drvPath\":\"job.drv\",\"outputs\":{\"out\":null}}"
  let second := report.replace "job" "second"
  let changed := report.replace "job" "different"
  let third := (rangeLine " " "third").toUTF8
  let firstWorker := fun (journal : SQLiteJournal.Protected id) =>
    Profiles.openService journal.store "/bin/iets" #[profile] (managedIets := some fun key p exe token => do
      let result ← journal.store.begin key (Profiles.journalBinding (p.binding exe) (some token))
      if result == .created then
        let .appended ← journal.store.append key 0 report.toUTF8
          | throw (IO.userError "could not append the first report")
        let .appended ← journal.store.append key 1 second.toUTF8
          | throw (IO.userError "could not append the second report")
        let .appended ← journal.store.append key 2 third
          | throw (IO.userError "could not append the ranged report")
      return result)
  let journal ← SQLiteJournal.openProtected sqlite db id
  -- A listening socket with no handler suffices to hide the entire request.
  withListener fun _ port => do
    let .error (.start (.transport (.timeExpired ..))) ← NamedCapacity.begin store (route port 500) call
      | throw (IO.userError "expected a cut before delivery")
    let .unknown ← journal.store.reader.readPage request.attempt 0 1
      | throw (IO.userError "the undelivered attempt acquired a journal entry")
  withListener fun listener port => do
    let service ← firstWorker journal
    let release ← IO.Promise.new (α := Unit)
    let hidden ← IO.mkRef (none : Option ByteArray)
    let server := _root_.Grpc.Server.empty.registerClientStream Grpc.Start.Wire.serviceName
      Grpc.Start.Wire.authorityMethod fun frames => do
        let answer ← Grpc.Start.Authority.handle service id frames
        if answer.2.code == .ok then hidden.set (some answer.1)
        IO.wait release.result!
        return answer
    let peer ← IO.asTask (prio := .dedicated) (serve listener server)
    let (result, response) ← try
      let result ← NamedCapacity.begin store (route port 2000) call
      pure (result, ← hidden.get)
    finally release.resolve ()
    let .error (.start (.transport (.timeExpired ..))) := result
      | throw (IO.userError "expected a lost managed Start reply")
    let some bytes := response | throw (IO.userError "no hidden successful response")
    let .ok receipt := Grpc.Start.Authority.decodeReply id ⟨request.attempt, profile.key, expected, operation⟩ bytes
      | throw (IO.userError "hidden response did not echo the exact request")
    let .admitted := receipt.value | throw (IO.userError "hidden Start was not fresh")
    -- The expired client may close before the server writes the reply.
    discard (IO.wait peer)
    -- Substitute the withheld response on a fresh connection. Exact
    -- identity checks alone cannot distinguish it from a new admission.
    let stale := _root_.Grpc.Server.empty.register Grpc.Start.Wire.serviceName
      Grpc.Start.Wire.authorityMethod (fun _ => pure (bytes, .ok))
    let peer ← IO.asTask (prio := .dedicated) (serve listener stale)
    let .ok .admitted ← NamedCapacity.begin store (route port 5000) call
      | throw (IO.userError "expected the unpaired managed admission to pass")
    IO.ofExcept (← IO.wait peer)
    let peer ← IO.asTask (prio := .dedicated) (serve listener stale)
    let other := { profile with source := "/other.nix" }
    let .error (.invalidReply _) ← Grpc.Start.startAtAuthorityOn
        ⟨"127.0.0.1", port, 5000⟩ id request (other.binding "/bin/iets") operation
      | throw (IO.userError "changed binding accepted the old managed admission")
    IO.ofExcept (← IO.wait peer)
  let copy ← SQLiteJournal.openProtected sqlite (dir / "copy.sqlite") id
  let .created ← copy.prelaunch request.attempt work.source Prelaunch.encodedOutcome
    | throw (IO.userError "copied history did not install a prelaunch fence")
  -- A split copy can preserve the label, source and first row while
  -- replacing the next report. The prelaunch copy has no rows at all.
  let rival := dir / "rival.sqlite"
  let other ← SQLiteJournal.openProtected sqlite rival id
  checkExistingOrigin (← firstWorker journal) other profile
  for (n, bytes) in [(0, report), (1, changed), (2, rangeLine "\t" "rival")] do
    let .appended ← other.store.append request.attempt n bytes.toUTF8
      | throw (IO.userError "missing rival report")
  let reopened ← ResourceReservedSQLite.openStore sqlite (dir / "pool.sqlite") "managed" #[⟨"cpu", 1⟩]
  -- The retry uses the deployed protected lookup. A known binding
  -- decides before any handoff, even with no launch service available.
  let retryWorker := fun (path : System.FilePath) (handle : SQLiteJournal.Protected id) => do
    let owner : ManagedIets.Detached.Authority :=
      ⟨⟨dir / "missing", dir / "no-manager", dir / "no-helper"⟩, sqlite, path⟩
    Profiles.openService handle.store "/bin/iets" #[profile]
      (managedIets := some (owner.start (journalAuthority := some id)))
  for (path, next) in [(db, some second), (dir / "copy.sqlite", none), (rival, some changed)] do
    let handle ← SQLiteJournal.openProtected sqlite path id
    let service ← retryWorker path handle
    let .error .bindingConflict ← service.start request (some expected) (some (operation.set! 31 255))
      | throw (IO.userError "detached retry ignored a changed token")
    withListener fun listener port => do
      let endpoint := route port 5000
      let pages := Grpc.registerBounded _root_.Grpc.Server.empty
        (SQLiteJournal.readBounded sqlite path (some id)) (some id)
      let server := Grpc.Start.register pages service (some (id, handle.prelaunch))
      let retry ← IO.asTask (prio := .dedicated) (serve listener server)
      let .ok .existing ← NamedCapacity.begin reopened endpoint call
        | throw (IO.userError "expected a replayed admission")
      IO.ofExcept (← IO.wait retry)
      let .ok (retained, 0) ← NamedCapacity.confirm reopened endpoint call
        | throw (IO.userError "replay lost the original assignment")
      unless retained == work do throw (IO.userError "the original descriptor changed")
      let read ← IO.asTask (prio := .dedicated) (serve listener server)
      let .ok page ← Remote.pollFresh (IetsJournal.reader endpoint.reader) retained.attempt retained.source 0 none 1
        | throw (IO.userError "no page for the exact operation")
      IO.ofExcept (← IO.wait read)
      if let some expected := next then
        let #[⟨0, ⟨["job"], .ok _⟩, line⟩] := page.reports
          | throw (IO.userError "the first positive was lost or duplicated")
        unless line == report && page.terminal.isNone do throw (IO.userError "changed open report")
        let read ← IO.asTask (prio := .dedicated) (serve listener server)
        let .page resumed ← endpoint.reader.readPage retained.attempt 1 1
          | throw (IO.userError "missing open continuation")
        IO.ofExcept (← IO.wait read)
        let #[⟨1, bytes⟩] := resumed.reports | throw (IO.userError "incorrect continuation ordinal")
        unless resumed.attempt == retained.attempt && resumed.source == retained.source &&
            resumed.start == 1 && resumed.terminal.isNone && bytes == expected.toUTF8 do
          throw (IO.userError "continuation did not match the selected history")
      else
        unless page.reports.isEmpty && page.terminal == some ⟨0, Prelaunch.outcome⟩ do
          throw (IO.userError "the copied history unexpectedly agreed with the original")

  let retained ← SQLiteJournal.openProtected sqlite db id
  checkRange id retained other (← retryWorker db retained) reopened call work false
  checkRange id retained other (← retryWorker db retained) reopened call work true

private def checkQualifiedPage : IO Unit := withListener fun listener port => do
  let id ← JournalAuthority.fresh
  let endpoint : Grpc.Endpoint := ⟨"127.0.0.1", port, 10000⟩
  let attempt : Journal.Attempt := ⟨41, 7⟩
  let first : Journal.ReportAt ByteArray := ⟨0, "job".toUTF8⟩
  let second : Journal.ReportAt ByteArray := ⟨1, ByteArray.mk (Array.replicate Grpc.maxPageBytes 42)⟩
  let page : Journal.Page ByteArray ByteArray ByteArray :=
    ⟨attempt, "retained".toUTF8, 0, #[first], some ⟨2, "sealed".toUTF8⟩⟩
  let limits ← IO.mkRef (#[] : Array Nat)
  let installed := Grpc.registerBounded _root_.Grpc.Server.empty (fun budget req start limit => do
    unless budget == Grpc.maxPageBytes && req == attempt && start == 0 do
      throw (IO.userError "qualified page read changed")
    limits.modify (·.push limit)
    -- The second row fits the row limit but cannot fit the unary byte budget.
    return some (.page (if limit == 2 then { page with reports := #[first, second] } else page))) (some id)
  let some ⟨service, method, .clientStream handle⟩ := installed.methods.back?
    | throw (IO.userError "expected a qualified page handler")
  let traffic ← IO.mkRef (#[] : Array (Array ByteArray × ByteArray))
  let server := _root_.Grpc.Server.empty.registerClientStream service method fun frames => do
    let response ← handle frames
    traffic.modify (·.push (frames, response.1))
    return response
  for limit in [1, 2] do
    let peer ← IO.asTask (prio := .dedicated) (serve listener server)
    let .ok result ← Grpc.readPageAtAuthority endpoint id attempt 0 limit
      | throw (IO.userError "qualified page failed")
    IO.ofExcept (← IO.wait peer)
    let .page p := result.value | throw (IO.userError "missing qualified page")
    let #[⟨0, bytes⟩] := p.reports | throw (IO.userError "expected only the first report")
    unless p.attempt == attempt && p.start == 0 && p.source == page.source &&
        p.terminal == page.terminal && bytes == "job".toUTF8 do
      throw (IO.userError "response fitting changed the prefix or metadata")
  let #[(one, short), (two, fitted)] ← traffic.get | throw (IO.userError "unexpected page retries")
  unless one != two && short == fitted && (← limits.get) == #[1, 2] do
    throw (IO.userError "expected distinct requests and identical page replies")
  let peer ← IO.asTask (prio := .dedicated) (serve listener server)
  let reader := (Grpc.readerAtAuthority endpoint id).reader
  let .error .wrongSource ← Remote.pollFresh reader attempt "expected".toUTF8 0 none 1
    | throw (IO.userError "qualified response bypassed the expected source check")
  IO.ofExcept (← IO.wait peer)
  -- Correct payload at a wrong ordinal must fail before response fitting.
  let wrong := { page with reports := #[{ first with ordinal := 1 }] }
  let invalid := Grpc.registerBounded _root_.Grpc.Server.empty
    (fun _ _ _ _ => pure (some (.page wrong))) (some id)
  let peer ← IO.asTask (prio := .dedicated) (serve listener invalid)
  let .error (.status status) ← Grpc.readPageAtAuthority endpoint id attempt 0 1
    | throw (IO.userError "wrong report ordinal accepted")
  IO.ofExcept (← IO.wait peer)
  unless status.code == .internal && status.message == "report ordinals are not contiguous" do
    throw (IO.userError "unexpected ordinal refusal")

def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected SQLITE")
  checkReplacement
  checkQualifiedPage
  checkManagedStatuses sqlite
  checkManagedRetry sqlite
  checkSilentHandshake
  checkLateStart
  checkMutationStatuses
  checkStartHandlers
  checkFragmentedMutations
  IO.println "evaluator gRPC deadlines passed"
