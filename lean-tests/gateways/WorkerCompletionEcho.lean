import HydraJobsetApi.Store.Realization.Activity
import HydraNixExecution.ActivityCache
import HydraNixExecution.ExecutionAuthority
import HydraWorkerRpc.Grpc.Activities
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraEvaluationRpc.Grpc.Endpoint
import HydraWorkerRpcLaws.WorkerDispatch.Grpc

/-! Replay a successful transport observation against other worker commands.
The scope and handle alone do not distinguish two proposed output records. -/

open Hydra.Agent.Control (DispatchHandle Evidence Reply)
open Hydra.Controller.WorkerDispatch (Client)
open hydra_worker_v1 (ControlRequest ControlReply)

private def handle : DispatchHandle := ⟨⟨3, 5⟩, ⟨7, 11, 13, "profile"⟩⟩
private def output : Evidence := ⟨"/store/demo.drv", "out", "/store/demo"⟩

private def client (scope : String) (reply : ByteArray → IO ByteArray) : Client :=
  Client.viaGrpc (fun _ _ request => do
    return ⟨.ok, ← reply request, #[], Grpc.Metadata.trailersOnly .ok⟩) scope

private def echo (bytes : ByteArray) (result : UInt32) : IO ControlReply := do
  let request ← IO.ofExcept (ControlRequest.decode bytes)
  return { dispatch := request.dispatch, operation := request.operation, result := result,
           evidence := request.evidence, reservation_scope := request.reservation_scope }

open Hydra.Agent.Grpc (decodeRequest)

-- A tenth byte of 2 adds 2^64 to the low bits. Zero padding remains valid.
private def padded (low last : UInt8) : ByteArray :=
  ByteArray.mk #[low + 128,128,128,128,128,128,128,128,128,last]

private def checkFields : IO Unit := do
  let held : hydra_worker_v1.HeldDispatch := ⟨"3", "5", "7", "11", "13", "profile"⟩
  let dispatch := Proto.Wire.encodeBytes .empty 1 held.encode
  let start := ByteArray.mk #[16, 2]
  let profile := Proto.Wire.encodeBytes { held with profile := "" }.encode 6 (ByteArray.mk #[255])
  -- Reorder fields, pad START and make the default string explicit.
  let valid := ByteArray.mk #[16] ++ padded 2 0 ++ dispatch ++ ByteArray.mk #[34, 0]
  let .ok (⟨observed, .start⟩, "") := decodeRequest valid
    | throw (IO.userError "valid reordered worker request rejected")
  unless observed == handle do throw (IO.userError "worker handle changed")
  for bad in [dispatch.push 16 ++ padded 2 2, dispatch ++ padded 16 2 ++ ByteArray.mk #[2],
      ByteArray.mk #[10] ++ padded held.encode.size.toUInt8 2 ++ held.encode ++ start,
      Proto.Wire.encodeBytes .empty 1 profile ++ start, dispatch ++ start ++ ByteArray.mk #[26, 0]] do
    if let .ok _ := decodeRequest bad then throw (IO.userError "malformed command accepted")
  let settle := fun suffix => (client "" fun request => do
    return (← echo request 0).encode ++ suffix).send handle .settle
  let .ok (.settlement (.settled true)) ← settle (ByteArray.mk #[24, 14, 32, 0])
    | throw (IO.userError "explicit default phase changed settlement")
  for bad in [ByteArray.mk #[24] ++ padded 14 2, ByteArray.mk #[24, 14, 50, 0]] do
    let .error (.unobserved _) ← settle bad
      | throw (IO.userError "malformed reply confirmed settlement")

private def reject (scope : String) (bytes : ByteArray) (dispatch := handle) (evidence := output) : IO Unit := do
  let route := client scope (fun _ => pure bytes)
  let .error (.unobserved _) ← route.send dispatch (.complete evidence)
    | throw (IO.userError "a mismatched completion response was usable")

private def checkStatus (scope : String) (code : UInt32) (expected : Reply) : IO Unit := do
  let captured ← IO.mkRef (none : Option ControlReply)
  let route := client scope fun request => do
    let reply ← echo request code
    captured.set (some reply)
    return reply.encode
  let .ok result ← route.send handle (.complete output)
    | throw (IO.userError "the exact completion response was rejected")
  unless result == expected do throw (IO.userError "completion status changed")
  let some reply ← captured.get | throw (IO.userError "missing recorded response")
  for changed in [{ output with derivationPath := "/store/other.drv" },
      { output with outputName := "dev" }, { output with outputPath := "/store/other" }] do
    reject scope reply.encode handle changed
  reject scope reply.encode { handle with dispatch.claimant := 29 }
  reject scope reply.encode { handle with dispatch.assignment := 14 }
  -- The echo alone cannot authenticate the guard result. A fabricated
  -- replay code for a first commit still passes the client's wire checks.
  if code == 8 then
    let changed := client scope fun _ => pure { reply with result := 9 }.encode
    let .ok (.completion (.decided .alreadyCommitted)) ← changed.send handle (.complete output)
      | throw (IO.userError "expected a well-formed replay with an unchanged echo")
  reject (if scope.isEmpty then String.ofList (List.replicate 64 'a') else "") reply.encode
  -- Earlier workers omitted the completion echo.
  reject scope { reply with evidence := ByteArray.empty }.encode
  -- An overflowing varint that truncates to this exact status on decode.
  let bytes := reply.encode
  let offset := reply.dispatch.size + 5
  unless bytes[offset]? == some code.toUInt8 do throw (IO.userError "unexpected fixture field order")
  reject scope (bytes.extract 0 offset ++ ByteArray.mk #[code.toUInt8 + 128,128,128,128,128,128,128,128,128,2]
    ++ bytes.extract (offset + 1) bytes.size)

-- A local result can outlive quiescence and settlement. An earlier phase
-- can still be observed without one, including after another cache starts.
private def checkSnapshots : IO Unit := do
  let phases : Array Hydra.WorkerExecution.Phase :=
    #[.held, .pending, .active, .stopping, .quiescent, .settled]
  let results : Array (Option (Except Unit Evidence)) :=
    #[none, some (.error ()), some (.ok output)]
  for phase in phases, code in [1:7] do
    for reply in results, status in [:3] do
      let route := client "" fun bytes => do
        let wire ← echo bytes 6
        return { wire with
          phase := code.toUInt32, local_result := status.toUInt32,
          evidence := if status == 2 then Hydra.Agent.Grpc.encodeEvidence output else .empty }.encode
      let answer ← route.send handle .observe
      if code ≤ 2 && reply.isSome then
        let .error (.unobserved _) := answer
          | throw (IO.userError "accepted a local result before launch")
      else
        let .ok (.observation (some actual)) := answer
          | throw (IO.userError "rejected a valid worker snapshot")
        unless actual == ⟨phase, reply⟩ do throw (IO.userError "changed worker snapshot")
  for command in ([.revoke, .confirmQuiescence, .observe] : List Hydra.Agent.Control.Command) do
    let route := client "" fun bytes => do
      let wire ← echo bytes (if command == Hydra.Protocol.WorkerControl.Command.observe then 7 else 6)
      return { wire with
        phase := if command == Hydra.Protocol.WorkerControl.Command.observe then 0 else 3,
        local_result := 2, evidence := Hydra.Agent.Grpc.encodeEvidence output }.encode
    let .error (.unobserved _) ← route.send handle command
      | throw (IO.userError "accepted a result outside a found observation")

private def checkLimit : IO Unit := do
  let large := { handle with dispatch.descriptor := String.ofList (List.replicate 16384 'x') }
  let path := String.ofList (List.replicate 16000 'y')
  let size ← IO.mkRef 0
  let route := client "" fun request => do
    size.set request.size
    return (← echo request 8).encode
  let send := fun path => route.send large (.complete { output with outputPath := path })
  let .ok (.completion (.decided .committed)) ← send path
    | throw (IO.userError "large completion failed")
  let full := path ++ String.ofList (List.replicate (32768 - (← size.get)) 'y')
  let .ok (.completion (.decided .committed)) ← send full
    | throw (IO.userError "maximum request lost its completion echo")
  unless (← size.get) == 32768 do throw (IO.userError "fixture missed the exact request limit")
  let .error (.invalidRequest _) ← send (full ++ "y")
    | throw (IO.userError "reply allowance increased the request limit")

open Std.Async Std.Net

private def checkEnvelope : IO Unit := do
  let check := Hydra.Transport.Grpc.unaryResult 0
  let refused : Grpc.Status := { code := .notFound, message := "unknown worker profile" }
  let empty := Grpc.Message.encodeId ByteArray.empty
  let only := Grpc.Metadata.trailersOnly refused
  let result ← check ⟨only, #[], .empty, none⟩
  unless result.status.code == .notFound && result.status.message == refused.message do
    throw (IO.userError "trailers-only refusal changed")
  let success : H2.Response := ⟨Grpc.Metadata.http200, Grpc.Metadata.statusHeaders .ok, empty, none⟩
  let single ← check success
  unless single.status.code == .ok && single.message.isEmpty do
    throw (IO.userError "one empty protobuf value did not count as a message")
  for invalid in #[{ success with data := .empty }, { success with data := empty ++ empty },
      { success with rstErrorCode := some 0 }, ⟨Grpc.Metadata.trailersOnly .ok, #[], .empty, none⟩,
      ⟨only, #[], empty, none⟩, ⟨only, Grpc.Metadata.statusHeaders refused, .empty, none⟩] do
    if let .ok _ ← (check invalid).toBaseIO then
      throw (IO.userError "malformed unary response supplied a result")

-- Each DATA fragment is followed by a PING. Waiting for its ACK before
-- sending the next fragment prevents TCP coalescing from hiding the number
-- of reads. The whole response fits below the first flow-control update.
private def serveFragments (listener : TCP.Socket.Server) (server : Grpc.Server) : IO Unit :=
  (do
    let socket ← listener.accept
    try
      let wire := H2.tcpTransportAsync socket
      let fragmented := { wire with send := fun bytes => do
        let (frame, _) ← IO.ofExcept (H2.Frame.decode (Bytes.Slice.ofByteArray bytes))
        if frame.type != .data then return ← wire.send bytes
        let parts := H2.Frame.dataFragmented frame.streamId frame.payload
          (frame.flags.has .endStream) 48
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

private def checkFragmentedCompletion : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 4
    let .v4 address ← listener.getSockName | throw (IO.userError "expected an IPv4 fixture socket")
    let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", address.port, 5000⟩
    let native : Hydra.Evaluator.Grpc.Endpoint := ⟨endpoint.host, endpoint.port, 5000⟩
    let large := { handle with dispatch.descriptor := String.ofList (List.replicate 10240 'x') }
    let scope := String.ofList (List.replicate 64 'a')
    let server := Grpc.Server.empty.register "hydra.worker.v1.RealizationWorker" "Control"
      fun bytes => do
        let request ← IO.ofExcept (ControlRequest.decode bytes)
        match request.operation with
        | 1 => return (.empty, { code := .failedPrecondition })
        | 2 => return (.empty, { code := .notFound })
        | _ => return ((← echo bytes 8).encode, .ok)
    let serve := IO.asTask (prio := .dedicated) (serveFragments listener server)
    let check (route : Client) : IO Unit := do
      let peer ← serve
      match ← route.send large (.complete output) with
      | .ok (.completion (.decided .committed)) => IO.ofExcept (← IO.wait peer)
      | .error (.unobserved cause) => throw cause
      | _ => throw (IO.userError "fragmented completion echo was rejected")
      let peer ← serve
      let .error .scopeRejected ← route.send handle .bind
        | throw (IO.userError "lost the worker scope refusal")
      IO.ofExcept (← IO.wait peer)
      let peer ← serve
      let .error .launchRejected ← route.send handle .start
        | throw (IO.userError "lost the worker launch refusal")
      IO.ofExcept (← IO.wait peer)
    check (Client.viaGrpc (fun s m bytes => do endpoint.callBefore (← endpoint.deadline) s m bytes) scope)
    check (Client.viaGrpc (fun s m bytes => do native.callBefore (← native.deadline) s m bytes) scope)

    let expired := Client.viaGrpc (endpoint.callBefore 0) scope
    let .error (.unobserved (.timeExpired ..)) ← expired.send large (.complete output)
      | throw (IO.userError "worker call ignored an expired deadline")
    let limited := Client.viaGrpc (fun s m bytes => do
      native.callBefore (← native.deadline) s m bytes (some 1024)) scope
    let peer ← serve
    let .error (.unobserved cause) ← limited.send large (.complete output)
      | throw (IO.userError "worker call ignored its wire budget")
    unless cause.toString.contains "HTTP/2 receive budget exceeded" do throw cause
    discard <| IO.wait peer
  finally
    listener.close

-- Both completion replies identify the exact command but disagree on its result.
-- The server has observed a command even if the caller cannot use the reply.
private def checkSingleReply : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 4
    let .v4 address ← listener.getSockName | throw (IO.userError "expected an IPv4 fixture socket")
    let calls ← IO.mkRef (0 : Nat)
    let server := Grpc.Server.empty.registerServerStream "hydra.worker.v1.RealizationWorker" "Control"
      fun bytes => do
        let committed := (← echo bytes 8).encode
        let conflict := (← echo bytes 3).encode
        let n ← calls.modifyGet fun n => (n, n + 1)
        let replies := match n % 3 with
          | 0 => #[committed, conflict]
          | 1 => #[]
          | _ => #[committed]
        return (replies, .ok)
    let peer ← IO.asTask (prio := .dedicated) (do
      for _ in [:7] do
        let socket ← listener.accept
        try
          H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor
        finally
          socket.close : Async Unit).block
    let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", address.port, 5000⟩
    let legacy : Hydra.Evaluator.Grpc.Endpoint := ⟨endpoint.host, endpoint.port, 5000⟩
    let named := Client.viaGrpc fun service method payload => do
      endpoint.callBefore (← endpoint.deadline) service method payload
    let native := Client.viaGrpc fun service method payload => do
      legacy.callBefore (← legacy.deadline) service method payload
    let checkRoute (route : Client) : IO Unit := do
      let send := route.send handle (.complete output)
      let duplicate ← send
      let missing ← send
      let single ← send
      let .error (.unobserved _) := duplicate
        | throw (IO.userError "two conflicting replies confirmed a completion")
      let .error (.unobserved _) := missing
        | throw (IO.userError "missing worker reply was usable")
      let .ok (.completion (.decided .committed)) := single
        | throw (IO.userError "single worker reply did not confirm completion")
    checkRoute named
    checkRoute native
    let socket ← TCP.Socket.Client.mk
    try
      let connection ← (do
        socket.connect (.v4 address)
        H2.Client.connectTransportAsync (H2.tcpTransportAsync socket) : Async _).block
      checkRoute (Client.onChannel ⟨connection, endpoint.host⟩)
    finally
      socket.close
    IO.ofExcept (← IO.wait peer)
    unless (← calls.get) == 9 do throw (IO.userError "expected nine server observations")
  finally
    listener.close

open Hydra.Agent.Grpc.Activities (Query Rows encodeRequest decodeReply) in
private def checkActivities : IO Unit := do
  let identity := String.ofList (List.replicate 64 'a')
  let scope := String.ofList (List.replicate 64 'b')
  let query : Query := ⟨scope, handle, output⟩
  let route : Hydra.Agent.Grpc.RouteAuthority := ⟨pure (identity, some scope), handle.dispatch.claimant⟩
  let reads ← IO.mkRef 0
  let serve (pinned : String) (rows : Option Rows) :=
    Hydra.Agent.Grpc.Activities.handle (some pinned) route (· == "profile") fun h e => do
      reads.modify (· + 1)
      return rows.bind fun rs => Hydra.Agent.ActivityCache.find [⟨handle, output, rs⟩] h e
  let rows : Rows := #[
    { kind := .copy, subject := output.outputPath, closed := true },
    { kind := .substitute, subject := output.outputPath, closed := false }]
  let read := serve identity (some rows)
  let (bytes, status) ← read (encodeRequest query)
  let some #[⟨.copy, path, true, none, none, none, none⟩,
      ⟨.substitute, other, false, none, none, none, none⟩] :=
      decodeReply query bytes
    | throw (IO.userError "worker activity order, kind or details changed")
  unless status.code == .ok && path == output.outputPath && other == path do
    throw (IO.userError "worker activity subject changed")
  -- Replay the same response against one changed field at a time.
  let denied := [{ query with scope := identity }, { query with handle.dispatch.claimant := 17 },
    { query with handle.dispatch.descriptor := "other" }]
  let changed := [{ query with handle.key.request := 17 }, { query with handle.key.generation := 17 },
    { query with handle.dispatch.operation := 17 }, { query with handle.dispatch.assignment := 17 },
    { query with evidence.derivationPath := "/store/other.drv" },
    { query with evidence.outputName := "dev" }, { query with evidence.outputPath := "/store/other" }]
  for q in denied ++ changed do
    if (decodeReply q bytes).isSome then throw (IO.userError "activity reply crossed requests")
  let rejectRead (handler : Grpc.UnaryHandler) (q : Query) := do
    let (reply, status) ← handler (encodeRequest q)
    if status.code == .ok || (decodeReply q reply).isSome then
      throw (IO.userError "unavailable worker activity appeared observed")
  for q in denied do rejectRead read q
  rejectRead (serve scope (some rows)) query
  unless (← reads.get) == 1 do throw (IO.userError "unauthorized route reached the activity cache")
  for q in changed do rejectRead read q
  rejectRead (serve identity none) query
  rejectRead (serve identity (some #[{
    kind := .build, subject := output.derivationPath, closed := true, status := some .succeeded }])) query
  rejectRead (serve identity (some #[{
    kind := .build, subject := output.derivationPath, closed := true, observedElapsedMs := some 0 }])) query
  let failed ← Hydra.Agent.Grpc.Activities.read query fun _ => throw (IO.userError "missing activity service")
  if failed.isSome then throw (IO.userError "failed activity call appeared observed")
  let missing := Proto.Wire.encodeBytes .empty 1 (encodeRequest query)
  if (decodeReply query missing).isSome then throw (IO.userError "missing observation became an empty list")
  let (reply, ok) ← serve identity (some #[]) (encodeRequest query)
  let some #[] := decodeReply query reply | throw (IO.userError "empty observation was lost")
  unless ok.code == .ok do throw (IO.userError "empty observation failed")

open Lean Hydra.Agent.ExecutionAuthority in
private def checkRecorder : IO Unit := do
  let base := "00000000000000000000000000000000-job.drv"
  let drv := "/nix/store/" ++ base
  let path := "/nix/store/11111111111111111111111111111111-job"
  let doc : Hydra.Evaluator.DerivationJson.Document :=
    ⟨#[(base, ⟨"x86_64-linux", #[("out", .deferred)], #[], #[]⟩)]⟩
  let report := Json.arr #[Json.mkObj [("drvPath", .str drv), ("outputs", Json.mkObj [("out", .str path)])]]
  let bundle ← IO.ofExcept (Hydra.Store.Realization.observeBuild ⟨"nix-store", "worker"⟩
    "/nix/store" doc drv report.compress)
  let expected : Evidence := ⟨drv, "out", path⟩
  let trace : Hydra.Agent.Grpc.Activities.Rows :=
    #[{ kind := .build, subject := drv, closed := true, observedElapsedMs := some 0 }]
  for (capture, rows) in [(false, none), (true, none), (true, some #[]), (true, some trace)] do
    let client ← IO.mkRef false
    let published ← IO.mkRef none
    let records ← IO.mkRef #[]
    let observe : NixObserver UInt64 UInt64 String := fun _ _ seen => published.set (some seen)
    let retain : NixRecorder UInt64 UInt64 String := fun h result seen => do
      records.modify (·.push (h, Hydra.Agent.NativeResult.evidenceOf result, toJson seen))
      throw (IO.userError "optional write failed")
    let realize := fun (sink : Option Hydra.Store.Realization.Observer) => do
      client.set sink.isSome
      if let some emit := sink then
        if let some seen := rows then emit seen
      return bundle
    let answer ← NixSelection.runObserved realize handle (if capture then some observe else none) (some retain)
    let #[(actual, evidence, saved)] ← records.get | throw (IO.userError "expected one observation")
    unless (← client.get) == capture && actual == handle && evidence == some expected &&
        Hydra.Agent.NativeResult.evidenceOf answer == some expected &&
        saved == toJson rows && toJson (← published.get) == saved do
      throw (IO.userError "recorder lost identity, changed capture or changed successful result")
    let failed ← (NixSelection.runObserved (fun sink => do
      discard (realize sink)
      throw (IO.userError "invalid build result")) handle (some observe) (some retain)).toBaseIO
    unless !failed.isOk && (← records.get).size == 1 do
      throw (IO.userError "recorded a failed command")

-- Keep the endpoint, registered Control guards and full native framing.
-- A typed handler can still return a snapshot its own client would reject.
open Hydra.Controller.WorkerDispatch in
private def checkInstalled : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 4
    let .v4 address ← listener.getSockName | throw (IO.userError "expected an IPv4 fixture socket")
    let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", address.port, 5000⟩
    let scope := String.ofList (List.replicate 64 'a')
    let calls ← IO.mkRef (#[] : Array Hydra.Agent.Control.Command)
    let answer ← IO.mkRef (Reply.start .started)
    let server := Hydra.Agent.Grpc.registerScopedControl Grpc.Server.empty (some "ledger")
      (fun seen request => do
        unless seen == scope && request.handle == handle do throw (IO.userError "changed dispatch")
        calls.modify (·.push request.command)
        answer.get) (· == "profile") (some ⟨pure ("ledger", some scope), 11⟩)
    let send := fun (table : Grpc.Server) h command => do
      let peer ← IO.asTask (prio := .dedicated) (do
        let socket ← listener.accept
        try H2.serveTransportAsync (H2.tcpTransportAsync socket) table.handlerFor
        finally socket.close : Async Unit).block
      let raw ← IO.mkRef (none : Option Grpc.CallResult)
      let route := ScopedTransport.viaGrpc fun service method bytes => do
        let result ← ScopedTransport.endpointCall endpoint service method bytes
        raw.set (some result)
        return result
      let result ← route.send scope h command
      IO.ofExcept (← IO.wait peer)
      let some reply ← raw.get | throw (IO.userError "missing Control reply")
      return (result, reply)
    let (.error .scopeRejected, _) ← send server { handle with dispatch.claimant := 12 } .start
      | throw (IO.userError "claimant mismatch reached Start")
    let (.error .launchRejected, _) ← send server { handle with dispatch.descriptor := "other" } .start
      | throw (IO.userError "descriptor mismatch reached Start")
    let (.ok (.start .started), first) ← send server handle .start
      | throw (IO.userError "valid Start rejected")
    answer.set (.start .existing)
    let (.ok (.start .existing), _) ← send server handle .start
      | throw (IO.userError "Start retry changed command")
    -- An old reply passes on the identical command, even on a fresh socket.
    let stale := Grpc.Server.empty.register "hydra.worker.v1.RealizationWorker" "Control"
      (fun _ => pure (first.message, first.status))
    let (.ok (.start .started), _) ← send stale handle .start
      | throw (IO.userError "expected identical Start replay to pass")
    let (.error (.unobserved _), _) ← send stale { handle with dispatch.assignment := 14 } .start
      | throw (IO.userError "stale Start survived changed assignment")
    let large := { output with outputPath := String.ofList (List.replicate 32768 'x') }
    let invalid : List Hydra.Agent.Control.Snapshot :=
      [⟨.pending, some (.ok output)⟩, ⟨.active, some (.ok large)⟩]
    for snapshot in invalid do
      answer.set (.observation (some snapshot))
      let (.error (.unobserved _), rejected) ← send server handle .observe
        | throw (IO.userError "unusable observation reached caller")
      unless rejected.status.code == .unavailable && rejected.message.isEmpty do
        throw (IO.userError "worker emitted an unusable observation as success")
    answer.set (.observation (some ⟨.active, some (.ok output)⟩))
    let (.ok (.observation (some ⟨.active, some (.ok evidence)⟩)), _) ← send server handle .observe
      | throw (IO.userError "active output was rejected")
    answer.set (.completion (.decided .committed))
    let (.ok (.completion (.decided .committed)), _) ← send server handle (.complete evidence)
      | throw (IO.userError "completion did not echo the observed output")
    unless evidence == output && (← calls.get) ==
        #[.start, .start, .observe, .observe, .observe, .complete output] do
      throw (IO.userError "worker dispatched a different command sequence")
  finally
    listener.close

def main : IO Unit := do
  checkInstalled
  checkRecorder
  checkActivities
  checkFields
  checkSnapshots
  checkEnvelope
  checkSingleReply
  checkFragmentedCompletion
  for scope in ["", String.ofList (List.replicate 64 'b')] do
    for (code, reply) in ([(3, .completion (.decided .conflict)), (7, .completion .unknown),
        (8, .completion (.decided .committed)), (9, .completion (.decided .alreadyCommitted)),
        (10, .completion (.decided .stale)), (11, .completion .noReply), (12, .completion .abstained),
        (16, .completion (.decided .unknown))] : List (UInt32 × Reply)) do
      checkStatus scope code reply
  checkLimit
  IO.println "Worker completion responses matched the submitted evidence"
