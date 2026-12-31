import HydraSystemLaws.Queue.BuildIngress.Acknowledgment
import HydraQueueRpc.BuildIngress
import HydraQueueRpc.BuildIngress.Receive
import HydraTestSupport.Assertions

open Std.Async Std.Net Hydra.Transport.Grpc
open Hydra.Controller.BuildIngress Hydra.Controller.BuildIngress.Native
open Proto.Wire (encodeBytes encodeString)
open Hydra.TestSupport (expect)

private def submission (id : Identity) (policy := "policy") : ByteArray :=
  let scope := encodeString (encodeString ByteArray.empty 1 id.authority) 2 id.history
  let identity := encodeString (encodeString scope 3 id.scope) 4 id.token
  let source := encodeString ByteArray.empty 1 "source"
  let digest := encodeBytes source 2 ⟨Array.replicate 32 0⟩
  let drv := encodeString (encodeString digest 3 "/nix/store") 4 "/nix/store/build.drv"
  let build := encodeString (encodeString drv 5 "out") 7 policy
  encodeBytes (encodeBytes ByteArray.empty 1 identity) 2 build

-- This fixture dials one connection at a time. Accept order is independent
-- of each client's handle allocation, and includes the dropped response.
private abbrev Log := IO.Ref (Array (Option Replay.Capture))

private def capture (log : Log) (peer : Nat) : IO Replay.Capture := do
  for _ in [:500] do
    if let some entry := (← log.get)[peer]? then
      let some c := entry | throw (IO.userError "expected a completed callback")
      return c
    IO.sleep 10
  throw (IO.userError s!"missing accepted connection {peer}")

-- Log the original callback before the fault and the socket writes only
-- after send returns. Dropping a successful Submit leaves the settings.
private def serve (listener : TCP.Socket.Server) (handler : H2.StreamHandler)
    (dropReply : IO.Ref Bool) (log : Log)
    (fault : Array Hpack.HeaderField → H2.StreamResponse → IO H2.StreamResponse) : IO Unit :=
  (do
    repeat
      if ← IO.checkCanceled then return
      let socket ← listener.accept
      let peer := (← log.get).size
      let reads ← IO.mkRef ByteArray.empty
      let writes ← IO.mkRef ByteArray.empty
      let calls ← IO.mkRef (#[] : Array (Replay.Request × H2.StreamResponse))
      try
        let tcp := H2.tcpTransportAsync socket
        let transport : H2.AsyncByteTransport := { tcp with
          send := fun bytes => do
            unless ← dropReply.get do
              tcp.send bytes
              writes.modify (· ++ bytes)
          recv? := fun n => do
            if ← dropReply.get then return none
            let data ← tcp.recv? n
            if let some bytes := data then reads.modify (· ++ bytes)
            return data }
        let recorded : H2.StreamHandler := fun stream headers data ended sent => do
          let reply ← handler stream headers data ended sent
          calls.modify (·.push (⟨stream, headers, data, ended, sent⟩, reply))
          if ended then fault headers reply else pure reply
        H2.serveConnAsync transport recorded
      finally
        let trace ← calls.get
        let entry ← match trace.back? with
          | some (req, reply) => pure (some (⟨peer, ← reads.get, trace.pop, req, reply, ← writes.get⟩ : Replay.Capture))
          | none => pure none
        log.modify (·.push entry)
        dropReply.set false
        socket.close : Async Unit).block

private def checked (log : Log) (peer : Nat) {client : Client} {method input}
    (got : Received client method input 4096) : IO Replay.Capture := do
  let c ← capture log peer
  expect (got.handle.connection == peer && got.replay peer c == some got.challenge)
    s!"failed owned socket replay {peer}"
  let truncated := { c with writes := c.writes.extract 0 (c.writes.size - 1) }
  let trailing := { c with reads := c.reads.push 0 }
  let reset := { c with writes := c.writes ++ (H2.Frame.rstStream got.handle.stream 8).encode }
  let crossed := { c with request.stream := got.handle.stream + 2 }
  for wrong in [truncated, trailing, reset, crossed, { c with reads := c.reads.extract 1 c.reads.size }] do
    expect ((got.replay peer wrong).isNone) "replayed incomplete or crossed frames"
  return c

private def localBuild (digest : String) : Build :=
  ⟨"source", digest, "/nix/store", "/nix/store/build.drv", "out", none, "policy", none⟩

private def digest := String.ofList (List.replicate 64 'a')

-- Exercise the deployed handler without the owned caller. Extra ordinary
-- metadata is permitted. Ambiguous challenges must not reach Submit.
private def metadata (log : Log) (client : Client) (id : Identity) (submits : IO.Ref Nat) : IO Unit := do
  let input := submission id
  let send := fun (extra : Array Hpack.HeaderField) => do
    let peer := (← log.get).size
    let address : SocketAddressV4 := ⟨.ofParts 127 0 0 1, client.port⟩
    let deadline := (← IO.monoMsNow) + 5000
    let response ← Hydra.Transport.Grpc.withConnectionBefore address deadline fun conn => do
      let (stream, _) ← Grpc.Client.startUnaryAsync conn "hydra.adhoc.v1.BuildIngress"
        "Submit" s!"127.0.0.1:{client.port}" input extra
      H2.Client.awaitResponseAsync conn stream
    let reply ← Hydra.Transport.Grpc.unaryResult 4096 response
    return (response, reply, ← capture log peer)
  let other : Hpack.HeaderField := ⟨"x-client".toUTF8, "fixture".toUTF8⟩
  let token ← Correlation.fresh
  let field := Correlation.field token
  let mixed := { field with name := "X-Hydra-Ingress-Call".toUTF8 }
  expect ((Correlation.check #[field, mixed]).isNone) "ignored alternate casing"
  let before ← submits.get
  for extra in [#[field, other, field], #[Correlation.field ByteArray.empty],
      #[Correlation.field ⟨Array.replicate 64 65⟩]] do
    let (_, reply, _) ← send extra
    expect (reply.status.code == .invalidArgument && reply.message.isEmpty &&
      (← submits.get) == before) "malformed challenge reached Submit"
  let (plain, reply, _) ← send #[other]
  let some (.registered _) := acceptReceipt input reply
    | throw (IO.userError "untagged standard request failed")
  expect (Correlation.check plain.headers == some none) "unsolicited call echo"
  -- Deliberately reuse the exact metadata and request on two peers.
  let first := (← log.get).size
  let (tagged, reply, prior) ← send #[field, other]
  let some (.registered _) := acceptReceipt input reply
    | throw (IO.userError "tagged request with metadata failed")
  expect ((Correlation.accept token tagged).isSome && (← submits.get) == before + 2)
    "tagged call with other metadata changed operation count"

  let (again, _, later) ← send #[field, other]
  expect (Replay.check first prior tagged && Replay.check (first + 1) later again &&
    prior.writes == later.writes && prior.reads == later.reads && prior.request.stream == 1 &&
    !(Replay.check (first + 1) prior again)) "equal bytes erased the accepted socket"

-- One uncompressed protobuf request occupies three DATA frames. Keep the
-- response under its own window using the normal gzip negotiation.
private def fragmented (log : Log) (port : UInt16) (id : Identity) (submits : IO.Ref Nat) : IO Unit := do
  let client ← Client.create port
  let input := submission id (String.ofList (List.replicate 40000 'p'))
  let payload := Grpc.Message.encodeId input
  let start := (← log.get).size
  let before ← submits.get
  let send := fun (i : Nat) => do
    let got ← client.callBefore ((← IO.monoMsNow) + 10000) .submit input 65536
    let .ok (.registered _) := got.outcome | throw (IO.userError "fragmented Submit failed")
    let peer := start + i
    let c ← capture log peer
    expect (got.handle.connection == i && got.handle.stream == 1 &&
      (← submits.get) == before + i + 1 && got.replay peer c == some got.challenge)
      "fragmented call lost its peer, challenge or registration"
    let #[(a, response), (b, second)] := c.prefixes
      | throw (IO.userError "expected two partial callbacks")
    expect (a.data == payload.extract 0 16384 && b.data == payload.extract 0 32768 &&
      c.request.data == payload && c.request.ended && !a.ended && !b.ended)
      "wrong accumulated DATA"
    let (frames, used) ← IO.ofExcept <| H2.decodeFrames (Bytes.Slice.ofByteArray c.writes)
    let updates := frames.filter (·.type == .windowUpdate)
    expect (used == c.writes.size && updates.map (·.streamId) == #[0, 1]) "missing window credit"
    let without := (frames.filter (·.type != .windowUpdate)).foldl (fun acc f => acc ++ f.encode) ByteArray.empty
    expect ((Replay.client without).isSome && (got.replay peer { c with writes := without }).isNone)
      "a decodable response hid dropped window updates"
    let first := H2.Frame.data 1 a.data
    let middle := H2.Frame.data 1 (payload.extract 16384 32768)
    let last := H2.Frame.data 1 (payload.extract 32768 payload.size) true
    let data := first.encode ++ middle.encode ++ last.encode
    let headers := c.reads.extract 0 (c.reads.size - data.size)
    expect (headers ++ data == c.reads) "unexpected raw request fragment boundaries"
    for invalid in [c.prefixes.pop, c.prefixes.reverse, c.prefixes.push (c.request, c.reply),
        #[({ a with sent := true }, response), (b, second)],
        #[({ a with data := a.data.push 0 }, response), (b, second)],
        #[(a, { response with finished := true }), (b, second)],
        #[(a, response), (b, { second with trailers := c.reply.trailers })]] do
      expect ((got.replay peer { c with prefixes := invalid }).isNone) "wrong callback trace replayed"
    for bad in [first.encode ++ last.encode, middle.encode ++ first.encode ++ last.encode,
        (H2.Frame.data 1 a.data true).encode ++ middle.encode ++ last.encode, data ++ last.encode] do
      expect ((got.replay peer { c with reads := headers ++ bad }).isNone) "wrong DATA sequence replayed"
    return (got, c)
  let (first, a) ← send 0
  let (next, b) ← send 1
  expect (first.challenge != next.challenge && (first.replay start b).isNone &&
    (next.replay (start + 1) { b with prefixes := a.prefixes }).isNone)
    "fragmented calls on independent sockets were interchangeable"

private def exercise (log : Log) (client : Client) (id : Identity) (submits observations : IO.Ref Nat)
    (swap : IO.Ref Nat) : IO Unit := do
  let call : (m : Method) → (bytes : ByteArray) → IO (Received client m bytes 4096) := fun m bytes => do
    client.callBefore ((← IO.monoMsNow) + 5000) m bytes 4096
  let query := Observe.expectationQuery id ⟨1, 2⟩
  let .error _ ← (client.callBefore 0 .observe query).toBaseIO
    | throw (IO.userError "an expired Observe reached the service")
  let .error error ← (call .submit ⟨Array.replicate (maxRequestBytes + 1) 0⟩).toBaseIO
    | throw (IO.userError "oversized Submit reached the service")
  expect (error.toString.contains "request too large") "oversized input did not fail locally"
  let first ← call .observe query
  let original ← checked log 0 first
  let .ok .absent := first.outcome | throw (IO.userError "missing first absence")
  let second ← call .observe query
  discard <| checked log 1 second
  let .ok .keyMismatch := second.outcome | throw (IO.userError "stale absence on second call")
  expect (first.response.data[0]? == some 1 && second.response.data[0]? == some 1)
    "default caller did not negotiate gzip"
  expect (first.handle.connection == 0 && first.handle.stream == 1 && second.handle.stream == 1 &&
    first.handle.connection != second.handle.connection) "fresh sockets reused one handle"
  let refused ← call .observe query
  discard <| checked log 2 refused
  let .error status := refused.outcome | throw (IO.userError "service exception yielded an answer")
  expect (status.code == .unavailable) "unavailable status lost"
  let wrong ← call .submit query
  discard <| checked log 3 wrong
  let .error status := wrong.outcome | throw (IO.userError "query was accepted as a submission")
  expect (status.code == .invalidArgument) "bad Submit status lost"
  let input := submission id
  let .error _ ← (call .submit input).toBaseIO | throw (IO.userError "lost reply was confirmed")
  expect ((← submits.get) == 1) "unexpected automatic retry"
  let recovered ← call .submit input
  let lost ← capture log 4
  let retry ← checked log 5 recovered
  -- Inspect the retained callback separately from the failed caller.
  let some (some token) := Correlation.check lost.request.headers
    | throw (IO.userError "missing dropped challenge")
  let some prepared := Correlation.accept token (Gzip.asResponse lost.reply)
    | throw (IO.userError "missing dropped echo")
  let some (.registered prior) := acceptReceipt input (← unaryResult 4096 prepared)
    | throw (IO.userError "dropped Submit never produced a receipt")
  expect (lost.request.data == retry.request.data && lost.request.stream == retry.request.stream &&
    token != recovered.challenge &&
    (Replay.client lost.writes).isNone && (recovered.replay 4 lost).isNone)
    "treated a dropped Submit as a delivered receipt"
  let .ok (.registered key) := recovered.outcome | throw (IO.userError "registration retry failed")
  expect (key == prior && key.request == 1 && key.generation == 2 && (← submits.get) == 2 &&
    recovered.handle.connection == wrong.handle.connection + 2) "lost attempt reused a connection"

  -- A successful read can fail during encoding. That failure carries no
  -- application data. A failed decision with a released charge does.
  let invalid ← call .observe query
  discard <| checked log 6 invalid
  let .error status := invalid.outcome | throw (IO.userError "invalid digest yielded an answer")
  expect (status.code == .unavailable && invalid.response.data.isEmpty)
    "encoding failure did not produce an empty refusal"
  let .error cause ← (call .observe query).toBaseIO
    | throw (IO.userError "accepted a duplicate gzip frame")
  expect (cause.toString.contains "requires one unary reply") "duplicate missed the unary check"
  let intact ← call .observe query
  discard <| checked log 8 intact
  let .ok (.registered key build (.terminal .failed) (some grant)) := intact.outcome
    | throw (IO.userError "failed build confused with RPC refusal")
  expect (intact.response.data[0]? == some 1 && key.request == 1 && key.generation == 2 &&
    decide (build = localBuild digest) && grant.operation == 7 && grant.assignment == 3 &&
    !grant.chargeHeld) "wrong registered decision or release"

  -- The old whole response must fail even on a new client which reuses
  -- the numeric stream and connection. The query and gzip data are intact.
  swap.set 1
  for caller in [client, ← Client.create client.port] do
    let .error cause ← (caller.callBefore ((← IO.monoMsNow) + 5000) .observe query 4096).toBaseIO
      | throw (IO.userError "accepted an earlier whole response")
    expect (cause.toString.contains "call echo") "wrong rejection for crossed response"
  for peer in [9, 10] do
    let stale ← capture log peer
    expect (stale.writes == original.writes && !(Replay.check peer stale first.wire))
      "substitution agreed with the actual callback"
  expect ((← observations.get) == 8) "substitution skipped the current invocation"

  -- Reattaching a current challenge to old bytes defeats this check.
  -- The caller needs an intact channel even with distinct challenges.
  swap.set 2
  let forged ← call .observe query
  let .ok .absent := forged.outcome | throw (IO.userError "expected the substituted body")
  let crossed ← capture log 11
  expect (forged.handle.connection == 10 && forged.response.data == first.response.data &&
    (forged.replay 11 crossed).isNone) "substituted body matched the fresh callback"
  expect (forged.challenge != first.challenge) "reused call challenge"
  let .error cause ← (call .observe (Observe.expectationQuery id ⟨1, 3⟩)).toBaseIO
    | throw (IO.userError "accepted an absence for a different generation")
  expect (cause.toString.contains "invalid BuildIngress reply") "changed query failed before echo validation"

  -- Missing and repeated metadata fail even on otherwise valid replies.
  for mode in [3, 4, 5] do
    swap.set mode
    let .error cause ← (call .observe query).toBaseIO
      | throw (IO.userError "invalid correlation metadata passed")
    expect (cause.toString.contains "call echo") "incorrect metadata failure"

  -- An old listener can execute Submit yet omit the new metadata.
  swap.set 3
  let before ← submits.get
  let .error cause ← (call .submit input).toBaseIO
    | throw (IO.userError "an untagged response confirmed Submit")
  expect (cause.toString.contains "call echo" && (← submits.get) == before + 1)
    "lost correlation was treated as a negative receipt"
  let untagged ← capture log 16
  let some observed := Replay.client untagged.writes | throw (IO.userError "missing untagged reply")
  expect (!(Replay.check 16 untagged observed)) "missing challenge survived frame replay"
  swap.set 0
  metadata log client id submits
  fragmented log client.port id submits

-- Positional replies and inner field schemas have different acceptance rules.
-- A permissive general decoder would admit padded tags at the outer boundary.
private def positional : IO Unit := do
  let bytes := fun (xs : Array UInt8) => ByteArray.mk xs
  let sent := bytes #[128,0,42]
  let read := Observe.decodeAnswer 256 sent
  let echoed := echo sent
  let key := bytes #[8,0,16,0]
  let build := bytes #[10,0,18,0,26,0,34,0,42,0,58,0]
  let body := fun k => (encodeBytes (encodeBytes .empty 1 k) 2 build) ++ bytes #[24,0]
  let registered := fun row => encodeBytes echoed 5 row
  let charge := bytes #[8,0,18,1,48]
  let some (.registered ⟨0,0⟩ _ .unknown (some ⟨0,0,false⟩)) :=
      read (registered (encodeBytes (body key) 4 (charge ++ bytes #[24,0])))
    | throw (IO.userError "explicit false hold was lost")
  expect (read (registered (encodeBytes (body key) 4 charge))).isNone "missing hold defaulted to false"
  for inner in [bytes #[136,0,0,16,0], bytes #[8,0]] do
    let some (.registered ⟨0,0⟩ _ .unknown none) := read (registered (body inner))
      | throw (IO.userError "changed inner key or implicit-zero generation policy")
    expect (decodeReceipt sent (encodeBytes echoed 2 inner)).isNone "Submit accepted a noncanonical key"
  for malformed in [echoed ++ bytes #[146,0,0], echoed ++ bytes #[18,128,0],
      (registered (body key)).push 0, registered ((body key) ++ bytes #[24,0])] do
    expect (read malformed).isNone "accepted a padded, repeated or trailing field"

def main : IO Unit := do
  positional
  let scope : Scope := ⟨"authority", "history", "scope"⟩
  let id : Identity := ⟨scope, "token"⟩
  let submits ← IO.mkRef 0
  let observations ← IO.mkRef 0
  let dropReply ← IO.mkRef false
  let service : Service := {
    submit := fun received _ => do
      expect (decide (id = received)) "wrong submission identity"
      submits.modify (· + 1)
      dropReply.set ((← submits.get) == 1)
      return .registered ⟨1, 2⟩
    observe := fun _ _ => do
      let n ← observations.modifyGet fun n => (n, n + 1)
      if n == 0 then return .absent
      if n == 2 then throw (IO.userError "observation unavailable")
      if 3 ≤ n && n ≤ 5 then
        let build := localBuild (if n == 3 then "zz" else digest)
        return .registered ⟨1, 2⟩ build (.terminal .failed) (some ⟨7, 3, false⟩)
      return .keyMismatch }
  let swap ← IO.mkRef (0 : Nat)
  let saved ← IO.mkRef (none : Option H2.StreamResponse)
  let log ← IO.mkRef #[]
  let handler := Correlation.serve (streamHandler scope service)
  let fault := fun (headers : Array Hpack.HeaderField) (reply : H2.StreamResponse) => do
    if (← observations.get) == 5 then return { reply with body := reply.body ++ reply.body }
    if let some first ← saved.get then
      let some token := reply.headers.back? | throw (IO.userError "expected response metadata")
      match ← swap.get with
      | 1 => return first
      | 2 => return { reply with body := first.body }
      | 3 => return { reply with headers := reply.headers.pop }
      | 4 => return { reply with headers := reply.headers.push token }
      | 5 => return { reply with trailers := reply.trailers.push token }
      | _ => pure ()
    else
      let offers := (headers.filter (·.name == "grpc-accept-encoding".toUTF8)).map (·.value)
      expect (offers == #["identity,gzip".toUTF8]) "unexpected owned unary encoding offer"
      saved.set (some reply)
    return reply
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 8
    let .v4 address ← listener.getSockName | throw (IO.userError "expected IPv4")
    let peer ← IO.asTask (prio := .dedicated) (serve listener handler dropReply log fault)
    try
      exercise log (← Client.create address.port) id submits observations swap
    finally
      IO.cancel peer
  finally
    listener.close
  IO.println "owned BuildIngress calls passed"
