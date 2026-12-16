import HydraQueueRpc.BuildIngress
import HydraQueueRpc.BuildIngress.Receive

open Std.Async Std.Net
open Hydra.Controller.BuildIngress Hydra.Controller.BuildIngress.Native
open Proto.Wire (encodeBytes encodeString)

private def expect (test : Bool) (message : String) : IO Unit :=
  unless test do throw (IO.userError message)

private def submission (id : Identity) : ByteArray :=
  let scope := encodeString (encodeString ByteArray.empty 1 id.authority) 2 id.history
  let identity := encodeString (encodeString scope 3 id.scope) 4 id.token
  let source := encodeString ByteArray.empty 1 "source"
  let digest := encodeBytes source 2 ⟨Array.replicate 32 0⟩
  let drv := encodeString (encodeString digest 3 "/nix/store") 4 "/nix/store/build.drv"
  let build := encodeString (encodeString drv 5 "out") 7 "policy"
  encodeBytes (encodeBytes ByteArray.empty 1 identity) 2 build

-- Drop the first successful Submit response after the service ran.
-- The caller must retry explicitly on another owned connection.
private def serve (listener : TCP.Socket.Server) (handler : H2.StreamHandler)
    (dropReply : IO.Ref Bool) : IO Unit := do
  repeat
    if ← IO.checkCanceled then return
    let socket ← listener.accept.block
    try
      let tcp := H2.tcpTransportAsync socket
      let transport : H2.AsyncByteTransport := { tcp with
        send := fun bytes => do unless ← dropReply.get do tcp.send bytes
        recv? := fun n => do if ← dropReply.get then return none else tcp.recv? n }
      (H2.serveTransportAsync transport handler).block
    finally
      dropReply.set false
      socket.close

private def localBuild (digest : String) : Build :=
  ⟨"source", digest, "/nix/store", "/nix/store/build.drv", "out", none, "policy", none⟩

private def digest := String.ofList (List.replicate 64 'a')

-- Exercise the deployed handler without the owned caller. Extra ordinary
-- metadata is permitted. Ambiguous challenges must not reach Submit.
private def metadata (client : Client) (id : Identity) (submits : IO.Ref Nat) : IO Unit := do
  let input := submission id
  let send := fun (extra : Array Hpack.HeaderField) => do
    let address : SocketAddressV4 := ⟨.ofParts 127 0 0 1, client.port⟩
    let deadline := (← IO.monoMsNow) + 5000
    let response ← Hydra.Transport.Grpc.withConnectionBefore address deadline fun conn => do
      let (stream, _) ← Grpc.Client.startUnaryAsync conn "hydra.adhoc.v1.BuildIngress"
        "Submit" s!"127.0.0.1:{client.port}" input extra
      H2.Client.awaitResponseAsync conn stream
    let reply ← Hydra.Transport.Grpc.unaryResult 4096 response
    return (response, reply)
  let other : Hpack.HeaderField := ⟨"x-client".toUTF8, "fixture".toUTF8⟩
  let token ← Correlation.fresh
  let field := Correlation.field token
  let mixed := { field with name := "X-Hydra-Ingress-Call".toUTF8 }
  expect ((Correlation.check #[field, mixed]).isNone) "ignored alternate casing"
  let before ← submits.get
  for extra in [#[field, other, field], #[Correlation.field ByteArray.empty],
      #[Correlation.field ⟨Array.replicate 64 65⟩]] do
    let (_, reply) ← send extra
    expect (reply.status.code == .invalidArgument && reply.message.isEmpty &&
      (← submits.get) == before) "malformed challenge reached Submit"
  let (plain, reply) ← send #[other]
  let some (.registered _) := acceptReceipt input reply
    | throw (IO.userError "untagged standard request failed")
  expect (Correlation.check plain.headers == some none) "unsolicited call echo"
  let (tagged, reply) ← send #[field, other]
  let some (.registered _) := acceptReceipt input reply
    | throw (IO.userError "tagged request with metadata failed")
  expect ((Correlation.accept token tagged).isSome && (← submits.get) == before + 2)
    "tagged call with other metadata changed operation count"

private def exercise (client : Client) (id : Identity) (submits observations : IO.Ref Nat)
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
  let .ok .absent := first.outcome | throw (IO.userError "missing first absence")
  let second ← call .observe query
  let .ok .keyMismatch := second.outcome | throw (IO.userError "stale absence on second call")
  expect (first.response.data[0]? == some 1 && second.response.data[0]? == some 1)
    "default caller did not negotiate gzip"
  expect (first.handle.connection == 0 && first.handle.stream == 1 && second.handle.stream == 1 &&
    first.handle.connection != second.handle.connection) "fresh sockets reused one handle"
  let refused ← call .observe query
  let .error status := refused.outcome | throw (IO.userError "service exception yielded an answer")
  expect (status.code == .unavailable) "unavailable status lost"
  let wrong ← call .submit query
  let .error status := wrong.outcome | throw (IO.userError "query was accepted as a submission")
  expect (status.code == .invalidArgument) "bad Submit status lost"
  let input := submission id
  let .error _ ← (call .submit input).toBaseIO | throw (IO.userError "lost reply was confirmed")
  expect ((← submits.get) == 1) "unexpected automatic retry"
  let recovered ← call .submit input
  let .ok (.registered key) := recovered.outcome | throw (IO.userError "registration retry failed")
  expect (key.request == 1 && key.generation == 2 && (← submits.get) == 2 &&
    recovered.handle.connection == wrong.handle.connection + 2) "lost attempt reused a connection"

  -- A successful read can fail during encoding. That failure carries no
  -- application data. A failed decision with a released charge does.
  let invalid ← call .observe query
  let .error status := invalid.outcome | throw (IO.userError "invalid digest yielded an answer")
  expect (status.code == .unavailable && invalid.response.data.isEmpty)
    "encoding failure did not produce an empty refusal"
  let .error cause ← (call .observe query).toBaseIO
    | throw (IO.userError "accepted a duplicate gzip frame")
  expect (cause.toString.contains "requires one unary reply") "duplicate missed the unary check"
  let intact ← call .observe query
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
  expect ((← observations.get) == 8) "substitution skipped the current invocation"

  -- Reattaching a current challenge to old bytes defeats this check.
  -- The caller needs an intact channel even with distinct challenges.
  swap.set 2
  let forged ← call .observe query
  let .ok .absent := forged.outcome | throw (IO.userError "expected the substituted body")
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
  swap.set 0
  metadata client id submits

def main : IO Unit := do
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
  let handler : H2.StreamHandler := fun stream headers data ended sent => do
    let reply ← Correlation.serve (streamHandler scope service) stream headers data ended sent
    unless ended do return reply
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
    let peer ← IO.asTask (prio := .dedicated) (serve listener handler dropReply)
    try
      exercise (← Client.create address.port) id submits observations swap
    finally
      IO.cancel peer
  finally
    listener.close
  IO.println "owned BuildIngress calls passed"
