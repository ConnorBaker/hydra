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

private def exercise (client : Client) (id : Identity) (submits observations : IO.Ref Nat)
    (swap : IO.Ref Bool) : IO Unit := do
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

  -- A local handle associates one receive with its socket. A substituted
  -- callback result on that socket can still echo the exact same query.
  swap.set true
  let stale ← call .observe query
  let .ok .absent := stale.outcome | throw (IO.userError "expected the substituted absence")
  expect ((← observations.get) == 7 && stale.handle.connection != first.handle.connection)
    "substitution skipped the current invocation"

  -- A second client's first socket even reuses the same numeric handle.
  let other ← Client.create client.port
  let crossed ← other.callBefore ((← IO.monoMsNow) + 5000) .observe query 4096
  let .ok .absent := crossed.outcome | throw (IO.userError "expected the crossed absence")
  expect ((← observations.get) == 8 && decide (crossed.handle = first.handle))
    "independent clients did not reuse one numeric handle"
  let .error cause ← (call .observe (Observe.expectationQuery id ⟨1, 3⟩)).toBaseIO
    | throw (IO.userError "accepted an absence for a different generation")
  expect (cause.toString.contains "invalid BuildIngress reply") "changed query failed before echo validation"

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
  let swap ← IO.mkRef false
  let saved ← IO.mkRef (none : Option H2.StreamResponse)
  let handler : H2.StreamHandler := fun stream headers data ended sent => do
    let reply ← streamHandler scope service stream headers data ended sent
    unless ended do return reply
    if (← observations.get) == 5 then return { reply with body := reply.body ++ reply.body }
    if let some first ← saved.get then
      if ← swap.get then return first
    else saved.set (some reply)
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
