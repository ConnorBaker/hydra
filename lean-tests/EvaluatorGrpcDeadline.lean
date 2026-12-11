import Hydra.Evaluator.Grpc
import Hydra.Evaluator.Grpc.Start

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
    (H2.serveTransportAsync (H2.tcpTransportAsync socket) (server.handlerFor)).block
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

def main : IO Unit := do
  checkSilentHandshake
  checkLateStart
  IO.println "evaluator gRPC deadlines passed"
