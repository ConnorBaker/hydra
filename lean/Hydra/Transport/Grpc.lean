import Grpc.Client
import Grpc.Server
import Std.Async

/-! Shared deadline and socket ownership for native h2c unary calls. -/

namespace Hydra.Transport.Grpc

open Std.Async Std.Net

/-- Resolve the supported numeric IPv4 endpoints and the local alias. -/
def ipv4Address? (host : String) : Option IPv4Addr :=
  IPv4Addr.ofString (if host == "localhost" then "127.0.0.1" else host)

private def deadlineExpired : IO.Error := .timeExpired 0 "gRPC deadline expired"

/-- Refuse an oversized encoded gRPC request before waiting for its whole
body. Use with a unary handler that emits no response before peer half-close.
The ceiling excludes the five-byte gRPC message envelope. The handler's
decoded message limit applies separately. -/
def limitUnaryRequest (payloadBytes : Nat) (handle : H2.StreamHandler) : H2.StreamHandler :=
  fun stream headers data ended headersSent => do
    let size := Bytes.BE.readU32 (Bytes.Slice.ofByteArray data) 1
    if data.size > payloadBytes + 5 || size.any (fun n => n.toNat > payloadBytes) then
      let status := _root_.Grpc.Status.resourceExhausted "gRPC request exceeds its encoded size limit"
      return { headers := _root_.Grpc.Metadata.trailersOnly status }
    handle stream headers data ended headersSent

private def limitReceive (transport : H2.AsyncByteTransport) (limit : Nat) : BaseIO H2.AsyncByteTransport := do
  let received ← IO.mkRef (0 : Nat)
  return { transport with recv? := fun wanted => do
    let previous ← received.get
    let chunk ← transport.recv? (min wanted (limit - previous + 1))
    if let some bytes := chunk then
      let next := previous + bytes.size
      if next > limit then throw (IO.userError "gRPC HTTP/2 receive budget exceeded")
      received.set next
    return chunk }

/-- Dial, perform the HTTP/2 handshake, and act on the connection within the
same monotonic deadline. The action owns its socket, so a retry cannot receive
the retired call's reply. An expired deadline supplies no remote observation.
When supplied, the receive budget counts all incoming HTTP/2 bytes on the
owned connection, including control frames, headers, and message framing. -/
def withConnectionBefore [Inhabited α] (address : SocketAddressV4) (deadline : Nat)
    (action : H2.ClientConn → Async α) (maxReceivedWireBytes : Option Nat := none) : IO α := do
  let socket ← TCP.Socket.Client.mk
  try
    let response ← (do
      let remaining := deadline - (← IO.monoMsNow)
      if remaining == 0 then throw deadlineExpired
      let timer ← Sleep.mk (.ofNat remaining)
      try
        Async.race (do
          socket.connect (.v4 address)
          let transport := H2.tcpTransportAsync socket
          let transport ← match maxReceivedWireBytes with
            | none => pure transport
            | some limit => limitReceive transport limit
          let connection ← H2.Client.connectTransportAsync transport
          action connection) (do
            timer.wait
            throw deadlineExpired)
      finally
        timer.stop : Async α).block
    if deadline ≤ (← IO.monoMsNow) then throw deadlineExpired
    return response
  finally
    socket.close

/-- Make a library unary call before the same absolute connection deadline. -/
def callBefore (host : String) (address : SocketAddressV4) (deadline : Nat)
    (service method : String) (request : ByteArray) : IO _root_.Grpc.CallResult :=
  withConnectionBefore address deadline fun connection =>
    _root_.Grpc.Client.unaryCallAsync connection service method host request

end Hydra.Transport.Grpc
