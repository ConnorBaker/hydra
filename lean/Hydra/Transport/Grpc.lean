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

/-- A physical h2c endpoint. Authority over the operations belongs to the
protocol using this endpoint. -/
structure Endpoint where
  host : String
  port : UInt16
  timeoutMs : Nat := 10000
  deriving Inhabited

/-- Resolve a physical selection when a call is attempted. A failed lookup
supplies no observation of the application operation. -/
abbrev AddressResolver := String → UInt16 → Async (Array SocketAddress)

/-- A listener binds a concrete local interface. Never silently substitute
another address if the configured literal is unsupported. -/
def bindAddress? (host : String) (port : UInt16) : Option SocketAddress := do
  guard (!host.contains '\x00')
  if let some address := IPv4Addr.ofString host then return .v4 ⟨address, port⟩
  return .v6 ⟨← IPv6Addr.ofString host, port⟩

-- H2 writes small control, header and data frames separately. Avoid waiting
-- for an acknowledgement between writes on both sides of a unary exchange.
-- This is a latency hint. If unavailable, keep the connected socket and the
-- same deadline, framing and close policy.
private def preferNoDelay (socket : TCP.Socket.Client) : IO Unit := do
  discard <| socket.noDelay.toBaseIO

/-- The pinned H2 listener substitutes IPv4 loopback for non-IPv4 input.
Bind with Lean's TCP API and delegate each connection to H2. -/
def listenH2c (config : H2.ServerConfig) (handler : H2.StreamHandler) : IO Unit := do
  let some address := bindAddress? config.host config.port
    | throw (IO.userError "expected a numeric IPv4 or IPv6 bind address")
  let server ← TCP.Socket.Server.mk
  try
    server.bind address
    server.listen 128
    IO.println s!"H2 h2c listening on {address} (Async)"
    (do
      repeat
        let client ← server.accept
        background (prio := .dedicated) do
          try
            preferNoDelay client
            H2.serveConnAsync (H2.tcpTransportAsync client) handler
          catch cause =>
            IO.eprintln s!"conn error: {cause}"
          finally
            client.close : Async Unit).block
  finally
    server.close

/-- Resolve numeric literals directly and ask Lean's asynchronous system
resolver for other hostnames. Preserve returned address preference. -/
def systemResolve : AddressResolver := fun host port => do
  if let some address := bindAddress? host port then return #[address]
  let addresses ← DNS.getAddrInfo host (toString port)
  return addresses.toList.eraseDups.toArray.map fun
    | .v4 address => .v4 ⟨address, port⟩
    | .v6 address => .v6 ⟨address, port⟩

/-- Keep the configured host in the HTTP request even when resolution
selects a different address. IPv6 literals require brackets. -/
def Endpoint.authority (endpoint : Endpoint) : String :=
  if (IPv6Addr.ofString endpoint.host).isSome then s!"[{endpoint.host}]:{endpoint.port}"
  else s!"{endpoint.host}:{endpoint.port}"

/-- One monotonic deadline can cover resolution and each attempted connection. -/
def Endpoint.deadline (endpoint : Endpoint) : BaseIO Nat := do
  return (← IO.monoMsNow) + endpoint.timeoutMs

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

private def headerValues (headers : Array Hpack.HeaderField) (name : String) : Array ByteArray :=
  let name := _root_.Grpc.Metadata.ascii name
  headers.filterMap fun field => if field.name == name then some field.value else none

/-- Require a successful protobuf gRPC response with one message and an
explicit success trailer before interpreting an effect receipt. The caller
checks non-success statuses separately when they have protocol meaning. -/
def unaryBody (label : String) (maxReplyBytes : Nat) (response : H2.Response) : IO ByteArray := do
  let status := _root_.Grpc.Client.statusFromHeaders response.headers response.trailers
  unless status.code == .ok do
    throw (IO.userError s!"{label} observation unconfirmed: {status.code.toUInt32} {status.message}")
  let envelope : Except String _root_.Grpc.Compression.Algorithm := do
    unless headerValues response.headers ":status" == #[_root_.Grpc.Metadata.ascii "200"] &&
      (headerValues response.trailers ":status").isEmpty &&
      (headerValues response.headers "grpc-status").isEmpty &&
      headerValues response.trailers "grpc-status" == #[_root_.Grpc.Metadata.ascii "0"] do
      throw s!"{label} reply requires HTTP 200 and a successful grpc-status trailer"
    let #[content] := headerValues response.headers "content-type"
      | throw s!"{label} reply requires one gRPC protobuf content type"
    let some content := String.fromUTF8? content | throw s!"{label} content type is not UTF-8"
    let media := (content.takeWhile (· != ';')).trimAscii.toString.toLower
    unless media == "application/grpc" || media == "application/grpc+proto" do
      throw s!"{label} reply requires a gRPC protobuf content type"
    match headerValues response.headers "grpc-encoding" with
    | #[] => return _root_.Grpc.Compression.Algorithm.identity
    | #[value] =>
      let some encoding := String.fromUTF8? value >>= _root_.Grpc.Compression.Algorithm.parse?
        | throw s!"unsupported {label} response encoding"
      return encoding
    | _ => throw s!"multiple {label} response encodings"
  let encoding ← IO.ofExcept envelope
  let frame := Bytes.Slice.ofByteArray response.data
  unless !frame.isEmpty && frame.get! 0 ≤ 1 && (frame.get! 0 == 0 || encoding != .identity) do
    throw (IO.userError s!"invalid {label} response compression flag")
  let (payload, trailing) ← IO.ofExcept (← _root_.Grpc.Message.decodeOneIO frame true encoding maxReplyBytes)
  unless trailing.isEmpty do throw (IO.userError s!"{label} requires one unary reply")
  return payload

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

/-- Send one unary request on an owned connection and await its complete HTTP/2
response. Use inside `withConnectionBefore` with the same receive byte limit.
The outer call enforces that limit and the absolute deadline. The caller
checks status, message framing and decoded payload size. -/
def boundedUnaryResponse (connection : H2.ClientConn) (maxReceivedWireBytes : Nat)
    (service method authority : String) (request : ByteArray) : Async H2.Response := do
  let (stream, _) ← _root_.Grpc.Client.startUnaryAsync connection service method authority request
  -- The pinned unary wrapper allows 200 receives regardless of response size.
  -- Each successful TCP read consumes at least one byte. The final step
  -- inspects the completed stream before trying to receive again.
  H2.Client.awaitResponseAsync connection stream (maxReceivedWireBytes + 1)

private def before [Inhabited α] (deadline : Nat) (action : Async α) : IO α := do
  let result ← (do
    let remaining := deadline - (← IO.monoMsNow)
    if remaining == 0 then throw deadlineExpired
    let timer ← Sleep.mk (.ofNat remaining)
    try
      Async.race action (do
        timer.wait
        throw deadlineExpired)
    finally
      timer.stop : Async α).block
  if deadline ≤ (← IO.monoMsNow) then throw deadlineExpired
  return result

private def withAddressesBefore [Inhabited α] (addresses : Array SocketAddress) (deadline : Nat)
    (action : H2.ClientConn → Async α) (maxReceivedWireBytes : Option Nat) : IO α := do
  let mut failure := IO.userError "the endpoint resolver returned no addresses"
  for address in addresses do
    if deadline ≤ (← IO.monoMsNow) then throw deadlineExpired
    let socket ← TCP.Socket.Client.mk
    try
      match ← (before deadline (socket.connect address)).toBaseIO with
      | .error cause => failure := cause
      | .ok () =>
        return ← before deadline do
          preferNoDelay socket
          let transport := H2.tcpTransportAsync socket
          let transport ← match maxReceivedWireBytes with
            | none => pure transport
            | some limit => limitReceive transport limit
          let connection ← H2.Client.connectTransportAsync transport
          action connection
    finally
      socket.close
  throw failure

/-- Resolve, connect, handshake, and run one physical action within an
absolute deadline. Try other addresses only when a TCP connect fails, before
any application request can have been sent. Closing the owned socket
isolates this call from retries. The receive budget includes HTTP/2 framing
and control traffic. -/
def Endpoint.withConnectionBefore [Inhabited α] (endpoint : Endpoint) (deadline : Nat)
    (action : H2.ClientConn → Async α) (maxReceivedWireBytes : Option Nat := none)
    (resolve : AddressResolver := systemResolve) : IO α := do
  if endpoint.host.isEmpty || endpoint.host.contains '\x00' || endpoint.port == 0 then
    throw (IO.userError "expected a gRPC host and nonzero port")
  let addresses ← before deadline (resolve endpoint.host endpoint.port)
  withAddressesBefore addresses deadline action maxReceivedWireBytes

/-- Send one unary call using the configured HTTP authority. -/
def Endpoint.callBefore (endpoint : Endpoint) (deadline : Nat) (service method : String)
    (request : ByteArray) (resolve : AddressResolver := systemResolve) : IO _root_.Grpc.CallResult :=
  endpoint.withConnectionBefore deadline (resolve := resolve) fun connection =>
    _root_.Grpc.Client.unaryCallAsync connection service method endpoint.authority request

/-- Use an existing IPv4 address under the same socket ownership and
deadline policy. -/
def withConnectionBefore [Inhabited α] (address : SocketAddressV4) (deadline : Nat)
    (action : H2.ClientConn → Async α) (maxReceivedWireBytes : Option Nat := none) : IO α :=
  withAddressesBefore #[.v4 address] deadline action maxReceivedWireBytes

/-- Make a library unary call before the same absolute connection deadline. -/
def callBefore (host : String) (address : SocketAddressV4) (deadline : Nat)
    (service method : String) (request : ByteArray) : IO _root_.Grpc.CallResult :=
  withConnectionBefore address deadline fun connection =>
    _root_.Grpc.Client.unaryCallAsync connection service method host request

end Hydra.Transport.Grpc
