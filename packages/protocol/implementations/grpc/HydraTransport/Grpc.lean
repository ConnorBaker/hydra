import HydraSessions.AuthorityCall.Unary
import Grpc.Client
import Grpc.Server
import Std.Async
import Std.Http.Data.URI.Basic

/-! Shared deadline and socket ownership for native h2c unary calls. -/

namespace Hydra.Transport.Grpc

open Std.Async Std.Net

/-- Resolve the supported numeric IPv4 endpoints and the local alias. -/
def ipv4Address? (host : String) : Option IPv4Addr :=
  IPv4Addr.ofString (if host == "localhost" then "127.0.0.1" else host)

/-- Check a client host without resolving it. Keep listener addresses
and the identity of a protected peer separate from this route. -/
def validClientHost (host : String) : Bool :=
  !host.contains '\x00' &&
    ((IPv4Addr.ofString host).isSome || (Std.Http.URI.DomainName.ofString? host).isSome)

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

-- The installed decoder handles identity and gzip. Keep the HTTP/2
-- offer and the accepted response headers in sync.
private def replyEncodings : List _root_.Grpc.Compression.Algorithm := [.identity, .gzip]

/-- Send an uncompressed unary request with Hydra's reply encodings.
Keep the stream id and parsed timeout for the caller's receive loop. -/
def startUnary (connection : H2.ClientConn) (service method authority : String)
    (request : ByteArray) (extraHeaders : Array Hpack.HeaderField := #[]) :
    Async (UInt32 × Option Nat) :=
  _root_.Grpc.Client.startUnaryAcceptingAsync replyEncodings connection service method authority
    request extraHeaders

private def responseEncoding (label : String) (response : H2.Response) :
    Except String _root_.Grpc.Compression.Algorithm := do
  unless response.rstErrorCode.isNone &&
      headerValues response.headers ":status" == #[_root_.Grpc.Metadata.ascii "200"] &&
      (headerValues response.trailers ":status").isEmpty do
    throw s!"{label} requires an uninterrupted HTTP 200 response"
  let #[content] := headerValues response.headers "content-type"
    | throw s!"{label} reply requires one gRPC protobuf content type"
  let some content := String.fromUTF8? content | throw s!"{label} content type is not UTF-8"
  let media := (content.takeWhile (· != ';')).trimAscii.toString.toLower
  unless media == "application/grpc" || media == "application/grpc+proto" do
    throw s!"{label} reply requires a gRPC protobuf content type"
  match headerValues response.headers "grpc-encoding" with
  | #[] => return _root_.Grpc.Compression.Algorithm.identity
  | #[value] =>
    let parsed := String.fromUTF8? value >>= _root_.Grpc.Compression.Algorithm.parse?
    let some encoding := parsed.filter replyEncodings.contains
      | throw s!"unsupported {label} response encoding"
    return encoding
  | _ => throw s!"multiple {label} response encodings"

/-- Require a successful protobuf gRPC response with one message and an
explicit success trailer before interpreting an effect receipt. The caller
checks non-success statuses separately when they have protocol meaning. -/
def unaryBody (label : String) (maxReplyBytes : Nat) (response : H2.Response) : IO ByteArray := do
  let status := _root_.Grpc.Client.statusFromHeaders response.headers response.trailers
  unless status.code == .ok do
    throw (IO.userError s!"{label} observation unconfirmed: {status.code.toUInt32} {status.message}")
  unless (headerValues response.headers "grpc-status").isEmpty &&
      headerValues response.trailers "grpc-status" == #[_root_.Grpc.Metadata.ascii "0"] do
    throw (IO.userError s!"{label} reply requires a successful grpc-status trailer")
  let encoding ← IO.ofExcept (responseEncoding label response)
  let frame := Bytes.Slice.ofByteArray response.data
  unless !frame.isEmpty && frame.get! 0 ≤ 1 && (frame.get! 0 == 0 || encoding != .identity) do
    throw (IO.userError s!"invalid {label} response compression flag")
  let (payload, trailing) ← IO.ofExcept (← _root_.Grpc.Message.decodeOneIO frame true encoding maxReplyBytes)
  unless trailing.isEmpty do throw (IO.userError s!"{label} requires one unary reply")
  return payload

/-- A worker may explicitly refuse a command before applying it. Accept
a canonical failure in trailers or a Trailers-Only response with no data.
Successful calls require exactly one decoded reply before any projection
to the single-message library result. -/
def unaryResult (maxReplyBytes : Nat) (response : H2.Response) : IO _root_.Grpc.CallResult := do
  let status := _root_.Grpc.Client.statusFromHeaders response.headers response.trailers
  if status.code == .ok then
    let message ← unaryBody "unary" maxReplyBytes response
    return ⟨status, message, response.headers, response.trailers⟩
  discard <| IO.ofExcept (responseEncoding "unary" response)
  let initial := headerValues response.headers "grpc-status"
  let final := headerValues response.trailers "grpc-status"
  let expected := #[_root_.Grpc.Metadata.ascii (toString status.code.toUInt32)]
  unless response.data.isEmpty && ((initial.isEmpty && final == expected) ||
      (initial == expected && response.trailers.isEmpty)) do
    throw (IO.userError "expected one explicit unary failure status without a message")
  return ⟨status, ByteArray.empty, response.headers, response.trailers⟩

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
  let (stream, _) ← startUnary connection service method authority request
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

/-- Allow one default-sized message plus the same amount for handshake,
framing and control traffic. The message decoder still checks its own limit. -/
def defaultUnaryWireBytes : Nat := 2 * _root_.Grpc.Message.defaultMaxMsgSize

-- Examine the complete response before projecting to a CallResult.
private def callUnary (connection : H2.ClientConn) (maxReceivedWireBytes : Nat)
    (service method authority : String) (request : ByteArray) : Async _root_.Grpc.CallResult := do
  let response ← boundedUnaryResponse connection maxReceivedWireBytes service method authority request
  unaryResult _root_.Grpc.Message.defaultMaxMsgSize response

/-- A caller-owned h2c connection for sequential unary calls. The caller
supplies the HTTP authority and replaces a closed or failed connection.
This adapter provides no pooling, credentials, deadlines or retries. -/
structure UnaryChannel where
  /-- Existing HTTP/2 connection, used for at most one call at a time. -/
  connection : H2.ClientConn
  /-- HTTP authority supplied on each call over this connection. -/
  authority : String

/-- Check the whole response before exposing a single reply. Use the
library's default message size limit in both directions. -/
def UnaryChannel.call (channel : UnaryChannel) (service method : String)
    (request : ByteArray) : IO _root_.Grpc.CallResult := do
  if request.size > _root_.Grpc.Message.defaultMaxMsgSize then
    return ⟨.resourceExhausted "message too large", ByteArray.empty, #[], #[]⟩
  let state ← channel.connection.state.get
  if state.wentAway then
    throw (IO.userError "unary call after HTTP/2 GOAWAY")
  let expected := state.nextClientStreamId
  unless expected.toNat < 2^31 ∧ expected.toNat % 2 = 1 ∧ (state.getStream expected).isNone = true do
    throw (IO.userError "expected an unused odd 31-bit HTTP/2 client stream")
  let (stream, timeout) ← (startUnary channel.connection service method channel.authority request).block
  -- The send has already run. Discard a crossed channel without retrying.
  unless stream = expected do
    throw (IO.userError "unexpected HTTP/2 stream allocation")
  let response ← H2.Client.awaitUnary channel.connection stream timeout
  unaryResult _root_.Grpc.Message.defaultMaxMsgSize response

/-- Send one unary call using the configured HTTP authority. The 8 MiB
receive budget includes the handshake, HTTP/2 framing and control traffic. -/
def Endpoint.callBefore (endpoint : Endpoint) (deadline : Nat) (service method : String)
    (request : ByteArray) (resolve : AddressResolver := systemResolve) : IO _root_.Grpc.CallResult :=
  let budget := defaultUnaryWireBytes
  endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some budget) (resolve := resolve) fun connection =>
    callUnary connection budget service method endpoint.authority request

/-- Use an existing IPv4 address under the same socket ownership and
deadline policy. -/
def withConnectionBefore [Inhabited α] (address : SocketAddressV4) (deadline : Nat)
    (action : H2.ClientConn → Async α) (maxReceivedWireBytes : Option Nat := none) : IO α :=
  withAddressesBefore #[.v4 address] deadline action maxReceivedWireBytes

/-- Make a checked unary call before the same absolute connection deadline.
The receive budget defaults to 8 MiB including all HTTP/2 traffic. -/
def callBefore (host : String) (address : SocketAddressV4) (deadline : Nat)
    (service method : String) (request : ByteArray)
    (maxReceivedWireBytes : Option Nat := none) : IO _root_.Grpc.CallResult :=
  let budget := maxReceivedWireBytes.getD defaultUnaryWireBytes
  withConnectionBefore address deadline (maxReceivedWireBytes := some budget) fun connection =>
    callUnary connection budget service method host request

open Hydra.Protocol.AuthorityCall (Received received_iff receive? receive_none_iff)

/-- Invoke the handler only with the request that reached the reply phase
on the complete decoded input. A single empty payload is a valid input. -/
def oneRequest (handle : _root_.Grpc.UnaryHandler) : _root_.Grpc.Stream.ClientStreamHandler :=
  fun messages => match receive? messages with
    | some request => handle request.val
    | none => pure (ByteArray.empty, .invalidArgument "expected one request message")

/-- Use the buffered handler to check the whole request at half-close.
The pinned unary dispatcher forwards only the first decoded message. -/
def registerUnary (server : _root_.Grpc.Server) (service method : String)
    (handle : _root_.Grpc.UnaryHandler) : _root_.Grpc.Server :=
  server.registerClientStream service method (oneRequest handle)

/-- Forward a sole message unchanged, including errors and side effects. -/
theorem oneRequest_singleton (handle : _root_.Grpc.UnaryHandler) (bytes : ByteArray) :
    oneRequest handle #[bytes] = handle bytes := by rfl

/-- A cardinality error cannot invoke the application handler. -/
theorem oneRequest_rejected (handle : _root_.Grpc.UnaryHandler) (messages : Array ByteArray)
    (invalid : messages.size ≠ 1) :
    oneRequest handle messages =
      pure (ByteArray.empty, .invalidArgument "expected one request message") := by
  simp [oneRequest, receive?, invalid]

/-- Classify the handler action before it runs. The request branch preserves
the whole application action, including failures after effects. -/
theorem oneRequest_session (handle : _root_.Grpc.UnaryHandler) (messages : Array ByteArray) :
    (∃ q, Received messages q ∧ oneRequest handle messages = handle q) ∨
    ((¬ ∃ q, Received messages q) ∧ oneRequest handle messages =
      pure (ByteArray.empty, .invalidArgument "expected one request message")) := by
  cases h : receive? messages with
  | some q => exact .inl ⟨q.val, q.property, by simp [oneRequest, h]⟩
  | none => exact .inr ⟨(receive_none_iff messages).mp h, by simp [oneRequest, h]⟩

/-- Success preserves the sole input, application reply and both IO boundaries. -/
theorem oneRequest_ok {messages : Array ByteArray} {handle : _root_.Grpc.UnaryHandler}
    {status : _root_.Grpc.Status} {reply : ByteArray} {s t : ST.Internal.Void IO.RealWorld}
    (run : oneRequest handle messages s = .ok (reply, status) t)
    (good : status.code = .ok) :
    ∃ bytes, messages = #[bytes] ∧ handle bytes s = .ok (reply, status) t := by
  rcases oneRequest_session handle messages with ⟨q, received, action⟩ | ⟨_, rejected⟩
  · rw [action] at run
    exact ⟨q, received_iff.mp received, run⟩
  · rw [rejected] at run
    cases run
    cases good

end Hydra.Transport.Grpc
