module

public import HydraProtocolApi.AuthorityCall.Unary
public import HydraProtocolApi.RequestReply
import HydraFoundation.Distinct
public import Grpc.Client
public import Grpc.Server
public import Std.Async
public import Std.Http.Data.URI.Basic

/-! Shared deadline and socket ownership for native h2c unary calls. -/

public section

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
  let unique := addresses.distinctBy fun
    | .v4 address => (0, address.octets.toList.map UInt8.toNat)
    | .v6 address => (1, address.segments.toList.map UInt16.toNat)
  return unique.map fun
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

def headerValues (headers : Array Hpack.HeaderField) (name : String) : Array ByteArray :=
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
  let media := (content.takeWhile (· != ';')).trimAscii
  unless media.eqIgnoreAsciiCase "application/grpc".toSlice ||
      media.eqIgnoreAsciiCase "application/grpc+proto".toSlice do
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

private def before [Inhabited α] (deadline : Nat) (action : Async α) : Async α := do
  let remaining := deadline - (← IO.monoMsNow)
  if remaining == 0 then throw deadlineExpired
  let timer ← Sleep.mk (.ofNat remaining)
  let result ← try
    Async.race action (do
      timer.wait
      throw deadlineExpired)
  finally
    timer.stop
  if deadline ≤ (← IO.monoMsNow) then throw deadlineExpired
  return result

private def withAddressesBefore [Inhabited α] (addresses : Array SocketAddress) (deadline : Nat)
    (action : SocketAddress → H2.ClientConn → Async α) (maxReceivedWireBytes : Option Nat) : Async α := do
  let mut failure := IO.userError "the endpoint resolver returned no addresses"
  for address in addresses do
    if deadline ≤ (← IO.monoMsNow) then throw deadlineExpired
    let socket ← TCP.Socket.Client.mk
    try
      let connected ← try
        before deadline (socket.connect address)
        pure true
      catch cause =>
        failure := cause
        pure false
      if connected then
        return ← before deadline do
          preferNoDelay socket
          let transport := H2.tcpTransportAsync socket
          let transport ← match maxReceivedWireBytes with
            | none => pure transport
            | some limit => limitReceive transport limit
          let connection ← H2.Client.connectTransportAsync transport
          action address connection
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
  (do
    let addresses ← before deadline (resolve endpoint.host endpoint.port)
    withAddressesBefore addresses deadline (fun _ connection => action connection) maxReceivedWireBytes : Async α).block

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

/-- Send one unary request on an owned channel, verify the allocated stream
against `expected`, and await its complete HTTP/2 response in one async task. -/
def UnaryChannel.exchangeAsync (channel : UnaryChannel) (service method : String)
    (request : ByteArray) (expected : UInt32) : Async H2.Response := do
  let (stream, timeout) ← startUnary channel.connection service method channel.authority request
  -- The send has already run. Discard a crossed channel without retrying.
  unless stream = expected do
    throw (IO.userError "unexpected HTTP/2 stream allocation")
  H2.Client.awaitUnaryAsync channel.connection stream timeout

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
  let response ← (channel.exchangeAsync service method request expected).block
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
  (withAddressesBefore #[.v4 address] deadline (fun _ connection => action connection) maxReceivedWireBytes).block

/-- Make a checked unary call before the same absolute connection deadline.
The receive budget defaults to 8 MiB including all HTTP/2 traffic. -/
def callBefore (host : String) (address : SocketAddressV4) (deadline : Nat)
    (service method : String) (request : ByteArray)
    (maxReceivedWireBytes : Option Nat := none) : IO _root_.Grpc.CallResult :=
  let budget := maxReceivedWireBytes.getD defaultUnaryWireBytes
  withConnectionBefore address deadline (maxReceivedWireBytes := some budget) fun connection =>
    callUnary connection budget service method host request

/-- Evidence retained through the async deadline race. The response and
decoder worlds are erased. This concerns framing, independently of which
handler invocation supplied the bytes. -/
@[expose] def Framed (limit : Nat) (result : _root_.Grpc.CallResult) : Prop :=
  ∃ response before after, unaryResult limit response before = .ok result after

/-- Wire-level specification for a bounded unary gRPC method. -/
structure UnaryEndpoint where
  service : String
  method : String
  label : String := "unary"
  maxReplyBytes : Nat := _root_.Grpc.Message.defaultMaxMsgSize
  maxReceivedWireBytes : Nat := defaultUnaryWireBytes

/-- Send one unary request on an owned connection to `endpoint` before `deadline`
and return its checked single reply payload. -/
def UnaryEndpoint.callBodyBefore (spec : UnaryEndpoint) (endpoint : Endpoint) (deadline : Nat)
    (request : ByteArray) (resolve : AddressResolver := systemResolve) : IO ByteArray :=
  endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some spec.maxReceivedWireBytes)
      (resolve := resolve) fun connection => do
    let response ← boundedUnaryResponse connection spec.maxReceivedWireBytes
      spec.service spec.method endpoint.authority request
    unaryBody spec.label spec.maxReplyBytes response

private def unaryResponse (limit : Nat) (response : H2.Response) :
    IO (Except String { result : _root_.Grpc.CallResult // Framed limit result }) := do
  match ← (MonadAttach.attach (unaryResult limit response)).toBaseIO with
  | .error cause => return .error cause.toString
  | .ok result => return .ok ⟨result.val, response, result.property⟩

private def checkedUnary (spec : UnaryEndpoint) (authority : String) (request : ByteArray)
    (connection : H2.ClientConn) :
    Async (Except String { result : _root_.Grpc.CallResult // Framed spec.maxReplyBytes result }) := do
  let response ← boundedUnaryResponse connection spec.maxReceivedWireBytes
    spec.service spec.method authority request
  unaryResponse spec.maxReplyBytes response

/-- Send one unary request on an owned connection to `endpoint` before `deadline`,
verifying response framing and preserving `Framed` evidence across the race. -/
def UnaryEndpoint.callCheckedBefore (spec : UnaryEndpoint) (endpoint : Endpoint) (deadline : Nat)
    (request : ByteArray) (authority : String := endpoint.authority)
    (resolve : AddressResolver := systemResolve) : IO (Except String _root_.Grpc.CallResult) := do
  let checked ← endpoint.withConnectionBefore deadline
    (maxReceivedWireBytes := some spec.maxReceivedWireBytes) (resolve := resolve)
    (checkedUnary spec authority request)
  return checked.map Subtype.val

/-- Send one unary request on an owned connection to an already-resolved IPv4 address,
verifying response framing and preserving `Framed` evidence across the race. -/
def UnaryEndpoint.callCheckedAddressBefore (spec : UnaryEndpoint) (host : String)
    (address : SocketAddressV4) (deadline : Nat) (request : ByteArray) :
    IO (Except String _root_.Grpc.CallResult) := do
  let checked ← withConnectionBefore address deadline
    (maxReceivedWireBytes := some spec.maxReceivedWireBytes)
    (checkedUnary spec host request)
  return checked.map Subtype.val

/-- Resolve `endpoint` once, connect with TCP-connect fallback, send one unary
request, and return both the connected `SocketAddress` and the checked result
so stateful multi-RPC sessions can pin subsequent calls to the same peer. -/
def UnaryEndpoint.callCheckedSelectingBefore (spec : UnaryEndpoint) (endpoint : Endpoint)
    (deadline : Nat) (request : ByteArray) (authority : String := endpoint.authority)
    (resolve : AddressResolver := systemResolve) :
    IO (Except String (SocketAddress × _root_.Grpc.CallResult)) := do
  if endpoint.host.isEmpty || endpoint.host.contains '\x00' || endpoint.port == 0 then
    throw (IO.userError "expected a gRPC host and nonzero port")
  (do
    let addresses ← before deadline (resolve endpoint.host endpoint.port)
    let (addr, checked) ← withAddressesBefore addresses deadline
      (fun addr connection => do
        return (addr, ← checkedUnary spec authority request connection))
      (maxReceivedWireBytes := some spec.maxReceivedWireBytes)
    return checked.map fun r => (addr, r.val) : Async _).block

/-- Send one unary request on an owned connection to an already-selected
`SocketAddress` without invoking DNS resolution. -/
def UnaryEndpoint.callCheckedSocketBefore (spec : UnaryEndpoint) (authority : String)
    (address : SocketAddress) (deadline : Nat) (request : ByteArray) :
    IO (Except String _root_.Grpc.CallResult) := do
  let checked ← (withAddressesBefore #[address] deadline
    (fun _ connection => checkedUnary spec authority request connection)
    (maxReceivedWireBytes := some spec.maxReceivedWireBytes)).block
  return checked.map Subtype.val

/-- Canonical 4-constructor error classification for unary gRPC client calls. -/
inductive CallError where
  /-- Local request validation failed before sending a gRPC call. -/
  | invalidRequest (message : String)
  /-- Socket, HTTP/2, or deadline transport error during the RPC. -/
  | transport (cause : IO.Error)
  /-- Non-OK gRPC status returned by the peer. -/
  | status (status : _root_.Grpc.Status)
  /-- Framing, header/trailer, echo, or protobuf reply validation failed. -/
  | invalidReply (message : String)

/-- Render a human-readable diagnostic for a `CallError`. -/
def CallError.message : CallError → String
  | .invalidRequest message => message
  | .transport cause => cause.toString
  | .status errStatus => s!"gRPC status {errStatus.code.toUInt32}: {errStatus.message}"
  | .invalidReply message => message

/-- Map a non-transport `CallError` to the pure request/reply failure cause.
Transport errors represent a cut (no failure observation of the call). -/
def CallError.toFailure? : CallError → Option Hydra.Protocol.RequestReply.Failure
  | .invalidRequest _ => some .invalidRequest
  | .transport _ => none
  | .status _ => some .rejected
  | .invalidReply _ => some .invalidReply

/-- Execute a checked unary call action and classify transport errors,
non-OK gRPC statuses, and framing or payload decoding failures using `CallError`. -/
def receiveChecked {α : Type}
    (call : IO (Except String _root_.Grpc.CallResult))
    (decode : ByteArray → Except String α) : IO (Except CallError α) := do
  match ← call.toBaseIO with
  | .error cause => return .error (.transport cause)
  | .ok (.error cause) => return .error (.invalidReply cause)
  | .ok (.ok result) =>
    unless result.status.code == .ok do return .error (.status result.status)
    return (decode result.message).mapError .invalidReply

/-- Classified error returned by a checked unary gRPC client call. -/
inductive UnaryError where
  /-- Transport, socket, or deadline failure before a checked reply was obtained. -/
  | transport (message : String)
  /-- Peer returned a non-OK gRPC status. -/
  | rpc (status : _root_.Grpc.Status)
  /-- Reply framing, header/trailer validation, or protobuf decoding failed. -/
  | invalidReply (message : String)

/-- Render a `UnaryError` for debugging diagnostics. -/
instance : Repr UnaryError where
  reprPrec err _ := match err with
    | .transport message => f!"Hydra.Transport.Grpc.UnaryError.transport {repr message}"
    | .rpc status => f!"Hydra.Transport.Grpc.UnaryError.rpc ⟨{status.code.toUInt32}, {repr status.message}⟩"
    | .invalidReply message => f!"Hydra.Transport.Grpc.UnaryError.invalidReply {repr message}"

/-- Render a human-readable diagnostic for a unary gRPC error. -/
def UnaryError.toString : UnaryError → String
  | .transport message => message
  | .rpc status => s!"gRPC status {status.code.toUInt32}: {status.message}"
  | .invalidReply message => message

/-- Project a checked `CallResult` or framing error through `decode`.
Non-OK gRPC statuses become `.rpc`, and framing or decoding failures become `.invalidReply`. -/
@[expose] def projectChecked {α : Type} (decode : ByteArray → Except String α) :
    Except String _root_.Grpc.CallResult → Except UnaryError α
  | .error cause => .error (.invalidReply cause)
  | .ok result =>
    if result.status.code == .ok then
      (decode result.message).mapError .invalidReply
    else
      .error (.rpc result.status)

/-- Execute a checked unary call action and classify transport errors,
non-OK gRPC statuses, and framing or payload decoding failures. -/
def UnaryEndpoint.receiveChecked {α : Type}
    (call : IO (Except String _root_.Grpc.CallResult))
    (decode : ByteArray → Except String α) : IO (Except UnaryError α) := do
  match ← call.toBaseIO with
  | .error cause => return .error (.transport cause.toString)
  | .ok checked => return projectChecked decode checked

/-- Send one unary request on an owned connection to `endpoint` before `deadline`,
verify response framing, and decode the reply payload. -/
def UnaryEndpoint.receiveCheckedBefore {α : Type} (spec : UnaryEndpoint)
    (endpoint : Endpoint) (deadline : Nat) (request : ByteArray)
    (decode : ByteArray → Except String α)
    (authority : String := endpoint.authority)
    (resolve : AddressResolver := systemResolve) : IO (Except UnaryError α) :=
  UnaryEndpoint.receiveChecked
    (spec.callCheckedBefore endpoint deadline request authority resolve) decode

/-- Send one unary request on an owned connection to an already-resolved IPv4 address
before `deadline`, verify response framing, and decode the reply payload. -/
def UnaryEndpoint.receiveCheckedAddressBefore {α : Type} (spec : UnaryEndpoint)
    (host : String) (address : SocketAddressV4) (deadline : Nat) (request : ByteArray)
    (decode : ByteArray → Except String α) : IO (Except UnaryError α) :=
  UnaryEndpoint.receiveChecked
    (spec.callCheckedAddressBefore host address deadline request) decode

/-- Serve a unary gRPC server over cleartext HTTP/2 with an encoded request
size limit enforced before peer half-close. -/
def serveUnaryH2c (host : String) (port : UInt16) (maxRequestBytes : Nat)
    (server : _root_.Grpc.Server) : IO Unit :=
  listenH2c { host, port } (limitUnaryRequest maxRequestBytes server.handlerFor)

/-- Wrap a stream handler with `limitUnaryRequest` and reject any ended request
(optionally restricted by `whenPath` on the `:path` header) that is not exactly
one gRPC length-prefixed frame before invoking `handle`. When `allowCompressed`
is `false` (the default), the compression flag must be `0`; when `true`, flags
`0` and `1` are accepted. -/
def serveSingleFrame (maxRequestBytes : Nat) (errorMessage : String)
    (handle : H2.StreamHandler) (allowCompressed : Bool := false)
    (whenPath : Option (String → Bool) := none) : H2.StreamHandler :=
  limitUnaryRequest maxRequestBytes fun stream headers data ended sent => do
    let matchesPath := match whenPath with
      | none => true
      | some pred => headers.any fun header =>
        header.name == _root_.Grpc.Metadata.ascii ":path" &&
          (String.fromUTF8? header.value).any pred
    if ended && matchesPath then
      let frame := Bytes.Slice.ofByteArray data
      let validFlag := fun flag : UInt8 => if allowCompressed then flag ≤ 1 else flag == 0
      unless data.size ≥ 5 && validFlag (frame.get! 0) &&
          (Bytes.BE.readU32 frame 1).any (fun size => size.toNat + 5 == data.size) do
        let status := _root_.Grpc.Status.invalidArgument errorMessage
        return { headers := _root_.Grpc.Metadata.trailersOnly status }
    handle stream headers data ended sent

open Hydra.Protocol.AuthorityCall (receiveOne?)

/-- Invoke the handler only with the request that reached the reply phase
on the complete decoded input. A single empty payload is a valid input. -/
def oneRequest (handle : _root_.Grpc.UnaryHandler) : _root_.Grpc.Stream.ClientStreamHandler :=
  fun messages => match receiveOne? messages with
    | some request => handle request.val
    | none => pure (ByteArray.empty, .invalidArgument "expected one request message")

/-- Use the buffered handler to check the whole request at half-close.
The pinned unary dispatcher forwards only the first decoded message. -/
def registerUnary (server : _root_.Grpc.Server) (service method : String)
    (handle : _root_.Grpc.UnaryHandler) : _root_.Grpc.Server :=
  server.registerClientStream service method (oneRequest handle)

/-- Specification of a typed unary gRPC handler: decode request bytes, execute
an authority action returning either a refusal status or a typed reply, and
encode the reply bytes, with optional raw request and encoded reply byte bounds. -/
structure UnaryHandlerSpec (Req Resp : Type) where
  /-- Decode raw request bytes into a typed request. -/
  decode : ByteArray → Except String Req
  /-- Execute the decoded request, returning a refusal status or a typed reply. -/
  action : Req → IO (Except _root_.Grpc.Status Resp)
  /-- Encode a typed reply into response bytes. -/
  encode : Resp → ByteArray
  /-- Optional maximum accepted decoded request payload size in bytes. -/
  maxRequestBytes : Option Nat := none
  /-- Optional maximum accepted encoded reply payload size in bytes. -/
  maxReplyBytes : Option Nat := none

/-- Build a `_root_.Grpc.UnaryHandler` from a `UnaryHandlerSpec`.
Oversized requests or replies return `RESOURCE_EXHAUSTED` when bounds are set.
Request decode failures return `INVALID_ARGUMENT`, uncaught IO errors
return `UNAVAILABLE`, `.error` statuses with code `.ok` are sanitized to
`INTERNAL`, and successful replies return `.ok`. -/
@[expose] def UnaryHandlerSpec.handler {Req Resp : Type}
    (spec : UnaryHandlerSpec Req Resp) : _root_.Grpc.UnaryHandler := fun bytes => do
  if let some limit := spec.maxRequestBytes then
    if bytes.size > limit then
      return (ByteArray.empty, .resourceExhausted "unary request exceeds its size limit")
  match spec.decode bytes with
  | .error msg => return (ByteArray.empty, .invalidArgument msg)
  | .ok req =>
    match ← (spec.action req).toBaseIO with
    | .error _ => return (ByteArray.empty, .unavailable "unary handler operation failed")
    | .ok (.error status) =>
      if status.code == .ok then
        return (ByteArray.empty, .internal "handler returned OK as an error")
      return (ByteArray.empty, status)
    | .ok (.ok resp) =>
      let payload := spec.encode resp
      if let some limit := spec.maxReplyBytes then
        if payload.size > limit then
          return (ByteArray.empty, .resourceExhausted "unary reply exceeds its size limit")
      return (payload, .ok)

/-- Specification for a canonical challenge-echo unary RPC: every outgoing
request attaches a fresh 32-byte random nonce and verifies the echoed reply
against the exact sent request bytes. -/
structure ChallengeEchoSpec (α : Type) where
  /-- Wire-level endpoint metadata and size limits. -/
  endpoint : UnaryEndpoint
  /-- Maximum accepted encoded request payload size in bytes. -/
  maxRequestBytes : Nat
  /-- Encode the command together with a fresh 32-byte challenge nonce. -/
  encodeRequest : ByteArray → ByteArray
  /-- Pure check that the outgoing request fits domain and size invariants. -/
  validRequest : ByteArray → Bool := fun bytes => bytes.size ≤ maxRequestBytes
  /-- Verify the echoed reply against the exact outgoing request bytes. -/
  decodeReply : ByteArray → ByteArray → Except String α

/-- Send a fresh 32-byte challenge-echo unary RPC within `deadline` (defaulting
to `endpoint.deadline`) and decode/verify the echoed reply. -/
def ChallengeEchoSpec.call {α : Type} (spec : ChallengeEchoSpec α)
    (endpoint : Endpoint) (deadline? : Option Nat := none)
    (resolve : AddressResolver := systemResolve) : IO α := do
  let nonce ← IO.getRandomBytes 32
  let request := spec.encodeRequest nonce
  unless nonce.size == 32 && request.size ≤ spec.maxRequestBytes && spec.validRequest request do
    throw (IO.userError s!"invalid {spec.endpoint.label} request")
  let deadline ← match deadline? with
    | some d => pure d
    | none => endpoint.deadline
  let bytes ← spec.endpoint.callBodyBefore endpoint deadline request resolve
  IO.ofExcept (spec.decodeReply request bytes)

/-- Wrap a unary handler with `serveSingleFrame` on a fresh server capped at
`maxRequestBytes`. -/
def serveSingleFrameUnary (service method : String) (maxRequestBytes : Nat)
    (errorMessage : String) (run : _root_.Grpc.UnaryHandler) : H2.StreamHandler :=
  let server := registerUnary { _root_.Grpc.Server.empty with maxMsgSize := maxRequestBytes }
    service method run
  serveSingleFrame maxRequestBytes errorMessage server.handlerFor

end Hydra.Transport.Grpc
