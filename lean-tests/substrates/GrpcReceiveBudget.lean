import HydraTransport.Grpc
import HydraTestSupport.Assertions
import HydraTestSupport.Net

open Std.Async Std.Net
open Hydra.Transport.Grpc
open Hydra.TestSupport (require withLoopbackListener)

private def checkCompletedRequestBody : IO Unit := do
  let stream : H2.Stream := { H2.Stream.create 1 65535 65535 with
    state := .halfClosedLocal
    handlerFinished := true
    endStreamLocal := true
    contentLength := some 200 }
  let initial := (H2.ConnState.create).upsertStream stream
  let fragment := ByteArray.mk (Array.replicate 64 32)
  let (next, _) ← IO.ofExcept (H2.handleFrame initial (H2.Frame.data 1 fragment false))
  let some partialStream := next.getStream 1 | throw (IO.userError "missing open receive state")
  require (partialStream.dataBuf.isEmpty && partialStream.state == .halfClosedLocal &&
      next.recvConnWindow == 65471 && partialStream.recvWindow == 65471)
    "discarded body bytes changed receive credit or stayed buffered"
  let (finished, _) ← IO.ofExcept (H2.handleFrame next (H2.Frame.data 1 fragment true))
  let some finalStream := finished.getStream 1 | throw (IO.userError "missing closed receive state")
  require (finalStream.dataBuf.isEmpty && finalStream.state == .closed &&
      finished.recvConnWindow == 65407 && finalStream.recvWindow == 65407)
    "the discarded body did not close the exhausted request"

private def service := "hydra.transport.fixture"

private def headers (method : String) : Array Hpack.HeaderField :=
  #[Grpc.Metadata.methodPost, Grpc.Metadata.schemeHttp,
    ⟨":authority".toUTF8, "localhost".toUTF8⟩, Grpc.Metadata.path service method,
    Grpc.Metadata.contentTypeGrpc, Grpc.Metadata.teTrailers]

-- The packaged fixture supplies gzip on PATH. This payload uses dynamic
-- Huffman codes and cannot be decoded by the stored-block fallback.
private def checkReplyEncodings : IO Unit := do
  let payload := ByteArray.mk (Array.replicate 4096 32)
  let response : H2.Response := {
    headers := Grpc.Metadata.http200
    trailers := Grpc.Metadata.statusHeaders .ok
    data := Grpc.Message.encodeId payload }
  let withEncoding := fun name => response.headers.push (Grpc.Metadata.grpcEncoding name)
  let compressed ← Grpc.Message.encodeIO payload .gzip
  unless compressed.size > 15 && compressed[0]! == 1 && compressed[15]! &&& 6 == 4 do
    throw (IO.userError "expected a dynamic-Huffman gzip frame")
  for reply in [response, { response with headers := withEncoding "identity" },
      { response with headers := withEncoding "gzip", data := compressed }] do
    let accepted ← unaryResult payload.size reply
    unless accepted.status.code == .ok && accepted.message == payload do
      throw (IO.userError "unary decoder changed the reply")
  -- Even an uncompressed frame must not bypass an unoffered encoding.
  for name in ["deflate", "snappy"] do
    let reply := { response with headers := withEncoding name }
    let .error cause ← (unaryResult payload.size reply).toBaseIO
      | throw (IO.userError s!"accepted an unoffered {name} response")
    unless cause.toString.contains "unsupported unary response encoding" do throw cause

private def checkWireReceive : IO Unit :=
  withLoopbackListener 4 fun listener port => do
    let endpoint : SocketAddressV4 := ⟨IPv4Addr.ofParts 127 0 0 1, port⟩
    let calls ← IO.mkRef (0 : Nat)
    let largeReply := ByteArray.mk (Array.replicate 4096 32)

    let server := registerUnary Grpc.Server.empty service "Echo" fun bytes => do
      calls.modify (· + 1)
      return (bytes, .ok)
    let server := registerUnary server service "LargeReply" fun _ => pure (largeReply, .ok)
    let server := server.registerServerStream service "Stream" fun bytes =>
      pure (#[bytes, "second".toUTF8], .ok)
    -- Keep the reply at its original wire size regardless of installed codecs.
    let identityOnly : H2.StreamHandler := fun stream fields =>
      server.handlerFor none false stream (fields.filter (·.name != "grpc-accept-encoding".toUTF8))
    let peer ← IO.asTask (prio := .dedicated) (do
      for index in [:3] do
        let socket ← listener.accept
        try
          (try
            H2.serveTransportAsync (H2.tcpTransportAsync socket) (limitUnaryRequest 32 identityOnly)
          catch
          | cause@(.resourceVanished ..) =>
            unless index == 2 do throw cause
          | cause => throw cause)
        finally
          socket.close : Async Unit).block

    let deadline := (← IO.monoMsNow) + 5000
    withConnectionBefore endpoint deadline (maxReceivedWireBytes := some 4096) fun connection => do
      let body ← Grpc.Message.encodeIO (ByteArray.mk (Array.replicate 64 32))
      let stream ← H2.Client.startRequestAsync connection (headers "Echo") (body.extract 0 5) false
      let refused ← H2.Client.awaitUnaryAsync connection stream (some 1000)
      let status := Grpc.Client.statusFromHeaders refused.headers refused.trailers
      unless status.code == .resourceExhausted && (← calls.get) == 0 do
        throw (IO.userError "the length prefix did not refuse the request before peer half-close")
      H2.sendFramesAsync connection.transport #[H2.Frame.data stream (body.extract 5 body.size) true]
      let exact := ByteArray.mk (Array.replicate 32 32)
      let echoed ← Grpc.Client.unaryCallAsync connection service "Echo" "localhost" exact
      unless echoed.status.code == .ok && echoed.message == exact && (← calls.get) == 1 do
        throw (IO.userError "the same connection did not accept an exact-limit unary request")

      -- A missing message and two complete messages both fail without an effect.
      let request ← Grpc.Message.encodeIO "first".toUTF8
      let absent ← H2.Client.unaryAsync connection (headers "Echo") ByteArray.empty
      let split ← H2.Client.startRequestAsync connection (headers "Echo") request false
      H2.sendFramesAsync connection.transport #[H2.Frame.data split request true]
      let repeated ← H2.Client.awaitUnaryAsync connection split (some 1000)
      for refused in #[absent, repeated] do
        let status := Grpc.Client.statusFromHeaders refused.headers refused.trailers
        unless status.code == .invalidArgument && (← calls.get) == 1 do
          throw (IO.userError "invalid unary message count reached the handler")
      let empty ← Grpc.Client.unaryCallAsync connection service "Echo" "localhost" ByteArray.empty
      unless empty.status.code == .ok && empty.message.isEmpty && (← calls.get) == 2 do
        throw (IO.userError "one empty protobuf message did not invoke the handler once")

      let response ← H2.Client.unaryAsync connection (headers "Stream") request
      let values ← IO.ofExcept (← Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray response.data))
      let status := Grpc.Client.statusFromHeaders response.headers response.trailers
      unless status.code == .ok && values == #["first".toUTF8, "second".toUTF8] do
        throw (IO.userError "the connection no longer accepted an ordinary streaming response")

    -- Even this 4 KiB reply takes more than the pinned client's 200 reads
    -- when the transport returns at most sixteen bytes at a time.
    let deadline := (← IO.monoMsNow) + 5000
    let budget := 8192
    withConnectionBefore endpoint deadline (maxReceivedWireBytes := some budget) fun connection => do
      let reads ← IO.mkRef (0 : Nat)
      let transport := { connection.transport with recv? := fun wanted => do
        let bytes ← connection.transport.recv? (min 16 wanted)
        if bytes.isSome then reads.modify (· + 1)
        return bytes }
      let response ← boundedUnaryResponse { connection with transport } budget service
        "LargeReply" "localhost" ByteArray.empty
      let bytes ← unaryBody "fragmented reply" 4096 response
      unless (← reads.get) > 200 && bytes == largeReply do
        throw (IO.userError "fragmented unary response lost bytes or did not cross the read limit")

    let deadline := (← IO.monoMsNow) + 5000
    let cut ← (withConnectionBefore endpoint deadline (maxReceivedWireBytes := some 1024)
      fun connection =>
        boundedUnaryResponse connection 1024 service "LargeReply" "localhost" ByteArray.empty).toBaseIO
    let .error reason := cut | throw (IO.userError "the client exceeded its configured HTTP/2 receive budget")
    unless reason.toString.contains "HTTP/2 receive budget exceeded" do throw reason
    IO.ofExcept (← IO.wait peer)

-- The first client has to be served before we connect the second. Both
-- handlers stay live until the caller exits, including its exceptional path.
private def checkConcurrentPeers : IO Unit := do
  let reject := Hydra.TestSupport.rejectWith
  let peers := Hydra.TestSupport.withLoopbackPeers
  peers (fun _ => throw (IO.userError "no client")) (fun _ => pure ())
  let first ← IO.Promise.new
  let both ← IO.Promise.new
  let stop ← IO.Promise.new
  let handle := fun (_ : TCP.Socket.Client) => show Async Unit from do
    if ← first.isResolved then
      both.resolve ()
      Async.ofTask stop.result!
      throw (IO.userError "second peer failure")
    else
      first.resolve ()
      Async.ofTask stop.result!
      throw (IO.userError "first peer failure")
  let exercise := fun port => do
    let address := SocketAddress.v4 ⟨IPv4Addr.ofParts 127 0 0 1, port⟩
    let a ← TCP.Socket.Client.mk
    let b ← TCP.Socket.Client.mk
    try
      (a.connect address).block
      IO.wait first.result!
      (b.connect address).block
      IO.wait both.result!
      throw (IO.userError "caller failure")
    finally
      a.close
      b.close
      stop.resolve ()
  reject (peers handle exercise) (fun err =>
    ["caller failure", "first peer failure", "second peer failure"].all (fun msg => err.toString.contains msg))
    "concurrent peer cleanup"

def main : IO Unit := do
  checkConcurrentPeers
  checkCompletedRequestBody
  checkReplyEncodings
  checkWireReceive
