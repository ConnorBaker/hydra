import HydraTransport.Grpc.Gzip

/-! One unary request on a fresh h2c connection. Replay uses the pinned
frame decoder, HPACK state machine and flow-control queue. It covers a
single request DATA frame and a reply that fits the initial windows.
It does not relate the partial asynchronous loops to a physical socket. -/

namespace Hydra.Transport.Grpc.Replay

open H2

local instance : DecidableEq Hpack.HeaderField := by
  intro a b
  cases a; cases b
  simp only [Hpack.HeaderField.mk.injEq]
  exact inferInstance

local instance : DecidableEq H2.Response := by
  intro a b
  cases a; cases b
  simp only [H2.Response.mk.injEq]
  exact inferInstance

/-- Arguments at entry to the registered stream callback. -/
structure Request where
  /-- HTTP/2 stream identifier within this connection. -/
  stream : UInt32
  /-- Decoded headers in their received order. -/
  headers : Array Hpack.HeaderField
  /-- Bytes since the last advancing callback. -/
  data : ByteArray
  /-- The peer has finished sending its request. -/
  ended : Bool
  /-- The server has already sent response headers. -/
  sent : Bool
  deriving DecidableEq

/-- One accepted connection, with the callback result recorded before
the transport can discard or replace it. Supply a faithful recording. -/
structure Capture where
  /-- Independent accept occurrence within the recorder's lifetime. -/
  peer : Nat
  /-- All socket reads concatenated in order, including the preface. -/
  reads : ByteArray
  /-- Actual arguments to the single callback. -/
  request : Request
  /-- Actual return before framing. -/
  reply : StreamResponse
  /-- Bytes of completed socket writes, concatenated in order. -/
  writes : ByteArray

private def encode (frames : Array Frame) : ByteArray :=
  frames.foldl (fun acc f => acc ++ f.encode) .empty

private def decode (bytes : ByteArray) (initial : ConnState) : Option (Array Frame) := do
  let (frames, consumed) ← (decodeFrames (Bytes.Slice.ofByteArray bytes)
    initial.ourSettings.maxFrameSize.toNat).toOption
  guard (consumed == bytes.size)
  return frames

private def clientSettings : Frame :=
  let cfg := (ConnState.create (isServer := false)).ourSettings
  Frame.settings #[(.initialWindowSize, cfg.initialWindowSize), (.maxFrameSize, cfg.maxFrameSize)]

private def serverSettings : Frame :=
  let cfg := ConnState.create.ourSettings
  Frame.settings #[(.initialWindowSize, cfg.initialWindowSize),
    (.maxConcurrentStreams, cfg.maxConcurrentStreams), (.maxFrameSize, cfg.maxFrameSize),
    (.maxHeaderListSize, cfg.maxHeaderListSize)]

/-- Parse the accepted socket's complete request and compute all server
writes for the supplied terminal response, including settings and ACK. -/
def server (reads : ByteArray) (reply : StreamResponse) : Option (Request × ByteArray) := do
  guard (reads.extract 0 clientPreface.size == clientPreface)
  let initial := ConnState.create
  let frames ← decode (reads.extract clientPreface.size reads.size) initial
  let [settings, ack, head, body] := frames.toList | none
  guard (settings.encode == clientSettings.encode && ack.encode == Frame.settingsAck.encode &&
    head.type == .headers && head.streamId == 1 && !Flags.has head.flags Flags.endStream &&
    body.type == .data && body.streamId == 1 && Flags.has body.flags Flags.endStream)
  let mut st := initial
  let mut out := #[serverSettings]
  for f in frames do
    let (updated, sent) ← (handleFrame st f).toOption
    guard (!updated.wentAway)
    st := updated
    out := out ++ sent
  let some stream := st.getStream 1 | none
  guard (stream.endHeaders && stream.state != .closed && !stream.handlerFinished &&
    stream.endStreamRemote && !stream.responseHeadersSent && stream.rstErrorCode.isNone)
  let request : Request := ⟨stream.id, stream.requestHeaders,
    stream.dataBuf.extract stream.dataConsumed stream.dataBuf.size,
    stream.endStreamRemote, stream.responseHeadersSent⟩
  guard (reply.finished && !reply.headers.isEmpty)
  out := out ++ responseHeaderFrames stream.id reply.headers reply.body.isEmpty
    reply.trailers.isEmpty stream.responseHeadersSent reply.finished
  if !reply.body.isEmpty || !reply.trailers.isEmpty then
    let active := { stream with
      dataConsumed := stream.dataBuf.size, responseHeadersSent := true,
      handlerFinished := true, headersBuf := .empty, dataBuf := .empty, trailersBuf := .empty }
    let (queued, more) := queueSend (st.upsertStream active) stream.id reply.body reply.trailers true
    let some drained := queued.getStream stream.id | none
    guard (drained.endStreamLocal && drained.pendingSend.isEmpty && drained.pendingTrailers.isEmpty)
    out := out ++ more
  return (request, encode out)

/-- Replay server writes on a fresh client stream. Require the final
response to be ready without a reset or trailing partial frame. -/
def client (writes : ByteArray) : Option H2.Response := do
  let initial := ConnState.create (isServer := false)
  let frames ← decode writes initial
  let settings :: ack :: rest := frames.toList | none
  guard (settings.encode == serverSettings.encode && ack.encode == Frame.settingsAck.encode)
  let (st, _) ← (handleFrame initial settings).toOption
  let stream := { Stream.create 1 st.peerSettings.initialWindowSize st.ourSettings.initialWindowSize
    with state := .open }
  let mut st := { st.upsertStream stream with nextClientStreamId := 3 }
  for f in ack :: rest do
    let (next, _) ← (handleFrame st f).toOption
    guard (!next.wentAway)
    st := next
  let some s := st.getStream 1 | none
  guard (s.rstErrorCode.isNone && s.endStreamRemote && s.endHeaders &&
    (s.endTrailers || s.trailersBuf.isEmpty))
  return ⟨s.requestHeaders, s.decodedTrailers, s.dataBuf, none⟩

/-- Compare independently assigned socket identity, decoded request,
completed writes and the caller's complete HTTP/2 observation. -/
def check (peer : Nat) (c : Capture) (wire : H2.Response) : Bool :=
  let received := client c.writes
  decide (c.peer = peer ∧ server c.reads c.reply = some (c.request, c.writes) ∧
    received = some (Gzip.asResponse c.reply) ∧ received = some wire)

/-- An accepted recording gives both directions of frame replay and
an intact response, including trailers and compressed payload. -/
theorem checked {peer c wire} (ok : check peer c wire) :
    c.peer = peer ∧ server c.reads c.reply = some (c.request, c.writes) ∧
    client c.writes = some wire ∧ wire = Gzip.asResponse c.reply := by
  obtain ⟨same, request, sent, got⟩ := of_decide_eq_true ok
  exact ⟨same, request, got, Option.some.inj (got.symm.trans sent)⟩

end Hydra.Transport.Grpc.Replay
