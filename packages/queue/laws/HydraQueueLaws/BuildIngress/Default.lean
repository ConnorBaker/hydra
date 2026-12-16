import Batteries.Tactic.OpenPrivate
import Grpc.Client
import Grpc.Server
import HydraCompletionApi.Completion
import HydraFoundation.EST
import HydraQueue.BuildIngress
import HydraQueueLaws.BuildIngress.Grpc
import HydraQueueLaws.BuildIngress.Served
import HydraQueueRpc.BuildIngress
import HydraQueueRpc.BuildIngress.Receive
import HydraQueueRpc.BuildIngress.Wire
import HydraTransport.Grpc
import HydraTransport.Grpc.Gzip

/-! The pinned client's default h2c POST advertises response compression.
Trace one scoped call to the listener and read its exact response with Hydra's
unary decoder. No claim is made that a network delivers this response. -/

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Transport.Grpc
open private register submission query encodeReceipt decodeRequest observation
  from HydraQueueRpc.BuildIngress
open private submit_route observe_route from HydraQueueLaws.BuildIngress.Grpc
open private answered Framed.dispatch from HydraQueueLaws.BuildIngress.Served
open private headerAscii findHandler from Grpc.Server

local notation "World" => ST.Internal.Void IO.RealWorld
variable {scope : Scope} {service : Service} {payload body : ByteArray} {a b c : World}

open Grpc.Metadata in
/-- Headers emitted by startUnaryAsync without overrides or extra metadata. -/
def defaultHeaders (authority method : String) : Array Hpack.HeaderField := #[
  methodPost, schemeHttp, ⟨ascii ":authority", ascii authority⟩,
  path "hydra.adhoc.v1.BuildIngress" method, contentTypeGrpc, teTrailers, userAgent,
  grpcAcceptEncoding "identity,gzip,deflate,snappy"]

open Std.Async in
/-- The actual default client passes these headers and ends the request stream. -/
theorem default_start (conn : H2.ClientConn) (method auth : String) (input : ByteArray) :
    Grpc.Client.startUnaryAsync conn "hydra.adhoc.v1.BuildIngress" method auth input = (do
      let body ← liftM (Grpc.Message.encodeIO input .identity)
      let sid ← H2.Client.startRequestAsync conn (defaultHeaders auth method) body true
      return (sid, none) : Async (UInt32 × Option Nat)) := by
  unfold Grpc.Client.startUnaryAsync
  simp only [Array.append_empty]
  rfl

private theorem negotiated :
    Grpc.Compression.negotiate "identity,gzip,deflate,snappy" = .gzip := by
  have parts : "identity,gzip,deflate,snappy".splitOn "," =
      ["identity", "gzip", "deflate", "snappy"] := by
    unfold String.splitOn
    rw [ite_eq_right (by decide)]
    iterate 28
      rw [String.splitOnAux, ite_eq_right (by decide +kernel)]
      first
      | rw [ite_eq_right (by decide +kernel)]
      | rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
    rw [String.splitOnAux, ite_eq_left (by decide +kernel)]
    decide +kernel
  unfold Grpc.Compression.negotiate
  rw [parts]
  rfl

-- The pinned handler reduces the content-type branch to a dependent Boolean match.
private theorem reflect_false {α : Type} {p : Prop} {x : Bool} (eq : x = false)
    (h : x.Reflects p) (l : ¬p → α) (r : p → α) :
    Bool.rec (motive := fun y => y.Reflects p → α) l r x h = l (show false.Reflects p from eq ▸ h) := by
  subst x; rfl

private theorem gzip_dispatch {method route : String} {h : Grpc.Stream.ClientStreamHandler}
    (authority : String) (stream : UInt32) {data input : ByteArray} {s : World}
    (fits : data.size ≤ (register scope service).maxMsgSize + 5)
    (framed : Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray data) true .identity
        Grpc.Message.defaultMaxMsgSize s = .ok (.ok #[input]) a)
    (ran : h #[input] a = .ok (payload, Grpc.Status.ok) b)
    (encoded : Grpc.Message.encodeIO payload .gzip b = .ok (Gzip.frame body) c)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) =
      (":path", route))
    (found : findHandler (register scope service) route = some (.clientStream h)) :
    (Grpc.Server.handlerFor (register scope service) : H2.StreamHandler) stream
        (defaultHeaders authority method) data true false s = .ok (Gzip.response body) c := by
  have ct : headerAscii Grpc.Metadata.contentTypeGrpc =
      ("content-type", "application/grpc+proto") := by decide +kernel
  have auth : ∃ value, headerAscii ⟨Grpc.Metadata.ascii ":authority", Grpc.Metadata.ascii authority⟩ =
      (":authority", value) := by
    refine ⟨(headerAscii ⟨Grpc.Metadata.ascii ":authority", Grpc.Metadata.ascii authority⟩).2, ?_⟩
    unfold headerAscii
    congr 1
    dsimp only
    decide +kernel
  obtain ⟨value, auth⟩ := auth
  have ua : headerAscii Grpc.Metadata.userAgent = ("user-agent", "grpc-lean/1.5.0") := by decide +kernel
  have accept : headerAscii (Grpc.Metadata.grpcAcceptEncoding "identity,gzip,deflate,snappy") =
      ("grpc-accept-encoding", "identity,gzip,deflate,snappy") := by decide +kernel
  have proto : decide (("application/grpc+proto".isEmpty ||
      !("application/grpc+proto" == "application/grpc" ||
        "application/grpc+proto".startsWith "application/grpc+" ||
        "application/grpc+proto".startsWith "application/grpc;")) = true) = false := by decide +kernel
  have post : headerAscii Grpc.Metadata.methodPost = (":method", "POST") := by decide +kernel
  have scheme : headerAscii Grpc.Metadata.schemeHttp = (":scheme", "http") := by decide +kernel
  have te : headerAscii Grpc.Metadata.teTrailers = ("te", "trailers") := by decide +kernel
  conv => lhs; whnf
  simp only [defaultHeaders, List.forIn_toArray, List.forIn_cons, List.forIn_nil,
    path, ct, auth, post, scheme, te, ua, accept]
  conv => lhs; whnf
  rw [reflect_false proto]
  simp only [negotiated, found, ite_eq_right (Nat.not_lt.mpr fits)]
  refine Hydra.EST.bind_ok.mpr ⟨_, _, framed, ?_⟩
  refine Hydra.EST.bind_ok.mpr ⟨#[input], a, rfl, ?_⟩
  refine Hydra.EST.bind_ok.mpr ⟨_, _, ran, ?_⟩
  refine Hydra.EST.bind_ok.mpr ⟨_, _, encoded, ?_⟩
  rfl

variable {data input : ByteArray} {s u v : World} {id : Identity} {limit : Nat}

private theorem gzip_served {method route : String} (authority : String) (stream : UInt32)
    (frame : Framed data input s a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) =
      (":path", route))
    (ran : Ran scope service route #[input] payload Grpc.Status.ok a b)
    (encoded : Grpc.Compression.compressIO .gzip payload b = .ok body c) :
    streamHandler scope service stream (defaultHeaders authority method) data true false s =
      .ok (Gzip.response body) c := by
  obtain ⟨h, found, ok⟩ := ran
  rw [Framed.dispatch scope service stream _ frame]
  have fits : data.size ≤ maxRequestBytes + 5 := frame.size ▸ Nat.add_le_add_right frame.bounded 5
  have cap : data.size ≤ (register scope service).maxMsgSize + 5 :=
    fits.trans (show maxRequestBytes + 5 ≤ Grpc.Message.defaultMaxMsgSize + 5 by decide)
  exact gzip_dispatch authority stream cap frame.decoded ok (Gzip.encoded encoded) path found

/-- The default client offer selects gzip. If this receipt survives the two codec calls,
reading the exact server response through unaryResult recovers the invoked Submit result. -/
theorem submit_default {build : Build} {result : Result} (authority : String) (stream : UInt32)
    (frame : Framed data input s a)
    (parsed : decodeRequest submission input = .ok (id, build))
    (called : Invoked scope service.submit id build result a b)
    (encoded : Grpc.Compression.compressIO .gzip (receipt (echo input) result) b = .ok body c)
    (fits : body.size < 2^32)
    (read : Grpc.Compression.decompressIO .gzip body limit u =
      .ok (.ok (receipt (echo input) result)) v) :
    streamHandler scope service stream (defaultHeaders authority "Submit") data true false s =
        .ok (Gzip.response body) c ∧
      ∃ reply, unaryResult limit (Gzip.asResponse (Gzip.response body)) u = .ok reply v ∧
        acceptReceipt input reply = some result := by
  refine ⟨?_, _, Gzip.received fits read, ?_⟩
  · refine gzip_served (route := "/hydra.adhoc.v1.BuildIngress/Submit")
      authority stream frame (by decide +kernel) ?_ encoded
    exact submit_route.mpr (answered frame.bounded parsed called rfl)
  · rw [acceptReceipt, ite_eq_left (by rfl)]
    exact decodeReceipt_iff.mpr ⟨frame.bounded, rfl⟩

/-- On this paired response, gzip preserves the typed Observe answer under
the explicit codec round trip and the local provider's representation conditions. -/
theorem observe_default {expected : Option Hydra.Completion.Key} {result : Observation}
    (authority : String) (stream : UInt32) (frame : Framed data input s a)
    (parsed : decodeRequest query input = .ok (id, expected))
    (called : Invoked scope service.observe id expected result a b)
    (supported : Observe.Representable result)
    (raw : observation (echo input) result b = .ok payload b)
    (encoded : Grpc.Compression.compressIO .gzip payload b = .ok body c)
    (fits : body.size < 2^32)
    (read : Grpc.Compression.decompressIO .gzip body limit u = .ok (.ok payload) v)
    (bounded : payload.size ≤ limit) (native : limit < 2^64) :
    streamHandler scope service stream (defaultHeaders authority "Observe") data true false s =
        .ok (Gzip.response body) c ∧
      ∃ reply, unaryResult limit (Gzip.asResponse (Gzip.response body)) u = .ok reply v ∧
        reply.status.code = .ok ∧ Observe.decodeAnswer limit input reply.message = some result := by
  refine ⟨?_, _, Gzip.received fits read, rfl,
    Observe.roundtrip supported frame.bounded bounded native raw⟩
  refine gzip_served (route := "/hydra.adhoc.v1.BuildIngress/Observe")
    authority stream frame (by decide +kernel) ?_ encoded
  exact observe_route.mpr (answered frame.bounded parsed called raw)

open private Client.allocate finish from HydraQueueRpc.BuildIngress.Receive

/-- Unfold the owned request at the pinned H2 boundary. Use exactly the
stream allocated by the send on this connection to await the response and
construct the local handle. A new call has its own deadline and socket. -/
theorem Client.owned (client : Client) (deadline : Nat) (method : Method) (input : ByteArray)
    (limit : Nat) :
    client.callBefore deadline method input limit = (do
      if input.size > maxRequestBytes then throw (IO.userError "BuildIngress request too large")
      let address : Std.Net.SocketAddressV4 := ⟨.ofParts 127 0 0 1, client.port⟩
      let budget := limit + 65536
      let checked ← withConnectionBefore address deadline (maxReceivedWireBytes := some budget) fun conn => do
        let incarnation ← Client.allocate client
        let (stream, _) ← (do
          let body ← liftM (Grpc.Message.encodeIO input .identity)
          let sid ← H2.Client.startRequestAsync conn
            (defaultHeaders s!"127.0.0.1:{client.port}" method.name) body true
          return (sid, none) : Std.Async.Async (UInt32 × Option Nat))
        let response ← H2.Client.awaitResponseAsync conn stream (budget + 1)
        finish client ⟨incarnation, stream⟩ method input limit response
      IO.ofExcept checked) := by
  simp only [Client.callBefore, default_start]

/-- Finishing the local call retains the response on its own stream and
the actual unary decoder invocation at these IO boundaries. -/
theorem finish_checked {client : Client} {handle : Handle} {method : Method} {response : H2.Response}
    {got : Received client method input limit}
    (ok : finish client handle method input limit response u = .ok (.ok got) v) :
    got.handle = handle ∧ got.response = response ∧
      ∃ reply, unaryResult limit response u = .ok reply v ∧
        method.outcome limit input reply = some got.outcome := by
  obtain ⟨checked, _, decoder, rest⟩ := Hydra.EST.bind_ok.mp ok
  change @MonadAttach.attach (EST IO.Error IO.RealWorld) _ _ (unaryResult limit response) u = _ at decoder
  simp only [MonadAttach.attach] at decoder
  split at decoder
  · rename_i reply t ran
    cases decoder
    dsimp only at rest
    split at rest <;> cases rest
    exact ⟨rfl, rfl, _, ran, (Option.some_get _).symm⟩
  · cases decoder

variable {client : Client}

/-- A returned service refusal preserves the checked status. The decoder
cannot turn a data-bearing reply into a refusal. -/
theorem Received.refusal {method : Method} {status : Grpc.Status}
    (got : Received client method input limit) (denied : got.outcome = .error status) :
    status.code ≠ .ok ∧ got.response.data.isEmpty = true ∧
      ∃ start stop reply, unaryResult limit got.response start = .ok reply stop ∧
        reply.status = status ∧ reply.message = ByteArray.empty := by
  obtain ⟨start, stop, reply, ran, accepted⟩ := got.checked
  rw [denied] at accepted
  unfold Method.outcome at accepted
  split at accepted
  · cases method.decode limit input reply.message <;> simp_all
  · rename_i bad
    cases accepted
    obtain ⟨code, empty, noMessage⟩ := (unaryResult_session ran).resolve_left
      fun good => bad ((status_ok_iff _).mpr good.1)
    exact ⟨code, empty, start, stop, reply, ran, rfl, noMessage⟩

/-- For an intact default-profile response, the decoded Submit answer
coincides with this invocation, including conflict and rejection. -/
theorem Received.submit {build : Build} {result : Result}
    (got : Received client .submit input limit)
    (frame : Framed data input s a)
    (parsed : decodeRequest submission input = .ok (id, build))
    (called : Invoked scope service.submit id build result a b)
    (encoded : Grpc.Compression.compressIO .gzip (receipt (echo input) result) b = .ok body c)
    (fits : body.size < 2^32)
    (delivered : got.response = Gzip.asResponse (Gzip.response body))
    (read : ∀ start, ∃ stop, Grpc.Compression.decompressIO .gzip body limit start =
      .ok (.ok (receipt (echo input) result)) stop) :
    streamHandler scope service got.handle.stream (defaultHeaders s!"127.0.0.1:{client.port}" "Submit") data true false s =
      .ok (Gzip.response body) c ∧ got.outcome = .ok result := by
  obtain ⟨start, _, reply, decoder, accepted⟩ := got.checked
  obtain ⟨stop, roundtrip⟩ := read start
  obtain ⟨served, actual, checked, receiptOk⟩ :=
    submit_default s!"127.0.0.1:{client.port}" got.handle.stream frame parsed called encoded fits roundtrip
  rw [delivered, checked] at decoder
  cases decoder
  unfold acceptReceipt at receiptOk
  split at receiptOk
  · rename_i good
    simp only [Method.outcome, good, ite_true, Method.decode, receiptOk] at accepted
    exact ⟨served, (Option.some.inj accepted).symm⟩
  · cases receiptOk

/-- The Observe result uses the same retained query on a fresh stream.
A successful comparison says nothing about continuity of the storage history. -/
theorem Received.observe {expected : Option Hydra.Completion.Key} {result : Observation}
    (got : Received client .observe input limit)
    (frame : Framed data input s a)
    (parsed : decodeRequest query input = .ok (id, expected))
    (called : Invoked scope service.observe id expected result a b)
    (supported : Observe.Representable result)
    (raw : observation (echo input) result b = .ok payload b)
    (encoded : Grpc.Compression.compressIO .gzip payload b = .ok body c)
    (fits : body.size < 2^32)
    (delivered : got.response = Gzip.asResponse (Gzip.response body))
    (read : ∀ start, ∃ stop, Grpc.Compression.decompressIO .gzip body limit start = .ok (.ok payload) stop)
    (bounded : payload.size ≤ limit) (native : limit < 2^64) :
    streamHandler scope service got.handle.stream (defaultHeaders s!"127.0.0.1:{client.port}" "Observe") data true false s =
      .ok (Gzip.response body) c ∧ got.outcome = .ok result := by
  obtain ⟨start, _, reply, decoder, accepted⟩ := got.checked
  obtain ⟨stop, roundtrip⟩ := read start
  obtain ⟨served, actual, checked, good, answer⟩ := observe_default s!"127.0.0.1:{client.port}" got.handle.stream
    frame parsed called supported raw encoded fits roundtrip bounded native
  rw [delivered, checked] at decoder
  cases decoder
  simp only [Method.outcome, good, Method.decode, answer] at accepted
  exact ⟨served, (Option.some.inj accepted).symm⟩

end Hydra.Controller.BuildIngress.Native
