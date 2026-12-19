module

public import Grpc.Client
import all Grpc.Client
import all Grpc.Compression
import all Grpc.Metadata
import all Grpc.Server
import HydraCompletionApi.Completion
import HydraFoundationProof.WP
public import HydraQueue.BuildIngress
public import HydraQueueRpcLaws.BuildIngress.Grpc
public import HydraQueueRpcLaws.BuildIngress.Served
public import HydraQueueRpc.BuildIngress
import HydraQueueRpc.BuildIngress.Correlation
public import HydraQueueRpc.BuildIngress.Receive
public import HydraQueueRpc.BuildIngress.Wire
import HydraTransport.Grpc
public import HydraTransport.Grpc.Gzip
public import HydraTransportLaws.Grpc.Gzip
import all HydraQueueRpc.BuildIngress
import all HydraQueueRpc.BuildIngress.Correlation
import all HydraQueueRpc.BuildIngress.Receive
import all HydraQueueRpc.BuildIngress.Wire
import all HydraQueueRpcLaws.BuildIngress.Grpc
import all HydraQueueRpcLaws.BuildIngress.Served
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Gzip
import all HydraTransportLaws.Grpc.Gzip
import all HydraTransportLaws.Grpc.Reply

/-! Hydra offers identity and gzip for unary replies.
Trace one scoped call to the listener and read its exact response with Hydra's
unary decoder. No claim is made that a network delivers this response. -/

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Transport.Grpc
open Grpc.Server (headerAscii findHandler)
open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : World) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : World} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem throw_apply {ε α : Type} (e : ε) (s : World) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  vcgen

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] (a : α) :
    (IO.ofExcept (.ok a : Except ε α) : IO α) = pure a := by
  funext s
  rw [pure_apply]
  apply Triple.ok_of
  vcgen <;> grind

private theorem io_ofExcept_error {ε α : Type} [ToString ε] (e : ε) :
    (IO.ofExcept (.error e : Except ε α) : IO α) = throw (IO.userError (toString e)) := by
  funext s
  rw [throw_apply]
  apply Triple.error_of
  vcgen <;> grind

private theorem throw_bind_ne_ok {ε α β : Type} (e : ε) (f : α → EIO ε β) {b : β} {s t : World}
    (h : (throw e >>= f) s = .ok b t) : False := by
  apply Triple.of_ok h
  vcgen

private theorem pure_bind {ε α β : Type} (a : α) (f : α → EIO ε β) :
    ((pure a : EIO ε α) >>= f) = f a := by
  funext s
  rw [EIO.bind_of_ok _ (pure_apply a s)]

end
variable {scope : Scope} {service : Service} {payload body : ByteArray} {a b c : World}

open Grpc.Metadata in
/-- Headers emitted by Hydra without extra metadata. -/
public def defaultHeaders (authority method : String) : Array Hpack.HeaderField := #[
  methodPost, schemeHttp, ⟨ascii ":authority", ascii authority⟩,
  path "hydra.adhoc.v1.BuildIngress" method, contentTypeGrpc, teTrailers, userAgent,
  grpcAcceptEncoding "identity,gzip"]

open Std.Async in
/-- The Hydra client passes these headers and ends the request stream. -/
public theorem default_start (conn : H2.ClientConn) (method auth : String) (input : ByteArray) :
    startUnary conn "hydra.adhoc.v1.BuildIngress" method auth input = (do
      let body ← liftM (Grpc.Message.encodeIO input .identity)
      let sid ← H2.Client.startRequestAsync conn (defaultHeaders auth method) body true
      return (sid, none) : Async (UInt32 × Option Nat)) := by
  unfold startUnary Grpc.Client.startUnaryAcceptingAsync
  rfl

open Std.Async in
/-- The owned caller appends a single challenge to the Hydra headers. -/
public theorem tagged_start (conn : H2.ClientConn) (method auth : String) (input token : ByteArray) :
    startUnary conn "hydra.adhoc.v1.BuildIngress" method auth input
        #[Correlation.field token] = (do
      let body ← liftM (Grpc.Message.encodeIO input .identity)
      let sid ← H2.Client.startRequestAsync conn
        ((defaultHeaders auth method).push (Correlation.field token)) body true
      return (sid, none) : Async (UInt32 × Option Nat)) := by
  unfold startUnary Grpc.Client.startUnaryAcceptingAsync
  have key : (Grpc.Client.headerAscii (Correlation.field token)).1 = "x-hydra-ingress-call" := by
    unfold Grpc.Client.headerAscii Correlation.field
    dsimp only
    decide +kernel
  simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil, key]
  rfl

private theorem negotiated :
    Grpc.Compression.negotiate "identity,gzip" = .gzip := by
  have parts : "identity,gzip".splitOn "," =
      ["identity", "gzip"] := by
    unfold String.splitOn
    rw [ite_eq_right (by decide)]
    iterate 13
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

private def sendDefault (payload : ByteArray) (status : Grpc.Status) : IO H2.StreamResponse := do
  let body ← if status.code != .ok && payload.isEmpty then pure ByteArray.empty
    else Grpc.Message.encodeIO payload .gzip
  return {
    headers := Grpc.Metadata.http200.push (Grpc.Metadata.grpcEncoding "gzip")
    body, trailers := Grpc.Metadata.statusHeaders status }

private theorem gzip_dispatch {method route : String} {h : Grpc.Stream.ClientStreamHandler}
    (authority : String) (stream : UInt32) {data input : ByteArray} {s : World}
    (fits : data.size ≤ (register scope service).maxMsgSize + 5)
    (framed : Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray data) true .identity
        Grpc.Message.defaultMaxMsgSize s = .ok (.ok #[input]) a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) =
      (":path", route))
    (found : findHandler (register scope service) route = some (.clientStream h)) :
    (Grpc.Server.handlerFor (register scope service) : H2.StreamHandler) stream
        (defaultHeaders authority method) data true false s =
      (do let (bytes, status) ← h #[input]; sendDefault bytes status : IO H2.StreamResponse) a := by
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
  have accept : headerAscii (Grpc.Metadata.grpcAcceptEncoding "identity,gzip") =
      ("grpc-accept-encoding", "identity,gzip") := by decide +kernel
  have proto : decide (("application/grpc+proto".isEmpty ||
      !("application/grpc+proto" == "application/grpc" ||
        "application/grpc+proto".startsWith "application/grpc+" ||
        "application/grpc+proto".startsWith "application/grpc;")) = true) = false := by simp
  have post : headerAscii Grpc.Metadata.methodPost = (":method", "POST") := by decide +kernel
  have scheme : headerAscii Grpc.Metadata.schemeHttp = (":scheme", "http") := by decide +kernel
  have te : headerAscii Grpc.Metadata.teTrailers = ("te", "trailers") := by decide +kernel
  have noTimeout : Grpc.Metadata.parseTimeoutMs "" = none := by decide +kernel
  have gzipNe : (Grpc.Compression.Algorithm.gzip != Grpc.Compression.Algorithm.identity) = true := by
    decide +kernel
  conv => lhs; whnf
  simp +decide only [defaultHeaders, List.forIn_toArray, List.forIn_cons, List.forIn_nil,
    path, ct, auth, post, scheme, te, ua, accept, pure_bind, ↓reduceIte]
  conv => lhs; change ((pure (route, "application/grpc+proto", "", "identity,gzip", "identity") : IO _) >>= _) s
  rw [EIO.bind_of_ok _ (pure_apply _ s)]
  dsimp only
  simp only [eq_false (of_decide_eq_false proto), negotiated, found, noTimeout,
    ite_eq_right (Nat.not_lt.mpr fits), ↓reduceIte]
  change Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray data) true
    ((Grpc.Compression.Algorithm.parse? "identity").getD .gzip) (register scope service).maxMsgSize s = _ at framed
  erw [EIO.bind_of_ok _ framed]
  dsimp only
  simp only [gzipNe, ↓reduceIte, sendDefault, pure_bind, Grpc.Compression.Algorithm.name]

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
  rw [gzip_dispatch authority stream cap frame.decoded path found]
  refine bind_ok.mpr ⟨_, _, ok, ?_⟩
  exact bind_ok.mpr ⟨_, _, Gzip.encoded encoded, pure_apply _ c⟩

/-- The default client offer selects gzip. If this receipt survives the two codec calls,
reading the exact server response through unaryResult recovers the invoked Submit result. -/
public theorem submit_default {build : Build} {result : Result} (authority : String) (stream : UInt32)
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
    exact submit_route.mpr (answered frame.bounded parsed called (pure_apply _ b))
  · rw [acceptReceipt, ite_eq_left (by rfl)]
    exact decodeReceipt_iff.mpr ⟨frame.bounded, rfl⟩

/-- On this paired response, gzip preserves the typed Observe answer under
the explicit codec round trip and the local provider's representation conditions. -/
public theorem observe_default {expected : Option Hydra.Completion.Key} {result : Observation}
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

public theorem Client.owned (client : Client) (deadline : Nat) (method : Method) (input : ByteArray)
    (limit : Nat) :
    client.callBefore deadline method input limit = (do
      if input.size > maxRequestBytes then throw (IO.userError "BuildIngress request too large")
      let address : Std.Net.SocketAddressV4 := ⟨.ofParts 127 0 0 1, client.port⟩
      let budget := limit + 65536
      let checked ← withConnectionBefore address deadline (maxReceivedWireBytes := some budget) fun conn => do
        let incarnation ← Client.allocate client
        let challenge ← Correlation.fresh
        let (stream, _) ← (do
          let body ← liftM (Grpc.Message.encodeIO input .identity)
          let sid ← H2.Client.startRequestAsync conn
            ((defaultHeaders s!"127.0.0.1:{client.port}" method.name).push (Correlation.field challenge)) body true
          return (sid, none) : Std.Async.Async (UInt32 × Option Nat))
        let response ← H2.Client.awaitResponseAsync conn stream (budget + 1)
        finish client ⟨incarnation, stream⟩ method input limit challenge response
      IO.ofExcept checked) := by
  simp only [Client.callBefore, tagged_start]

/-- Finishing the local call retains the response on its own stream and
the actual unary decoder invocation at these IO boundaries. -/
public theorem finish_checked {client : Client} {handle : Handle} {method : Method} {wire : H2.Response} {challenge : ByteArray}
    {got : Received client method input limit}
    (ok : finish client handle method input limit challenge wire u = .ok (.ok got) v) :
    got.handle = handle ∧ got.challenge = challenge ∧ got.wire = wire ∧
      ∃ reply, unaryResult limit got.response u = .ok reply v ∧
        method.outcome limit input reply = some got.outcome := by
  simp only [finish] at ok
  split at ok
  case isFalse => rw [pure_apply] at ok; cases ok
  rename_i hEcho
  let response := (Correlation.accept challenge wire).get hEcho
  obtain ⟨checked, _, decoder, rest⟩ := bind_ok.mp ok
  change @MonadAttach.attach (EST IO.Error IO.RealWorld) _ _ (unaryResult limit response) u = _ at decoder
  simp only [MonadAttach.attach] at decoder
  split at decoder
  · rename_i reply t ran
    cases decoder
    dsimp only at rest
    split at rest <;> rw [pure_apply] at rest <;> cases rest
    exact ⟨rfl, rfl, rfl, _, ran, (Option.some_get _).symm⟩
  · cases decoder

variable {client : Client}

/-- A returned service refusal preserves the checked status. The decoder
cannot turn a data-bearing reply into a refusal. -/
public theorem Received.refusal {method : Method} {status : Grpc.Status}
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
public theorem Received.submit {build : Build} {result : Result}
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
public theorem Received.observe {expected : Option Hydra.Completion.Key} {result : Observation}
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

/-- The response on this owned stream is the actual completed callback's
headers, body and trailers, with no reset. This is a delivery premise. -/
public def Received.FromCallback {method : Method} (got : Received client method input limit)
    (scope : Scope) (service : Service) (data : ByteArray) (s c : World) : Prop :=
  ∃ sent, streamHandler scope service got.handle.stream
      (defaultHeaders s!"127.0.0.1:{client.port}" method.name) data true false s = .ok sent c ∧
    got.response = Gzip.asResponse sent

private theorem classify {method route : String} {sent : H2.StreamResponse} {received : H2.Response}
    {decode : Array Proto.Wire.Field → Except String α} {operation : Identity → α → IO β}
    {encode : ByteArray → β → IO ByteArray} {authority : String} {stream : UInt32}
    (framed : Framed data input s a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) =
      (":path", route))
    (found : findHandler (register scope service) route =
      some (.clientStream (oneRequest (handle scope decode operation encode))))
    (callback : streamHandler scope service stream (defaultHeaders authority method) data
      true false s = .ok sent c) (actual : received = Gzip.asResponse sent) :
    (∃ payload b body, Ran scope service route #[input] payload Grpc.Status.ok a b ∧
      Grpc.Compression.compressIO .gzip payload b = .ok body c ∧
      received = Gzip.asResponse (Gzip.response body)) ∨
    (∃ status, Ran scope service route #[input] ByteArray.empty status a c ∧
      status.code ≠ .ok ∧ received.data = ByteArray.empty ∧
      received.trailers = Grpc.Metadata.statusHeaders status) := by
  subst received
  have fits : data.size ≤ maxRequestBytes + 5 := framed.size ▸ Nat.add_le_add_right framed.bounded 5
  have cap : data.size ≤ (register scope service).maxMsgSize + 5 :=
    fits.trans (show maxRequestBytes + 5 ≤ Grpc.Message.defaultMaxMsgSize + 5 by decide)
  rw [Framed.dispatch scope service stream _ framed,
    gzip_dispatch authority stream cap framed.decoded path found] at callback
  obtain ⟨⟨payload, status⟩, b, invoked, sentReply⟩ := bind_ok.mp callback
  rcases reply_status invoked with rfl | ⟨bad, rfl⟩
  · change sendDefault payload .ok b = _ at sentReply
    unfold sendDefault at sentReply
    obtain ⟨bytes, _, encoded, sentBytes⟩ := bind_ok.mp sentReply
    dsimp only at sentBytes
    rw [pure_apply] at sentBytes
    cases sentBytes
    unfold Grpc.Message.encodeIO at encoded
    obtain ⟨body, _, compressed, wrapped⟩ := bind_ok.mp encoded
    rw [pure_apply] at wrapped
    cases wrapped
    exact .inl ⟨payload, b, body, ⟨_, found, invoked⟩, compressed, rfl⟩
  · change sendDefault ByteArray.empty status b = _ at sentReply
    simp +decide only [sendDefault, bad, Bool.true_and, ↓reduceIte] at sentReply
    obtain ⟨body, _, hbody, hresp⟩ := bind_ok.mp sentReply
    rw [pure_apply] at hbody
    cases hbody
    rw [pure_apply] at hresp
    cases hresp
    exact .inr ⟨status, ⟨_, found, invoked⟩, (by intro eq; rw [eq] at bad; cases bad), rfl, rfl⟩

open Hydra.Transport.Grpc.Gzip (success encoding readLength extract)

-- The unary decoder rejects any residual slice. Even for a narrowed
-- 32-bit size field this forces the encoded length to equal the full body.
private theorem accepted_gzip {reply : Grpc.CallResult}
    (checked : unaryResult limit (Gzip.asResponse (Gzip.response body)) u = .ok reply v) :
    reply.status.code = .ok ∧
    Grpc.Compression.decompressIO .gzip body limit u = .ok (.ok reply.message) v := by
  have status : Grpc.Client.statusFromHeaders
      (Gzip.asResponse (Gzip.response body)).headers
      (Gzip.asResponse (Gzip.response body)).trailers = Grpc.Status.ok := success (body := body)
  have valid : ((headerValues (Gzip.asResponse (Gzip.response body)).headers "grpc-status").isEmpty &&
      headerValues (Gzip.asResponse (Gzip.response body)).trailers "grpc-status" ==
        #[Grpc.Metadata.ascii "0"]) = true := by rfl
  have ne : (Bytes.Slice.ofByteArray (Gzip.frame body)).isEmpty = false := by
    simp [Bytes.Slice.isEmpty, Gzip.size]
  simp +decide only [unaryResult, unaryBody, status, valid, encoding, Grpc.Status.ok, ↓reduceIte] at checked
  obtain ⟨message, _, read, final⟩ := bind_ok.mp checked
  rw [pure_apply] at final
  cases final
  refine ⟨rfl, ?_⟩
  obtain ⟨_, _, enc, read⟩ := bind_ok.mp read
  rw [io_ofExcept_ok, pure_apply] at enc
  cases enc
  simp +decide only [Gzip.asResponse, Gzip.response, ne, Gzip.flag, ↓reduceIte] at read
  obtain ⟨_, _, decoded, read⟩ := bind_ok.mp read
  have le : body.size.toUInt32.toNat ≤ body.size := Nat.mod_le _ _
  unfold Grpc.Message.decodeOneIO at decoded
  simp only [Gzip.size, Gzip.flag, readLength, ite_eq_right (show ¬5 + body.size < 5 by omega),
    ite_eq_right (show ¬5 + body.size < 5 + body.size.toUInt32.toNat by omega)] at decoded
  obtain ⟨out, _, decompressed, wrapped⟩ := bind_ok.mp decoded
  cases out with
  | error e =>
    dsimp only at wrapped
    rw [pure_apply] at wrapped
    cases wrapped
    obtain ⟨_, _, parsed, _⟩ := bind_ok.mp read
    rw [io_ofExcept_error, throw_apply] at parsed
    cases parsed
  | ok p =>
    dsimp only at wrapped
    rw [pure_apply] at wrapped
    cases wrapped
    obtain ⟨_, _, parsed, last⟩ := bind_ok.mp read
    rw [io_ofExcept_ok, pure_apply] at parsed
    cases parsed
    split at last
    case isFalse => exact False.elim (throw_bind_ne_ok _ _ last)
    rename_i empty
    rw [pure_apply] at last
    cases last
    have size : (Gzip.frame body).size = 5 + body.size := Gzip.size body
    have count : body.size.toUInt32.toNat = body.size := by
      simp only [Bytes.Slice.isEmpty, Bytes.Slice.sub, Bytes.Slice.ofByteArray, size,
        Nat.zero_add, beq_iff_eq] at empty
      split at empty <;> simp only [Bytes.Slice.size] at empty <;> omega
    rw [count, extract] at decompressed
    exact decompressed

variable {method : Method}

/-- Invert the installed dispatch without presuming success, payload or status. -/
public theorem Received.callback (got : Received client method input limit)
    (framed : Framed data input s a) (delivered : got.FromCallback scope service data s c) :
    (∃ payload b body, Ran scope service ("/hydra.adhoc.v1.BuildIngress/" ++ method.name)
      #[input] payload Grpc.Status.ok a b ∧ Grpc.Compression.compressIO .gzip payload b = .ok body c ∧
      got.response = Gzip.asResponse (Gzip.response body)) ∨
    (∃ status, Ran scope service ("/hydra.adhoc.v1.BuildIngress/" ++ method.name)
      #[input] ByteArray.empty status a c ∧ status.code ≠ .ok ∧ got.response.data = ByteArray.empty ∧
      got.response.trailers = Grpc.Metadata.statusHeaders status) := by
  obtain ⟨sent, called, actual⟩ := delivered
  cases method
  · exact classify (decode := submission) (operation := service.submit) (encode := encodeReceipt)
      framed (by decide +kernel) rfl called actual
  · exact classify (decode := query) (operation := service.observe) (encode := observation)
      framed (by decide +kernel) rfl called actual

private def statusBytes (code : Grpc.StatusCode) :=
  Grpc.Metadata.ascii (toString code.toUInt32)

-- Reading the decimal ASCII digits is a left inverse on the finite status codes.
private theorem statusRead (code : Grpc.StatusCode) :
    (statusBytes code).data.toList.foldl (fun n d => 10 * n + (d.toNat - 48)) 0 = code.toUInt32.toNat := by
  cases code <;> decide +kernel

private theorem codeInjective {left right : Grpc.StatusCode}
    (same : statusBytes left = statusBytes right) : left = right := by
  have back (x : Grpc.StatusCode) : Grpc.StatusCode.ofUInt32 x.toUInt32 = x := by
    cases x <;> rfl
  have eq := statusRead left
  rw [same, statusRead] at eq
  exact (back left).symm.trans ((congrArg Grpc.StatusCode.ofUInt32
    (UInt32.toNat_inj.mp eq.symm)).trans (back right))

private theorem emittedCode (status : Grpc.Status) :
    headerValues (Grpc.Metadata.statusHeaders status) "grpc-status" = #[statusBytes status.code] := by
  unfold Grpc.Metadata.statusHeaders
  cases h : status.message.isEmpty <;> cases status.detailsBin <;>
    cases status.code != .ok <;> rfl

private theorem refusal_code {response : H2.Response} {emitted : Grpc.Status} {reply : Grpc.CallResult}
    (trailers : response.trailers = Grpc.Metadata.statusHeaders emitted)
    (checked : unaryResult limit response u = .ok reply v) (bad : reply.status.code ≠ .ok) :
    reply.status.code = emitted.code := by
  simp only [unaryResult] at checked
  split at checked
  · rename_i good
    obtain ⟨_, _, _, final⟩ := bind_ok.mp checked
    rw [pure_apply] at final
    cases final
    exact (bad ((status_ok_iff _).mp good)).elim
  obtain ⟨_, _, _, done⟩ := bind_ok.mp checked
  split at done <;> [skip; exact False.elim (throw_bind_ne_ok _ _ done)]
  rename_i valid
  rw [pure_apply] at done
  cases done
  rw [trailers, emittedCode] at valid
  have nonempty : (Grpc.Metadata.statusHeaders emitted).isEmpty = false := by
    unfold Grpc.Metadata.statusHeaders
    cases emitted.message.isEmpty <;> cases emitted.detailsBin <;>
      cases emitted.code != .ok <;> rfl
  simp only [nonempty, Bool.and_false, Bool.or_false, Bool.and_eq_true] at valid
  apply codeInjective
  have same := eq_of_beq valid.2.2
  rw [trailers]
  exact (congrArg (fun a => a[0]!) same).symm

/-- A refusal cannot originate from the compressed application branch.
Its code is the one emitted by the installed method. -/
public theorem Received.callback_refusal (got : Received client method input limit)
    (framed : Framed data input s a) (delivered : got.FromCallback scope service data s c)
    {status : Grpc.Status} (failed : got.outcome = .error status) :
    ∃ emitted, Ran scope service ("/hydra.adhoc.v1.BuildIngress/" ++ method.name)
      #[input] ByteArray.empty emitted a c ∧ status.code = emitted.code ∧
      got.response.data = ByteArray.empty ∧ got.response.trailers = Grpc.Metadata.statusHeaders emitted := by
  rcases got.callback framed delivered with sent | ⟨emitted, ran, _, empty, trailers⟩
  case inr =>
    obtain ⟨bad, _, _, _, reply, checked, rfl, _⟩ := got.refusal failed
    exact ⟨emitted, ran, refusal_code trailers checked bad, empty, trailers⟩
  obtain ⟨_, _, body, _, _, actual⟩ := sent
  have empty := (got.refusal failed).2.1
  rw [actual] at empty
  change (Gzip.frame body).isEmpty = true at empty
  have size : (Gzip.frame body).size = 5 + body.size := Gzip.size body
  simp [ByteArray.isEmpty, size] at empty

/-- A decoded application answer identifies the actual compressor input
and decoder output for the same bytes, without assuming either call succeeds
in advance or assuming the two messages agree. -/
public theorem Received.exchange (got : Received client method input limit)
    (framed : Framed data input s a) (delivered : got.FromCallback scope service data s c)
    {answer : method.Reply} (ok : got.outcome = .ok answer) :
    ∃ payload b body message start stop,
      Ran scope service ("/hydra.adhoc.v1.BuildIngress/" ++ method.name)
        #[input] payload Grpc.Status.ok a b ∧
      Grpc.Compression.compressIO .gzip payload b = .ok body c ∧
      got.response = Gzip.asResponse (Gzip.response body) ∧
      Grpc.Compression.decompressIO .gzip body limit start = .ok (.ok message) stop ∧
      method.decode limit input message = some answer := by
  obtain ⟨start, stop, reply, checked, result⟩ := got.checked
  rw [ok] at result
  unfold Method.outcome at result
  split at result
  case isFalse => cases result
  rename_i success
  rcases got.callback framed delivered with ⟨payload, b, body, ran, compressed, intact⟩ |
      ⟨_, _, _, empty, _⟩
  · rw [intact] at checked
    refine ⟨payload, b, body, reply.message, start, stop, ran, compressed, intact,
      (accepted_gzip checked).2, ?_⟩
    cases h : method.decode limit input reply.message <;> rw [h] at result <;> cases result
    rfl
  · obtain ⟨_, encoding, trailing, decoded, _⟩ :=
      (unaryResult_session checked).resolve_right fun bad => bad.1 ((status_ok_iff _).mp success)
    rw [empty] at decoded
    unfold Grpc.Message.decodeOneIO at decoded
    rw [ite_eq_left (by decide)] at decoded
    rw [pure_apply] at decoded
    cases decoded

/-- Safety of successful gzip reads at the two IO boundaries. No assumption
of totality, unique compressed representation or deterministic IO. -/
public def GzipFaithful (limit : Nat) (c : World) : Prop :=
  ∀ {payload b body message start stop},
    Grpc.Compression.compressIO .gzip payload b = .ok body c →
    Grpc.Compression.decompressIO .gzip body limit start = .ok (.ok message) stop →
    message = payload

/-- Invert the exact Submit invocation from a decoded answer to a paired callback. -/
public theorem Received.invoked_submit (got : Received client .submit input limit)
    (framed : Framed data input s a) (delivered : got.FromCallback scope service data s c)
    (faithful : GzipFaithful limit c) {result : Result} (ok : got.outcome = .ok result) :
    ∃ id build b, decodeRequest submission input = .ok (id, build) ∧
      Invoked scope service.submit id build result a b := by
  obtain ⟨payload, b, _, message, _, _, ran, compressed, _, read, decoded⟩ :=
    got.exchange framed delivered ok
  obtain ⟨_, id, build, actual, single, _, parsed, called, encoded⟩ := submit_ok ran rfl
  cases single
  have same : decodeReceipt input message = some actual :=
    decodeReceipt_iff.mpr ⟨framed.bounded, (faithful compressed read).trans encoded⟩
  cases Option.some.inj (same.symm.trans decoded)
  exact ⟨id, build, b, parsed, called⟩

/-- For a locally representable operation, a decoded Observe result recovers
the invoked answer. Keep the observation encoder's boundary distinct. -/
public theorem Received.invoked_observe (got : Received client .observe input limit)
    (framed : Framed data input s a) (delivered : got.FromCallback scope service data s c)
    (faithful : GzipFaithful limit c) (native : limit < 2^64)
    (supported : ∀ {id expected actual mid},
      decodeRequest query input = .ok (id, expected) →
      Invoked scope service.observe id expected actual a mid → Observe.Representable actual)
    {result : Observation} (ok : got.outcome = .ok result) :
    ∃ id expected mid, decodeRequest query input = .ok (id, expected) ∧
      Invoked scope service.observe id expected result a mid := by
  obtain ⟨payload, _, _, message, _, _, ran, compressed, _, read, decoded⟩ :=
    got.exchange framed delivered ok
  obtain ⟨_, id, expected, actual, mid, single, _, parsed, called, encoded⟩ := observe_ok ran rfl
  cases single
  change Observe.decodeAnswer limit input message = some result at decoded
  rw [faithful compressed read] at decoded
  have bound : payload.size ≤ limit := by
    by_contra! large
    simp [Observe.decodeAnswer, guard, Nat.not_le.mpr large] at decoded
  have same := Observe.roundtrip (supported parsed called) framed.bounded bound native encoded
  cases Option.some.inj (same.symm.trans decoded)
  exact ⟨id, expected, mid, parsed, called⟩

end Hydra.Controller.BuildIngress.Native
