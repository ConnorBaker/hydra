module

import all Bytes.BE
public import Grpc.Client
import all Grpc.Client
import all Grpc.Compression
import all Grpc.Metadata
import all Grpc.Server
import HydraCompletionApi.Completion
public import HydraFoundationProof.WP
public import HydraQueue.BuildIngress
public import HydraQueueRpcLaws.BuildIngress.Grpc
public import HydraQueueRpc.BuildIngress
import HydraQueueRpc.BuildIngress.Correlation
public import HydraQueueRpc.BuildIngress.Receive
public import HydraQueueRpc.BuildIngress.Wire
import HydraTransport.Grpc
public import HydraTransport.Grpc.Gzip
public import HydraTransportLaws.Grpc.Gzip
import Proto
import all HydraQueueRpc.BuildIngress
import all HydraQueueRpc.BuildIngress.Correlation
import all HydraQueueRpc.BuildIngress.Receive
import all HydraQueueRpc.BuildIngress.Wire
import all HydraQueueRpcLaws.BuildIngress.Grpc
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Gzip
import all HydraTransportLaws.Grpc.Gzip
import all HydraTransportLaws.Grpc.Unary
import all Init.Data.String.Legacy

/-! Relate scoped BuildIngress invocations to the listener's stream callback
for both the identity-reply profile and Hydra's default identity/gzip offer.
No claim is made that a network delivers the callback's return. -/

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Transport.Grpc
open Grpc.Server (headerAscii findHandler)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

variable {scope : Scope} {service : Service} {payload body : ByteArray} {a b c : World}
  {decode : Array Proto.Wire.Field → Except String α} {operation : Identity → α → IO β}
  {encode : ByteArray → β → IO ByteArray}

open Grpc.Metadata in
/-- A loopback POST without a timeout or an offer of response compression. -/
public def requestHeaders (method : String) : Array Hpack.HeaderField := #[
  methodPost, schemeHttp, ⟨ascii ":authority", ascii "localhost"⟩,
  path "hydra.adhoc.v1.BuildIngress" method, ⟨ascii "content-type", ascii "application/grpc"⟩, teTrailers]

open Grpc.Metadata in
/-- Headers emitted by Hydra without extra metadata. -/
public def defaultHeaders (authority method : String) : Array Hpack.HeaderField := #[methodPost, schemeHttp, ⟨ascii ":authority", ascii authority⟩, path "hydra.adhoc.v1.BuildIngress" method, contentTypeGrpc, teTrailers, userAgent, grpcAcceptEncoding "identity,gzip"]
/-- Finished HTTP 200 with one identity-framed payload and OK status trailers. -/
public def successResponse (payload : ByteArray) : H2.StreamResponse := { headers := Grpc.Metadata.http200, body := Grpc.Message.encodeId payload, trailers := Grpc.Metadata.statusHeaders Grpc.Status.ok }
/-- Build the `H2.StreamResponse` emitted by `Grpc.Server.handlerFor` for a given response compression algorithm. -/
public def streamReply (respAlg : Grpc.Compression.Algorithm) (payload : ByteArray) (status : Grpc.Status) : IO H2.StreamResponse := do
  let body ← if status.code != .ok && payload.isEmpty then pure ByteArray.empty else Grpc.Message.encodeIO payload respAlg
  return { headers := if respAlg != .identity then Grpc.Metadata.http200.push (Grpc.Metadata.grpcEncoding respAlg.name) else Grpc.Metadata.http200, body, trailers := Grpc.Metadata.statusHeaders status }

/-- Single header-extraction fold step matching `Grpc.Server.handlerFor`. -/
public def parseHeaderStep (h : Hpack.HeaderField) (acc : String × String × String × String × String) :
    IO (ForInStep (String × String × String × String × String)) := do
  let (n, v) := headerAscii h
  return .yield (if n == ":path" then v else acc.1, if n == "content-type" then v else acc.2.1,
    if n == "grpc-timeout" then v else acc.2.2.1, if n == "grpc-accept-encoding" then v else acc.2.2.2.1,
    if n == "grpc-encoding" then v else acc.2.2.2.2)

/-- One uncompressed frame with its exact length prefix and the pinned deframer's singleton result. -/
public structure Framed (data input : ByteArray) (s a : World) : Prop where
  bounded : input.size ≤ maxRequestBytes
  size : data.size = input.size + 5
  length : ∃ n, Bytes.BE.readU32 (Bytes.Slice.ofByteArray data) 1 = some n ∧ n.toNat = input.size
  flag : (Bytes.Slice.ofByteArray data).get! 0 = 0
  decoded : Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray data) true .identity
    Grpc.Message.defaultMaxMsgSize s = .ok (.ok #[input]) a

private theorem Framed.dispatch (scope : Scope) (service : Service) (stream : UInt32)
    (headers : Array Hpack.HeaderField) {data input : ByteArray} {s : World}
    (frame : Framed data input s a) :
    streamHandler scope service stream headers data true false =
      (Grpc.Server.handlerFor (register scope service) : H2.StreamHandler) stream headers data true false := by
  obtain ⟨n, headerSize, length⟩ := frame.length; unfold streamHandler serveSingleFrame limitUnaryRequest
  simp only [headerSize, Option.any_some, length, decide_eq_false (Nat.not_lt.mpr frame.bounded), decide_eq_false (Nat.not_lt.mpr (Nat.add_le_add_right frame.bounded 5)), Bool.false_or, Bool.false_eq_true, ite_false, frame.flag, beq_self_eq_true, Bool.and_true, frame.size, Nat.le_add_left, decide_true, ite_true]

private theorem split_comma (s : String) (out : List String)
    (h : s.splitOn "," = out := by
      unfold String.splitOn; rw [ite_eq_right (by decide)]
      repeat (rw [String.splitOnAux]; first | rw [ite_eq_left (by decide +kernel)] | (rw [ite_eq_right (by decide +kernel)]; first | rw [ite_eq_right (by decide +kernel)] | rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]))
      decide +kernel) : s.splitOn "," = out := h

private theorem encodeIO_eq (x : ByteArray) (s : World) :
    (Grpc.Message.encodeIO x) s = .ok (Grpc.Message.encodeId x) s := by
  unfold Grpc.Message.encodeIO Grpc.Compression.compressIO; dsimp only
  rw [EIO.bind_of_ok _ (EIO.pure_eq x s)]; exact EIO.pure_eq _ s

private theorem payload_of_body {left right : ByteArray}
    (eq : Grpc.Message.encodeId left = Grpc.Message.encodeId right) : left = right := by
  have unframe (x : ByteArray) : (Grpc.Message.encodeId x).data.toList.drop 5 = x.data.toList := by
    change (((ByteArray.empty.push 0 ++ Bytes.BE.u32Bytes x.size.toUInt32) ++ x).data.toList.drop 5) = _
    rw [ByteArray.data_append, Array.toList_append, List.drop_left' (by rfl)]
  apply ByteArray.ext; simpa [unframe] using congrArg (fun b : ByteArray => b.data.toList.drop 5) eq

/-- Shared HTTP/2 header and framing dispatch reduction for unary `clientStream` routes. -/
public theorem dispatch_clientStream {srv : Grpc.Server} {headers : Array Hpack.HeaderField}
    {route contentType acceptEnc : String} {respAlg : Grpc.Compression.Algorithm}
    {h : Grpc.Stream.ClientStreamHandler} (stream : UInt32) {data input : ByteArray} {s a : World}
    (fits : data.size ≤ srv.maxMsgSize + 5) (maxSize : srv.maxMsgSize = Grpc.Message.defaultMaxMsgSize)
    (framed : Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray data) true .identity Grpc.Message.defaultMaxMsgSize s = .ok (.ok #[input]) a)
    (found : findHandler srv route = some (.clientStream h))
    (ct : contentType = "application/grpc" ∨ contentType = "application/grpc+proto")
    (alg : Grpc.Compression.negotiate acceptEnc = respAlg)
    (parsed : ForIn.forIn headers ("", "", "", "identity", "identity") parseHeaderStep = pure (route, contentType, "", acceptEnc, "identity")) :
    (Grpc.Server.handlerFor srv : H2.StreamHandler) stream headers data true false s =
      (do let (bytes, status) ← h #[input]; streamReply respAlg bytes status : IO H2.StreamResponse) a := by
  unfold Grpc.Server.handlerFor; dsimp only; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have stepEq (f : Hpack.HeaderField → String × String × String × String × String →
        IO (ForInStep (String × String × String × String × String))) (hf : ∀ x st, f x st = parseHeaderStep x st) :
      (ForIn.forIn headers ("", "", "", "identity", "identity") f : IO _) = pure (route, contentType, "", acceptEnc, "identity") := by
    have : f = parseHeaderStep := funext fun x => funext (hf x); rwa [this]
  rw [stepEq _ (fun x st => by unfold parseHeaderStep; dsimp only; split_ifs <;> rfl), EIO.bind_of_ok _ (EIO.pure_eq _ s)]; dsimp only
  have ctValid : (contentType.isEmpty || !(contentType == "application/grpc" || contentType.startsWith "application/grpc+" || contentType.startsWith "application/grpc;")) = false := by
    rcases ct with rfl | rfl <;> simp
  rw [maxSize] at fits
  have reqId : (Grpc.Compression.Algorithm.parse? "identity").getD .gzip = .identity := by simp [Grpc.Compression.Algorithm.parse?]
  simp only [ctValid, Bool.false_eq_true, ↓reduceIte, show Grpc.Metadata.parseTimeoutMs "" = none by decide +kernel, alg, found, ite_eq_right (Nat.not_lt.mpr fits), reqId, maxSize]
  rw [EIO.bind_of_ok _ framed]; dsimp only
  cases respAlg <;> simp only [streamReply, pure_bind, show (Grpc.Compression.Algorithm.identity != Grpc.Compression.Algorithm.identity) = false by decide] <;> rfl

private theorem frame_cap {data input : ByteArray} {s : World} (frame : Framed data input s a) :
    data.size ≤ (register scope service).maxMsgSize + 5 :=
  (frame.size ▸ Nat.add_le_add_right frame.bounded 5).trans (show maxRequestBytes + 5 ≤ Grpc.Message.defaultMaxMsgSize + 5 by decide)

private theorem dispatch_profile (stream : UInt32) {route contentType acceptEnc : String}
    {headers : Array Hpack.HeaderField} {respAlg : Grpc.Compression.Algorithm}
    {data input : ByteArray} {s : World} {h : Grpc.Stream.ClientStreamHandler} (frame : Framed data input s a)
    (found : findHandler (register scope service) route = some (.clientStream h))
    (ct : contentType = "application/grpc" ∨ contentType = "application/grpc+proto")
    (alg : Grpc.Compression.negotiate acceptEnc = respAlg)
    (parsed : ForIn.forIn headers ("", "", "", "identity", "identity") parseHeaderStep = pure (route, contentType, "", acceptEnc, "identity")) :
    streamHandler scope service stream headers data true false s =
      (do let (bytes, status) ← h #[input]; streamReply respAlg bytes status : IO H2.StreamResponse) a := by
  rw [frame.dispatch]; exact dispatch_clientStream stream (frame_cap frame) rfl frame.decoded found ct alg parsed

private theorem dispatch_request (stream : UInt32) {method route : String} {data input : ByteArray} {s : World}
    {h : Grpc.Stream.ClientStreamHandler} (frame : Framed data input s a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) = (":path", route))
    (found : findHandler (register scope service) route = some (.clientStream h)) :
    streamHandler scope service stream (requestHeaders method) data true false s =
      (do let (bytes, status) ← h #[input]; streamReply .identity bytes status : IO H2.StreamResponse) a :=
  dispatch_profile stream frame found (.inl rfl) (by unfold Grpc.Compression.negotiate; rw [split_comma "identity" ["identity"]]; rfl) (by
    simp +decide only [requestHeaders, parseHeaderStep, List.forIn_toArray, List.forIn_cons, List.forIn_nil, path,
      show headerAscii ⟨Grpc.Metadata.ascii "content-type", Grpc.Metadata.ascii "application/grpc"⟩ = ("content-type", "application/grpc") by decide +kernel,
      show headerAscii ⟨Grpc.Metadata.ascii ":authority", Grpc.Metadata.ascii "localhost"⟩ = (":authority", "localhost") by decide +kernel,
      show headerAscii Grpc.Metadata.methodPost = (":method", "POST") by decide +kernel,
      show headerAscii Grpc.Metadata.schemeHttp = (":scheme", "http") by decide +kernel,
      show headerAscii Grpc.Metadata.teTrailers = ("te", "trailers") by decide +kernel, pure_bind, ↓reduceIte])

private theorem dispatch_default {method route : String} {h : Grpc.Stream.ClientStreamHandler}
    (authority : String) (stream : UInt32) {data input : ByteArray} {s : World} (frame : Framed data input s a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) = (":path", route))
    (found : findHandler (register scope service) route = some (.clientStream h)) :
    streamHandler scope service stream (defaultHeaders authority method) data true false s =
      (do let (bytes, status) ← h #[input]; streamReply .gzip bytes status : IO H2.StreamResponse) a := by
  obtain ⟨_, auth⟩ : ∃ value, headerAscii ⟨Grpc.Metadata.ascii ":authority", Grpc.Metadata.ascii authority⟩ = (":authority", value) :=
    ⟨_, by unfold headerAscii; congr 1; dsimp only; decide +kernel⟩
  exact dispatch_profile stream frame found (.inr rfl) (by unfold Grpc.Compression.negotiate; rw [split_comma "identity,gzip" ["identity", "gzip"]]; rfl) (by
    simp +decide only [defaultHeaders, parseHeaderStep, List.forIn_toArray, List.forIn_cons, List.forIn_nil, path, auth,
      show headerAscii Grpc.Metadata.contentTypeGrpc = ("content-type", "application/grpc+proto") by decide +kernel,
      show headerAscii Grpc.Metadata.userAgent = ("user-agent", "grpc-lean/1.5.0") by decide +kernel,
      show headerAscii (Grpc.Metadata.grpcAcceptEncoding "identity,gzip") = ("grpc-accept-encoding", "identity,gzip") by decide +kernel,
      show headerAscii Grpc.Metadata.methodPost = (":method", "POST") by decide +kernel,
      show headerAscii Grpc.Metadata.schemeHttp = (":scheme", "http") by decide +kernel,
      show headerAscii Grpc.Metadata.teTrailers = ("te", "trailers") by decide +kernel, pure_bind, ↓reduceIte])

private theorem served {method route : String} (stream : UInt32) {data input : ByteArray} {s : World}
    (frame : Framed data input s a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) = (":path", route))
    (found : findHandler (register scope service) route = some (.clientStream (oneRequest (handle scope decode operation encode)))) :
    streamHandler scope service stream (requestHeaders method) data true false s = .ok (successResponse payload) b ↔
      Ran scope service route #[input] payload Grpc.Status.ok a b := by
  rw [dispatch_request stream frame path found]
  simp only [Ran, Hydra.Transport.Grpc.Routes.Ran, Hydra.Transport.Grpc.Routes.lookup, found,
    Option.some.injEq, Grpc.MethodHandler.clientStream.injEq, exists_eq_left']
  constructor
  · intro sent; apply Triple.of_ok sent; unfold streamReply; vcgen <;> simp_all [Grpc.Status.ok]
    · have hbad := congrArg (fun r : H2.StreamResponse => r.body.size) ‹{ headers := _, body := ByteArray.empty, trailers := _ } = successResponse payload›
      change ByteArray.empty.size = ((ByteArray.empty.push 0 ++ Bytes.BE.u32Bytes payload.size.toUInt32) ++ payload).size at hbad
      simp only [ByteArray.size_append, ByteArray.size_push] at hbad; omega
    · have henc := ‹Grpc.Message.encodeIO _ .identity _ = .ok _ _›; rw [encodeIO_eq] at henc; cases henc
      have := payload_of_body (congrArg H2.StreamResponse.body ‹{ headers := _, body := _, trailers := _ } = successResponse payload›)
      subst_vars
      rcases UnaryHandlerSpec.handler_status (spec := handleSpec scope decode operation encode)
          ‹oneRequest (handle scope decode operation encode) #[input] a = .ok _ _› with rfl | ⟨_, _⟩ <;>
        simp_all [Grpc.Status.ok, ByteArray.isEmpty]
  · intro ran; apply Triple.ok_of; unfold streamReply; vcgen <;> simp_all [Grpc.Status.ok, encodeIO_eq, successResponse, show (Grpc.StatusCode.ok != Grpc.StatusCode.ok) = false by decide, show (Grpc.Compression.Algorithm.identity != Grpc.Compression.Algorithm.identity) = false by decide]

public theorem submit_served_iff (stream : UInt32) {data input : ByteArray} {s : World} (frame : Framed data input s a) :
    streamHandler scope service stream (requestHeaders "Submit") data true false s = .ok (successResponse payload) b ↔ Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" #[input] payload Grpc.Status.ok a b :=
  served (decode := submission) (operation := service.submit) (encode := encodeReceipt) stream frame (by decide +kernel) rfl
public theorem observe_served_iff (stream : UInt32) {data input : ByteArray} {s : World} (frame : Framed data input s a) :
    streamHandler scope service stream (requestHeaders "Observe") data true false s = .ok (successResponse payload) b ↔ Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" #[input] payload Grpc.Status.ok a b :=
  served (decode := query) (operation := service.observe) (encode := observation) stream frame (by decide +kernel) rfl

private theorem tagged_start (conn : H2.ClientConn) (method auth : String) (input token : ByteArray) :
    startUnary conn "hydra.adhoc.v1.BuildIngress" method auth input #[Correlation.field token] = (do
      let body ← liftM (Grpc.Message.encodeIO input .identity)
      let sid ← H2.Client.startRequestAsync conn ((defaultHeaders auth method).push (Correlation.field token)) body true
      return (sid, none) : Std.Async.Async (UInt32 × Option Nat)) := by
  unfold startUnary Grpc.Client.startUnaryAcceptingAsync
  have key : (Grpc.Client.headerAscii (Correlation.field token)).1 = "x-hydra-ingress-call" := by
    unfold Grpc.Client.headerAscii Correlation.field; dsimp only; decide +kernel
  simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil, key]; rfl

variable {data input : ByteArray} {s u v : World} {id : Identity} {limit : Nat}

private theorem gzip_served {method route : String} (authority : String) (stream : UInt32) (frame : Framed data input s a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) = (":path", route))
    (ran : Ran scope service route #[input] payload Grpc.Status.ok a b)
    (encoded : Grpc.Compression.compressIO .gzip payload b = .ok body c) :
    streamHandler scope service stream (defaultHeaders authority method) data true false s = .ok (Gzip.response body) c := by
  obtain ⟨h, found, ok⟩ := ran; rw [dispatch_default authority stream frame path found]; apply Triple.ok_of; unfold streamReply
  vcgen <;> simp_all [Grpc.Status.ok, Gzip.encoded encoded, Gzip.response, Grpc.Compression.Algorithm.name, show (Grpc.StatusCode.ok != Grpc.StatusCode.ok) = false by decide, show (Grpc.Compression.Algorithm.gzip != Grpc.Compression.Algorithm.identity) = true by decide]

private theorem submit_default {build : Build} {result : Result} (authority : String) (stream : UInt32) (frame : Framed data input s a)
    (parsed : decodeRequest submission input = .ok (id, build)) (called : Invoked scope service.submit id build result a b)
    (encoded : Grpc.Compression.compressIO .gzip (receipt (echo input) result) b = .ok body c) (fits : body.size < 2^32)
    (read : Grpc.Compression.decompressIO .gzip body limit u = .ok (.ok (receipt (echo input) result)) v) :
    streamHandler scope service stream (defaultHeaders authority "Submit") data true false s = .ok (Gzip.response body) c ∧
      ∃ reply, unaryResult limit (Gzip.asResponse (Gzip.response body)) u = .ok reply v ∧ acceptReceipt input reply = some result := by
  refine ⟨gzip_served (route := "/hydra.adhoc.v1.BuildIngress/Submit") authority stream frame (by decide +kernel)
    (submit_route.mpr ((handle_ok_iff rfl).mpr ⟨frame.bounded, rfl, id, build, result, b, parsed, called,
      EIO.pure_eq _ b⟩)) encoded, _, Gzip.received fits read, ?_⟩
  rw [acceptReceipt, ite_eq_left (by rfl)]; exact decodeReceipt_iff.mpr ⟨frame.bounded, rfl⟩

private theorem observe_default {expected : Option Hydra.Completion.Key} {result : Observation} (authority : String) (stream : UInt32) (frame : Framed data input s a)
    (parsed : decodeRequest query input = .ok (id, expected)) (called : Invoked scope service.observe id expected result a b)
    (supported : Observe.Representable result) (raw : observation (echo input) result b = .ok payload b)
    (encoded : Grpc.Compression.compressIO .gzip payload b = .ok body c) (fits : body.size < 2^32)
    (read : Grpc.Compression.decompressIO .gzip body limit u = .ok (.ok payload) v) (bounded : payload.size ≤ limit) (native : limit < 2^64) :
    streamHandler scope service stream (defaultHeaders authority "Observe") data true false s = .ok (Gzip.response body) c ∧
      ∃ reply, unaryResult limit (Gzip.asResponse (Gzip.response body)) u = .ok reply v ∧ reply.status.code = .ok ∧ Observe.decodeAnswer limit input reply.message = some result :=
  ⟨gzip_served (route := "/hydra.adhoc.v1.BuildIngress/Observe") authority stream frame (by decide +kernel)
    (observe_route.mpr ((handle_ok_iff rfl).mpr ⟨frame.bounded, rfl, id, expected, result, b, parsed, called, raw⟩))
    encoded, _, Gzip.received fits read, rfl, Observe.roundtrip supported frame.bounded bounded native raw⟩

public theorem Client.owned (client : Client) (deadline : Nat) (method : Method) (input : ByteArray) (limit : Nat) :
    client.callBefore deadline method input limit = (do
      if input.size > maxRequestBytes then throw (IO.userError "BuildIngress request too large")
      let address : Std.Net.SocketAddressV4 := ⟨.ofParts 127 0 0 1, client.port⟩
      let budget := limit + 65536
      let checked ← withConnectionBefore address deadline (maxReceivedWireBytes := some budget) fun conn => do
        let incarnation ← Client.allocate client
        let challenge ← Correlation.fresh
        let (stream, _) ← (do
          let body ← liftM (Grpc.Message.encodeIO input .identity)
          let sid ← H2.Client.startRequestAsync conn ((defaultHeaders s!"127.0.0.1:{client.port}" method.name).push (Correlation.field challenge)) body true
          return (sid, none) : Std.Async.Async (UInt32 × Option Nat))
        let response ← H2.Client.awaitResponseAsync conn stream (budget + 1)
        finish client ⟨incarnation, stream⟩ method input limit challenge response
      IO.ofExcept checked) := by
  simp only [Client.callBefore, tagged_start]

variable {client : Client}

/-- For an intact default-profile response, the decoded Submit answer coincides with this invocation. -/
public theorem Received.submit {build : Build} {result : Result} (got : Received client .submit input limit) (frame : Framed data input s a)
    (parsed : decodeRequest submission input = .ok (id, build)) (called : Invoked scope service.submit id build result a b)
    (encoded : Grpc.Compression.compressIO .gzip (receipt (echo input) result) b = .ok body c) (fits : body.size < 2^32)
    (delivered : got.response = Gzip.asResponse (Gzip.response body))
    (read : ∀ start, ∃ stop, Grpc.Compression.decompressIO .gzip body limit start = .ok (.ok (receipt (echo input) result)) stop) :
    streamHandler scope service got.handle.stream (defaultHeaders s!"127.0.0.1:{client.port}" "Submit") data true false s = .ok (Gzip.response body) c ∧
      got.outcome = .ok result := by
  obtain ⟨start, _, reply, decoder, accepted⟩ := got.checked; obtain ⟨stop, roundtrip⟩ := read start
  obtain ⟨served, _, checked, receiptOk⟩ := submit_default s!"127.0.0.1:{client.port}" got.handle.stream frame parsed called encoded fits roundtrip
  rw [delivered, checked] at decoder; cases decoder; unfold acceptReceipt at receiptOk; split at receiptOk
  · rename_i good; simp only [Method.outcome, good, ite_true, Method.decode, receiptOk] at accepted; exact ⟨served, (Option.some.inj accepted).symm⟩
  · cases receiptOk

/-- The Observe result uses the same retained query on a fresh stream. -/
public theorem Received.observe {expected : Option Hydra.Completion.Key} {result : Observation} (got : Received client .observe input limit)
    (frame : Framed data input s a) (parsed : decodeRequest query input = .ok (id, expected))
    (called : Invoked scope service.observe id expected result a b) (supported : Observe.Representable result)
    (raw : observation (echo input) result b = .ok payload b) (encoded : Grpc.Compression.compressIO .gzip payload b = .ok body c)
    (fits : body.size < 2^32) (delivered : got.response = Gzip.asResponse (Gzip.response body))
    (read : ∀ start, ∃ stop, Grpc.Compression.decompressIO .gzip body limit start = .ok (.ok payload) stop) (bounded : payload.size ≤ limit) (native : limit < 2^64) :
    streamHandler scope service got.handle.stream (defaultHeaders s!"127.0.0.1:{client.port}" "Observe") data true false s = .ok (Gzip.response body) c ∧
      got.outcome = .ok result := by
  obtain ⟨start, _, reply, decoder, accepted⟩ := got.checked; obtain ⟨stop, roundtrip⟩ := read start
  obtain ⟨served, _, checked, good, answer⟩ := observe_default s!"127.0.0.1:{client.port}" got.handle.stream frame parsed called supported raw encoded fits roundtrip bounded native
  rw [delivered, checked] at decoder; cases decoder; simp only [Method.outcome, good, Method.decode, answer] at accepted
  exact ⟨served, (Option.some.inj accepted).symm⟩

/-- The response on this owned stream is the actual completed callback's headers, body and trailers. -/
public def Received.FromCallback {method : Method} (got : Received client method input limit) (scope : Scope) (service : Service) (data : ByteArray) (s c : World) : Prop :=
  ∃ sent, streamHandler scope service got.handle.stream (defaultHeaders s!"127.0.0.1:{client.port}" method.name) data true false s = .ok sent c ∧ got.response = Gzip.asResponse sent

private theorem classify {method route : String} {sent : H2.StreamResponse} {received : H2.Response}
    {authority : String} {stream : UInt32} (framed : Framed data input s a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) = (":path", route))
    (found : findHandler (register scope service) route = some (.clientStream (oneRequest (handle scope decode operation encode))))
    (callback : streamHandler scope service stream (defaultHeaders authority method) data true false s = .ok sent c) (actual : received = Gzip.asResponse sent) :
    (∃ payload b body, Ran scope service route #[input] payload Grpc.Status.ok a b ∧
      Grpc.Compression.compressIO .gzip payload b = .ok body c ∧ received = Gzip.asResponse (Gzip.response body)) ∨
    (∃ status, Ran scope service route #[input] ByteArray.empty status a c ∧ status.code ≠ .ok ∧ received.data = ByteArray.empty ∧ received.trailers = Grpc.Metadata.statusHeaders status) := by
  subst received; rw [dispatch_default authority stream framed path found] at callback
  apply Triple.of_ok callback; unfold streamReply; vcgen
  · rcases UnaryHandlerSpec.handler_status (spec := handleSpec scope decode operation encode)
        (input := input) ‹_› with rfl | ⟨_, rfl⟩
    · simp_all [Grpc.Status.ok, show (Grpc.StatusCode.ok != Grpc.StatusCode.ok) = false by decide]
    · subst sent; subst_vars
      exact .inr ⟨_, ⟨_, found, ‹_›⟩, fun eq => by have hbad : (status.code != .ok) = true := ‹_›; rw [eq] at hbad; exact absurd hbad (by decide), rfl, rfl⟩
  · rcases UnaryHandlerSpec.handler_status (spec := handleSpec scope decode operation encode)
        (input := input) ‹_› with rfl | ⟨_, rfl⟩
    · have henc := ‹Grpc.Message.encodeIO _ .gzip _ = .ok _ _›; have henc0 := henc; unfold Grpc.Message.encodeIO at henc
      obtain ⟨body, _, hcomp, hpure⟩ := EIO.bind_ok henc; obtain ⟨hbody, rfl⟩ := EIO.pure_ok hpure; cases hbody
      have hne : (Grpc.Compression.Algorithm.gzip != Grpc.Compression.Algorithm.identity) = true := by decide
      subst_vars; have hfr := (EST.Out.ok.inj (henc0.symm.trans (Gzip.encoded hcomp))).1; simp only [hne, ↓reduceIte, Nat.toUInt32] at hfr
      exact .inl ⟨_, _, _, ⟨_, found, ‹_›⟩, hcomp, by simp [Gzip.response, Grpc.Compression.Algorithm.name, hne, hfr]⟩
    · simp_all [ByteArray.isEmpty]

open Hydra.Transport.Grpc.Gzip (success encoding readLength extract)

private theorem accepted_gzip {reply : Grpc.CallResult} (checked : unaryResult limit (Gzip.asResponse (Gzip.response body)) u = .ok reply v) :
    reply.status.code = .ok ∧ Grpc.Compression.decompressIO .gzip body limit u = .ok (.ok reply.message) v := by
  have status : Grpc.Client.statusFromHeaders (Gzip.asResponse (Gzip.response body)).headers (Gzip.asResponse (Gzip.response body)).trailers = Grpc.Status.ok := success (body := body)
  have valid : ((headerValues (Gzip.asResponse (Gzip.response body)).headers "grpc-status").isEmpty && headerValues (Gzip.asResponse (Gzip.response body)).trailers "grpc-status" == #[Grpc.Metadata.ascii "0"]) = true := rfl
  have ne : (Bytes.Slice.ofByteArray (Gzip.frame body)).isEmpty = false := by simp [Bytes.Slice.isEmpty, Gzip.size]
  have le : body.size.toUInt32.toNat ≤ body.size := Nat.mod_le _ _
  simp +decide only [unaryResult, unaryBody, status, valid, encoding, Grpc.Status.ok, ↓reduceIte] at checked
  obtain ⟨message, _, read, final⟩ := EIO.bind_ok checked; obtain ⟨rfl, rfl⟩ := EIO.pure_ok final; refine ⟨rfl, ?_⟩
  obtain ⟨_, _, enc, read⟩ := EIO.bind_ok read; obtain ⟨he, rfl⟩ := IO.ofExcept_ok enc; cases he
  simp +decide only [Gzip.asResponse, Gzip.response, ne, Gzip.flag, ↓reduceIte] at read; obtain ⟨_, _, decoded, read⟩ := EIO.bind_ok read
  unfold Grpc.Message.decodeOneIO at decoded
  simp only [Gzip.size, Gzip.flag, readLength, ite_eq_right (show ¬5 + body.size < 5 by omega), ite_eq_right (show ¬5 + body.size < 5 + body.size.toUInt32.toNat by omega)] at decoded
  obtain ⟨out, _, decompressed, wrapped⟩ := EIO.bind_ok decoded
  cases out with
  | error => obtain ⟨h, _⟩ := EIO.pure_ok wrapped; cases h; obtain ⟨_, _, parsed, _⟩ := EIO.bind_ok read; exact False.elim (EIO.throw_ok_absurd (by simpa [IO.ofExcept_eq] using parsed))
  | ok =>
    obtain ⟨h, rfl⟩ := EIO.pure_ok wrapped; cases h; obtain ⟨_, _, parsed, last⟩ := EIO.bind_ok read; obtain ⟨hp, rfl⟩ := IO.ofExcept_ok parsed; cases hp
    split at last; case isFalse => exact False.elim (EIO.throw_bind_ok_absurd last)
    rename_i empty; obtain ⟨rfl, rfl⟩ := EIO.pure_ok last; have size : (Gzip.frame body).size = 5 + body.size := Gzip.size body
    have count : body.size.toUInt32.toNat = body.size := by simp only [Bytes.Slice.isEmpty, Bytes.Slice.sub, Bytes.Slice.ofByteArray, size, Nat.zero_add, beq_iff_eq] at empty; split at empty <;> simp only [Bytes.Slice.size] at empty <;> omega
    rwa [count, extract] at decompressed

variable {method : Method}

/-- Invert the installed dispatch without presuming success, payload or status. -/
public theorem Received.callback (got : Received client method input limit) (framed : Framed data input s a) (delivered : got.FromCallback scope service data s c) :
    (∃ payload b body, Ran scope service ("/hydra.adhoc.v1.BuildIngress/" ++ method.name) #[input] payload Grpc.Status.ok a b ∧
      Grpc.Compression.compressIO .gzip payload b = .ok body c ∧ got.response = Gzip.asResponse (Gzip.response body)) ∨
    (∃ status, Ran scope service ("/hydra.adhoc.v1.BuildIngress/" ++ method.name) #[input] ByteArray.empty status a c ∧
      status.code ≠ .ok ∧ got.response.data = ByteArray.empty ∧ got.response.trailers = Grpc.Metadata.statusHeaders status) := by
  obtain ⟨sent, called, actual⟩ := delivered; cases method
  · exact classify (decode := submission) (operation := service.submit) (encode := encodeReceipt) framed (by decide +kernel) rfl called actual
  · exact classify (decode := query) (operation := service.observe) (encode := observation) framed (by decide +kernel) rfl called actual

private theorem Received.exchange (got : Received client method input limit) (framed : Framed data input s a)
    (delivered : got.FromCallback scope service data s c) {answer : method.Reply} (ok : got.outcome = .ok answer) :
    ∃ payload b body message start stop,
      Ran scope service ("/hydra.adhoc.v1.BuildIngress/" ++ method.name) #[input] payload Grpc.Status.ok a b ∧
      Grpc.Compression.compressIO .gzip payload b = .ok body c ∧ got.response = Gzip.asResponse (Gzip.response body) ∧
      Grpc.Compression.decompressIO .gzip body limit start = .ok (.ok message) stop ∧ method.decode limit input message = some answer := by
  obtain ⟨start, stop, reply, checked, result⟩ := got.checked; rw [ok] at result; unfold Method.outcome at result; split at result
  case isFalse => cases result
  rename_i success; rcases got.callback framed delivered with ⟨payload, b, body, ran, compressed, intact⟩ | ⟨_, _, _, empty, _⟩
  · rw [intact] at checked; refine ⟨payload, b, body, reply.message, start, stop, ran, compressed, intact, (accepted_gzip checked).2, ?_⟩
    cases h : method.decode limit input reply.message <;> rw [h] at result <;> cases result; rfl
  · obtain ⟨_, _, _, decoded, _⟩ := (unaryResult_session checked).resolve_right fun bad => bad.1 ((status_ok_iff _).mp success)
    rw [empty] at decoded; unfold Grpc.Message.decodeOneIO at decoded; rw [ite_eq_left (by decide)] at decoded; obtain ⟨h, _⟩ := EIO.pure_ok decoded; cases h

/-- Safety of successful gzip reads at the two IO boundaries. -/
public def GzipFaithful (limit : Nat) (c : World) : Prop :=
  ∀ {payload b body message start stop}, Grpc.Compression.compressIO .gzip payload b = .ok body c →
    Grpc.Compression.decompressIO .gzip body limit start = .ok (.ok message) stop → message = payload

/-- Invert the exact Submit invocation from a decoded answer to a paired callback. -/
public theorem Received.invoked_submit (got : Received client .submit input limit) (framed : Framed data input s a)
    (delivered : got.FromCallback scope service data s c) (faithful : GzipFaithful limit c) {result : Result} (ok : got.outcome = .ok result) :
    ∃ id build b, decodeRequest submission input = .ok (id, build) ∧ Invoked scope service.submit id build result a b := by
  obtain ⟨payload, b, _, message, _, _, ran, compressed, _, read, decoded⟩ := got.exchange framed delivered ok
  obtain ⟨_, id, build, actual, single, _, parsed, called, encoded⟩ := submit_ok ran rfl; cases single
  cases Option.some.inj ((decodeReceipt_iff.mpr ⟨framed.bounded, (faithful compressed read).trans encoded⟩).symm.trans decoded)
  exact ⟨id, build, b, parsed, called⟩

/-- For a locally representable operation, a decoded Observe result recovers the invoked answer. -/
public theorem Received.invoked_observe (got : Received client .observe input limit) (framed : Framed data input s a)
    (delivered : got.FromCallback scope service data s c) (faithful : GzipFaithful limit c) (native : limit < 2^64)
    (supported : ∀ {id expected actual mid}, decodeRequest query input = .ok (id, expected) → Invoked scope service.observe id expected actual a mid → Observe.Representable actual)
    {result : Observation} (ok : got.outcome = .ok result) :
    ∃ id expected mid, decodeRequest query input = .ok (id, expected) ∧ Invoked scope service.observe id expected result a mid := by
  obtain ⟨payload, _, _, message, _, _, ran, compressed, _, read, decoded⟩ := got.exchange framed delivered ok
  obtain ⟨_, id, expected, actual, mid, single, _, parsed, called, encoded⟩ := observe_ok ran rfl; cases single
  change Observe.decodeAnswer limit input message = some result at decoded; rw [faithful compressed read] at decoded
  have bound : payload.size ≤ limit := by by_contra! large; simp [Observe.decodeAnswer, guard, Nat.not_le.mpr large] at decoded
  cases Option.some.inj ((Observe.roundtrip (supported parsed called) framed.bounded bound native encoded).symm.trans decoded)
  exact ⟨id, expected, mid, parsed, called⟩

end

end Hydra.Controller.BuildIngress.Native
