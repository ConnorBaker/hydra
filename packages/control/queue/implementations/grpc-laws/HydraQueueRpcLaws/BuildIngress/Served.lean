module

import all Bytes.BE
import all Grpc.Compression
import all Grpc.Metadata
import all Grpc.Server
import HydraCompletionApi.Completion
public import HydraFoundationProof.WP
public import HydraQueue.BuildIngress
public import HydraQueueRpcLaws.BuildIngress.Grpc
public import HydraQueueRpc.BuildIngress
public import HydraQueueRpc.BuildIngress.Wire
public import HydraTransport.Grpc
import Proto
import all HydraQueueRpc.BuildIngress
import all HydraQueueRpc.BuildIngress.Wire
import all HydraQueueRpcLaws.BuildIngress.Grpc
import all HydraTransport.Grpc
import all Init.Data.String.Legacy

/-! Relate a scoped application invocation to the result of the listener’s
stream callback. The profile here uses an identity-encoded reply. Reaching
the callback and transmitting its return are separate transport questions. -/

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Transport.Grpc
open Hydra.Transport.Grpc.Routes (Ran.of_unique)
open Grpc.Server (headerAscii findHandler)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

variable {scope : Scope} {service : Service} {payload : ByteArray} {a b : World}
  {decode : Array Proto.Wire.Field → Except String α} {operation : Identity → α → IO β}
  {encode : ByteArray → β → IO ByteArray}

private theorem observation_total {result : Observation} (input : ByteArray) (supported : Observe.Representable result) (b : World) :
    ∃ bytes, observation (echo input) result b = .ok bytes b := by
  cases result with
  | absent | keyMismatch => exact ⟨_, EIO.pure_eq _ b⟩
  | registered _ _ _ grant =>
    obtain ⟨_, _, dec, _⟩ := supported
    cases grant <;> simp only [observation, buildBytes, dec] <;> rw [EIO.bind_of_ok _ (EIO.pure_eq _ b)] <;> exact ⟨_, EIO.pure_eq _ b⟩

open Grpc.Metadata in
/-- A loopback POST without a timeout or an offer of response compression. -/
public def requestHeaders (method : String) : Array Hpack.HeaderField := #[
  methodPost, schemeHttp, ⟨ascii ":authority", ascii "localhost"⟩,
  path "hydra.adhoc.v1.BuildIngress" method, ⟨ascii "content-type", ascii "application/grpc"⟩, teTrailers]

/-- Finished HTTP 200 with one identity-framed payload and OK status trailers. -/
public def successResponse (payload : ByteArray) : H2.StreamResponse :=
  { headers := Grpc.Metadata.http200, body := Grpc.Message.encodeId payload, trailers := Grpc.Metadata.statusHeaders Grpc.Status.ok }

private theorem identity_negotiated : Grpc.Compression.negotiate "identity" = .identity := by
  have one : "identity".splitOn "," = ["identity"] := by
    unfold String.splitOn; rw [ite_eq_right (by decide)]
    iterate 8 rw [String.splitOnAux, ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
    rw [String.splitOnAux, ite_eq_left (by decide +kernel)]; decide +kernel
  unfold Grpc.Compression.negotiate; rw [one]; rfl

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

/-- Build the `H2.StreamResponse` emitted by `Grpc.Server.handlerFor` for a given response compression algorithm. -/
public def streamReply (respAlg : Grpc.Compression.Algorithm) (payload : ByteArray) (status : Grpc.Status) : IO H2.StreamResponse := do
  let body ← if status.code != .ok && payload.isEmpty then pure ByteArray.empty else Grpc.Message.encodeIO payload respAlg
  return {
    headers := if respAlg != .identity then Grpc.Metadata.http200.push (Grpc.Metadata.grpcEncoding respAlg.name) else Grpc.Metadata.http200
    body, trailers := Grpc.Metadata.statusHeaders status }

/-- Single header-extraction fold step matching `Grpc.Server.handlerFor`. -/
public def parseHeaderStep (h : Hpack.HeaderField) (acc : String × String × String × String × String) :
    IO (ForInStep (String × String × String × String × String)) := do
  let (n, v) := headerAscii h
  return .yield (if n == ":path" then v else acc.1, if n == "content-type" then v else acc.2.1,
    if n == "grpc-timeout" then v else acc.2.2.1, if n == "grpc-accept-encoding" then v else acc.2.2.2.1,
    if n == "grpc-encoding" then v else acc.2.2.2.2)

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
        IO (ForInStep (String × String × String × String × String)))
      (hf : ∀ h __s, f h __s = parseHeaderStep h __s) :
      (ForIn.forIn headers ("", "", "", "identity", "identity") f : IO _) =
        pure (route, contentType, "", acceptEnc, "identity") := by
    have : f = parseHeaderStep := funext fun h => funext (hf h)
    rwa [this]
  rw [stepEq _ (fun h __s => by unfold parseHeaderStep; dsimp only; split_ifs <;> rfl),
    EIO.bind_of_ok _ (EIO.pure_eq _ s)]; dsimp only
  have ctValid : (contentType.isEmpty || !(contentType == "application/grpc" || contentType.startsWith "application/grpc+" || contentType.startsWith "application/grpc;")) = false := by
    rcases ct with rfl | rfl <;> simp
  rw [maxSize] at fits
  have reqId : (Grpc.Compression.Algorithm.parse? "identity").getD .gzip = .identity := by simp [Grpc.Compression.Algorithm.parse?]
  simp only [ctValid, Bool.false_eq_true, ↓reduceIte, show Grpc.Metadata.parseTimeoutMs "" = none by decide +kernel, alg, found, ite_eq_right (Nat.not_lt.mpr fits), reqId, maxSize]
  rw [EIO.bind_of_ok _ framed]; dsimp only
  cases respAlg <;> simp only [streamReply, pure_bind, show (Grpc.Compression.Algorithm.identity != Grpc.Compression.Algorithm.identity) = false by decide] <;> rfl

private theorem dispatch {method route : String} (stream : UInt32) {data input : ByteArray} {s : World}
    (fits : data.size ≤ (register scope service).maxMsgSize + 5)
    (framed : Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray data) true .identity Grpc.Message.defaultMaxMsgSize s = .ok (.ok #[input]) a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) = (":path", route))
    (found : findHandler (register scope service) route = some (.clientStream (oneRequest (handle scope decode operation encode)))) :
    (Grpc.Server.handlerFor (register scope service) : H2.StreamHandler) stream (requestHeaders method) data true false s = .ok (successResponse payload) b ↔
      oneRequest (handle scope decode operation encode) #[input] a = .ok (payload, Grpc.Status.ok) b := by
  have parsed : ForIn.forIn (requestHeaders method) ("", "", "", "identity", "identity") parseHeaderStep =
      pure (route, "application/grpc", "", "identity", "identity") := by
    simp +decide only [requestHeaders, parseHeaderStep, List.forIn_toArray, List.forIn_cons, List.forIn_nil, path,
      show headerAscii ⟨Grpc.Metadata.ascii "content-type", Grpc.Metadata.ascii "application/grpc"⟩ = ("content-type", "application/grpc") by decide +kernel,
      show headerAscii ⟨Grpc.Metadata.ascii ":authority", Grpc.Metadata.ascii "localhost"⟩ = (":authority", "localhost") by decide +kernel,
      show headerAscii Grpc.Metadata.methodPost = (":method", "POST") by decide +kernel,
      show headerAscii Grpc.Metadata.schemeHttp = (":scheme", "http") by decide +kernel,
      show headerAscii Grpc.Metadata.teTrailers = ("te", "trailers") by decide +kernel, pure_bind, ↓reduceIte]
  rw [dispatch_clientStream stream fits rfl framed found (.inl rfl) identity_negotiated parsed]; constructor
  · intro sent; apply Triple.of_ok sent; unfold streamReply; vcgen <;> simp_all [Grpc.Status.ok]
    · have hbad := congrArg (fun r : H2.StreamResponse => r.body.size) ‹{ headers := _, body := ByteArray.empty, trailers := _ } = successResponse payload›
      change ByteArray.empty.size = ((ByteArray.empty.push 0 ++ Bytes.BE.u32Bytes payload.size.toUInt32) ++ payload).size at hbad
      simp only [ByteArray.size_append, ByteArray.size_push] at hbad; omega
    · have henc := ‹Grpc.Message.encodeIO _ .identity _ = .ok _ _›; rw [encodeIO_eq] at henc; cases henc
      have := payload_of_body (congrArg H2.StreamResponse.body ‹{ headers := _, body := _, trailers := _ } = successResponse payload›)
      subst_vars
      rcases handle_status ‹oneRequest (handle scope decode operation encode) #[input] a = .ok _ _› with rfl | ⟨fail, hmt⟩
      · simp_all [Grpc.Status.ok]
      · have : ByteArray.empty.isEmpty = true := rfl; simp_all
  · intro ran; apply Triple.ok_of; unfold streamReply; vcgen <;>
      simp_all [Grpc.Status.ok, encodeIO_eq, successResponse, show (Grpc.StatusCode.ok != Grpc.StatusCode.ok) = false by decide,
        show (Grpc.Compression.Algorithm.identity != Grpc.Compression.Algorithm.identity) = false by decide]

/-- One uncompressed frame with its exact length prefix and the pinned
deframer's successful singleton result. This records the state at dispatch. -/
public structure Framed (data input : ByteArray) (s a : World) : Prop where
  /-- The request payload fits the ingress limit. -/
  bounded : input.size ≤ maxRequestBytes
  /-- The frame contains exactly the five-byte prefix and this payload. -/
  size : data.size = input.size + 5
  /-- The big-endian length names the full payload. -/
  length : ∃ n, Bytes.BE.readU32 (Bytes.Slice.ofByteArray data) 1 = some n ∧ n.toNat = input.size
  /-- The request has the uncompressed flag. -/
  flag : (Bytes.Slice.ofByteArray data).get! 0 = 0
  /-- The pinned decoder reads exactly one message and reaches the invocation state. -/
  decoded : Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray data) true .identity
    Grpc.Message.defaultMaxMsgSize s = .ok (.ok #[input]) a

variable {data input : ByteArray} {s : World} {id : Identity}

private theorem Framed.dispatch (scope : Scope) (service : Service) (stream : UInt32)
    (headers : Array Hpack.HeaderField) (frame : Framed data input s a) :
    streamHandler scope service stream headers data true false =
      (Grpc.Server.handlerFor (register scope service) : H2.StreamHandler) stream headers data true false := by
  obtain ⟨n, headerSize, length⟩ := frame.length; unfold streamHandler limitUnaryRequest
  simp only [headerSize, Option.any_some, length, decide_eq_false (Nat.not_lt.mpr frame.bounded),
    decide_eq_false (Nat.not_lt.mpr (Nat.add_le_add_right frame.bounded 5)), Bool.false_or, Bool.false_eq_true, ite_false,
    frame.flag, beq_self_eq_true, Bool.and_true, frame.size, ite_true]

private theorem served {method route : String} (stream : UInt32) (frame : Framed data input s a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) = (":path", route))
    (found : findHandler (register scope service) route = some (.clientStream (oneRequest (handle scope decode operation encode)))) :
    streamHandler scope service stream (requestHeaders method) data true false s = .ok (successResponse payload) b ↔
      Ran scope service route #[input] payload Grpc.Status.ok a b := by
  rw [frame.dispatch]
  have cap : data.size ≤ (register scope service).maxMsgSize + 5 :=
    (frame.size ▸ Nat.add_le_add_right frame.bounded 5).trans (show maxRequestBytes + 5 ≤ Grpc.Message.defaultMaxMsgSize + 5 by decide)
  rw [dispatch stream cap frame.decoded path found]
  simp only [Ran, Hydra.Transport.Grpc.Routes.Ran, Hydra.Transport.Grpc.Routes.lookup, found, Option.some.injEq, Grpc.MethodHandler.clientStream.injEq, exists_eq_left']

/-- The exact identity response identifies the installed Submit handler's
result, including application refusals. -/
public theorem submit_served_iff (stream : UInt32) (frame : Framed data input s a) :
    streamHandler scope service stream (requestHeaders "Submit") data true false s = .ok (successResponse payload) b ↔
      Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" #[input] payload Grpc.Status.ok a b :=
  served (decode := submission) (operation := service.submit) (encode := encodeReceipt) stream frame (by decide +kernel) rfl

/-- This callback fixes the encoded observation at the invocation. Recovering
a typed answer from those bytes also requires representability. -/
public theorem observe_served_iff (stream : UInt32) (frame : Framed data input s a) :
    streamHandler scope service stream (requestHeaders "Observe") data true false s = .ok (successResponse payload) b ↔
      Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" #[input] payload Grpc.Status.ok a b :=
  served (decode := query) (operation := service.observe) (encode := observation) stream frame (by decide +kernel) rfl

/-- The Submit invocation determines the callback response, including a
refusal. This concerns the server's return, before any socket writes. -/
public theorem submit_served {build : Build} {result : Result} (stream : UInt32) (frame : Framed data input s a)
    (parsed : decodeRequest submission input = .ok (id, build)) (called : Invoked scope service.submit id build result a b) :
    streamHandler scope service stream (requestHeaders "Submit") data true false s = .ok (successResponse (receipt (echo input) result)) b :=
  (submit_served_iff stream frame).mpr (submit_route.mpr (handle_answered frame.bounded parsed called (EIO.pure_eq _ b)))

/-- The service read fixes the observation encoded by this callback.
A later invocation with identical input can observe a different state. -/
public theorem observe_served {expected : Option Hydra.Completion.Key} {result : Observation} (stream : UInt32) (frame : Framed data input s a)
    (parsed : decodeRequest query input = .ok (id, expected)) (called : Invoked scope service.observe id expected result a b)
    (supported : Observe.Representable result) :
    ∃ payload, observation (echo input) result b = .ok payload b ∧
      streamHandler scope service stream (requestHeaders "Observe") data true false s = .ok (successResponse payload) b :=
  let ⟨bytes, encoded⟩ := observation_total input supported b
  ⟨bytes, encoded, (observe_served_iff stream frame).mpr (observe_route.mpr (handle_answered frame.bounded parsed called encoded))⟩

end

end Hydra.Controller.BuildIngress.Native
