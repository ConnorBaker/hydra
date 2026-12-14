import Batteries.Tactic.OpenPrivate
import Grpc.Server
import HydraCompletionApi.Completion
import HydraFoundation.EST
import HydraQueue.BuildIngress
import HydraQueueLaws.BuildIngress.Grpc
import HydraQueueRpc.BuildIngress
import HydraQueueRpc.BuildIngress.Wire
import HydraTransport.Grpc
import Proto

/-! From a scoped application invocation to the result of the listener's
stream callback. The profile here uses an identity-encoded reply. Reaching
the callback and transmitting its return are separate transport questions. -/

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Transport.Grpc
open private handle register submission query encodeReceipt decodeRequest observation
  buildBytes from HydraQueueRpc.BuildIngress
open private submit_route observe_route from HydraQueueLaws.BuildIngress.Grpc

local notation "World" => ST.Internal.Void IO.RealWorld
variable {scope : Scope} {service : Service} {payload : ByteArray} {a b : World}
  {decode : Array Proto.Wire.Field → Except String α} {operation : Identity → α → IO β}
  {encode : ByteArray → β → IO ByteArray}

private theorem answered {input : ByteArray} {id : Identity} {command : α} {result : β}
    (fits : input.size ≤ maxRequestBytes)
    (parsed : decodeRequest decode input = .ok (id, command))
    (called : Invoked scope operation id command result a b)
    (encoded : encode (echo input) result b = .ok payload b) :
    oneRequest (handle scope decode operation encode) #[input] a =
      .ok (payload, Grpc.Status.ok) b := by
  rw [Hydra.Transport.Grpc.oneRequest_singleton]
  unfold handle
  simp only [ite_eq_right (Nat.not_lt.mpr fits), parsed, called.1, beq_self_eq_true, ite_true]
  refine Hydra.EST.bind_ok.mpr ⟨.ok payload, b, ?_, rfl⟩
  change BaseIO.toEIO (ε := IO.Error) (operation id command >>= encode (echo input)).toBaseIO a = _
  unfold BaseIO.toEIO EIO.toBaseIO
  have ok : (operation id command >>= encode (echo input)) a = .ok payload b :=
    Hydra.EST.bind_ok.mpr ⟨result, b, called.2, encoded⟩
  rw [ok]

private theorem observation_total {result : Observation} (input : ByteArray)
    (supported : Observe.Representable result) (b : World) :
    ∃ bytes, observation (echo input) result b = .ok bytes b := by
  cases result with
  | absent | keyMismatch => exact ⟨_, rfl⟩
  | registered key build decision grant =>
    obtain ⟨_, digest, dec, _⟩ := supported
    cases grant <;> simp only [observation, buildBytes, dec] <;> exact ⟨_, rfl⟩

open Grpc.Metadata in
/-- A loopback POST without a timeout or an offer of response compression. -/
def requestHeaders (method : String) : Array Hpack.HeaderField := #[
  methodPost, schemeHttp, ⟨ascii ":authority", ascii "localhost"⟩,
  path "hydra.adhoc.v1.BuildIngress" method, ⟨ascii "content-type", ascii "application/grpc"⟩, teTrailers]

/-- Finished HTTP 200 with one identity-framed payload and OK status trailers. -/
def successResponse (payload : ByteArray) : H2.StreamResponse :=
  { headers := Grpc.Metadata.http200, body := Grpc.Message.encodeId payload,
    trailers := Grpc.Metadata.statusHeaders Grpc.Status.ok }

open private headerAscii findHandler from Grpc.Server

private theorem identity_negotiated : Grpc.Compression.negotiate "identity" = .identity := by
  have one : "identity".splitOn "," = ["identity"] := by
    unfold String.splitOn
    rw [ite_eq_right (by decide)]
    iterate 8 rw [String.splitOnAux, ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
    rw [String.splitOnAux, ite_eq_left (by decide +kernel)]
    decide +kernel
  unfold Grpc.Compression.negotiate
  rw [one]
  rfl

private theorem dispatch {method route : String} {h : Grpc.Stream.ClientStreamHandler}
    (stream : UInt32) {data input : ByteArray} {s : World}
    (fits : data.size ≤ (register scope service).maxMsgSize + 5)
    (framed : Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray data) true .identity
        Grpc.Message.defaultMaxMsgSize s = .ok (.ok #[input]) a)
    (ran : h #[input] a = .ok (payload, Grpc.Status.ok) b)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) =
      (":path", route))
    (found : findHandler (register scope service) route = some (.clientStream h)) :
    (Grpc.Server.handlerFor (register scope service) : H2.StreamHandler) stream
        (requestHeaders method) data true false s = .ok (successResponse payload) b := by
  have ct : headerAscii ⟨Grpc.Metadata.ascii "content-type", Grpc.Metadata.ascii "application/grpc"⟩ =
      ("content-type", "application/grpc") := by decide +kernel
  have auth : headerAscii ⟨Grpc.Metadata.ascii ":authority", Grpc.Metadata.ascii "localhost"⟩ =
      (":authority", "localhost") := by decide +kernel
  have post : headerAscii Grpc.Metadata.methodPost = (":method", "POST") := by decide +kernel
  have scheme : headerAscii Grpc.Metadata.schemeHttp = (":scheme", "http") := by decide +kernel
  have te : headerAscii Grpc.Metadata.teTrailers = ("te", "trailers") := by decide +kernel
  conv => lhs; whnf
  simp only [requestHeaders, List.forIn_toArray, List.forIn_cons, List.forIn_nil,
    path, ct, auth, post, scheme, te]
  conv => lhs; whnf
  simp only [identity_negotiated, found, ite_eq_right (Nat.not_lt.mpr fits)]
  refine Hydra.EST.bind_ok.mpr ⟨_, _, framed, ?_⟩
  refine Hydra.EST.bind_ok.mpr ⟨#[input], a, rfl, ?_⟩
  refine Hydra.EST.bind_ok.mpr ⟨_, _, ran, ?_⟩
  rfl

/-- One uncompressed frame with its exact length prefix and the pinned
deframer's successful singleton result. This records the state at dispatch. -/
structure Framed (data input : ByteArray) (s a : World) : Prop where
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
  obtain ⟨n, headerSize, length⟩ := frame.length
  unfold streamHandler limitUnaryRequest
  simp only [headerSize, Option.any_some, length, decide_eq_false (Nat.not_lt.mpr frame.bounded),
    decide_eq_false (Nat.not_lt.mpr (Nat.add_le_add_right frame.bounded 5)), Bool.false_or,
    Bool.false_eq_true, ite_false,
    frame.flag, beq_self_eq_true, Bool.and_true, frame.size, ite_true]

private theorem served {method route : String} (stream : UInt32)
    (frame : Framed data input s a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) =
      (":path", route))
    (ran : Ran scope service route #[input] payload Grpc.Status.ok a b) :
    streamHandler scope service stream (requestHeaders method) data true false s =
      .ok (successResponse payload) b := by
  obtain ⟨h, found, ok⟩ := ran
  rw [frame.dispatch]
  have fits : data.size ≤ maxRequestBytes + 5 := frame.size ▸ Nat.add_le_add_right frame.bounded 5
  have cap : data.size ≤ (register scope service).maxMsgSize + 5 :=
    fits.trans (show maxRequestBytes + 5 ≤ Grpc.Message.defaultMaxMsgSize + 5 by decide)
  exact dispatch stream cap frame.decoded ok path found

/-- The Submit invocation determines the callback response, including a
refusal. This concerns the server's return, before any socket writes. -/
theorem submit_served {build : Build} {result : Result} (stream : UInt32)
    (frame : Framed data input s a)
    (parsed : decodeRequest submission input = .ok (id, build))
    (called : Invoked scope service.submit id build result a b) :
    streamHandler scope service stream (requestHeaders "Submit") data true false s =
      .ok (successResponse (receipt (echo input) result)) b := by
  apply served (route := "/hydra.adhoc.v1.BuildIngress/Submit") stream frame (by decide +kernel)
  exact submit_route.mpr (answered frame.bounded parsed called rfl)

/-- The service read fixes the observation encoded by this callback.
A later invocation with identical input can observe a different state. -/
theorem observe_served {expected : Option Hydra.Completion.Key} {result : Observation}
    (stream : UInt32) (frame : Framed data input s a)
    (parsed : decodeRequest query input = .ok (id, expected))
    (called : Invoked scope service.observe id expected result a b)
    (supported : Observe.Representable result) :
    ∃ payload, observation (echo input) result b = .ok payload b ∧
      streamHandler scope service stream (requestHeaders "Observe") data true false s =
        .ok (successResponse payload) b := by
  obtain ⟨bytes, encoded⟩ := observation_total input supported b
  refine ⟨bytes, encoded, ?_⟩
  apply served (route := "/hydra.adhoc.v1.BuildIngress/Observe") stream frame (by decide +kernel)
  exact observe_route.mpr (answered frame.bounded parsed called encoded)

end Hydra.Controller.BuildIngress.Native
