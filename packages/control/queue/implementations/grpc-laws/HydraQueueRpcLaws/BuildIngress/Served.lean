module

import all Bytes.BE
import all Grpc.Compression
import all Grpc.Metadata
import all Grpc.Server
import HydraCompletionApi.Completion
import HydraFoundationProof.WP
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

private theorem lift_base_apply {ε α : Type} (x : BaseIO α) (s : World) :
    (liftM x : EIO ε α) s = .ok (x s).val (x s).state := by
  cases hx : x s with
  | mk a u =>
    apply Triple.ok_of
    vcgen <;> grind

private theorem pure_bind {ε α β : Type} (a : α) (f : α → EIO ε β) :
    ((pure a : EIO ε α) >>= f) = f a := by
  funext s
  rw [EIO.bind_of_ok _ (pure_apply a s)]

end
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
  refine bind_ok.mpr ⟨.ok payload, b, ?_, pure_apply _ b⟩
  have ok : (operation id command >>= encode (echo input)) a = .ok payload b :=
    bind_ok.mpr ⟨result, b, called.2, encoded⟩
  erw [lift_base_apply, EIO.toBaseIO_eq_ok.mpr ok]

private theorem observation_total {result : Observation} (input : ByteArray)
    (supported : Observe.Representable result) (b : World) :
    ∃ bytes, observation (echo input) result b = .ok bytes b := by
  cases result with
  | absent | keyMismatch => exact ⟨_, pure_apply _ b⟩
  | registered key build decision grant =>
    obtain ⟨_, digest, dec, _⟩ := supported
    cases grant <;> simp only [observation, buildBytes, dec] <;>
      rw [EIO.bind_of_ok _ (pure_apply _ b)] <;> exact ⟨_, pure_apply _ b⟩

open Grpc.Metadata in
/-- A loopback POST without a timeout or an offer of response compression. -/
public def requestHeaders (method : String) : Array Hpack.HeaderField := #[
  methodPost, schemeHttp, ⟨ascii ":authority", ascii "localhost"⟩,
  path "hydra.adhoc.v1.BuildIngress" method, ⟨ascii "content-type", ascii "application/grpc"⟩, teTrailers]

/-- Finished HTTP 200 with one identity-framed payload and OK status trailers. -/
public def successResponse (payload : ByteArray) : H2.StreamResponse :=
  { headers := Grpc.Metadata.http200, body := Grpc.Message.encodeId payload,
    trailers := Grpc.Metadata.statusHeaders Grpc.Status.ok }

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

private theorem reply_status {input : ByteArray} {status : Grpc.Status}
    (got : oneRequest (handle scope decode operation encode) #[input] a = .ok (payload, status) b) :
    status = Grpc.Status.ok ∨ ((status.code != .ok) = true ∧ payload = ByteArray.empty) := by
  rw [oneRequest_singleton] at got
  unfold handle at got
  split at got
  · rw [pure_apply] at got; cases got; exact .inr ⟨rfl, rfl⟩
  cases parsed : decodeRequest decode input with
  | error => rw [parsed] at got; dsimp only at got; rw [pure_apply] at got; cases got; exact .inr ⟨rfl, rfl⟩
  | ok pair =>
    obtain ⟨id, command⟩ := pair
    rw [parsed] at got
    dsimp only at got
    split at got
    case isFalse => rw [pure_apply] at got; cases got; exact .inr ⟨rfl, rfl⟩
    obtain ⟨result, _, _, rest⟩ := bind_ok.mp got
    cases result <;> dsimp only at rest <;> rw [pure_apply] at rest <;> cases rest
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl

private theorem encodeIO_eq (x : ByteArray) (s : World) :
    (Grpc.Message.encodeIO x) s = .ok (Grpc.Message.encodeId x) s := by
  unfold Grpc.Message.encodeIO Grpc.Compression.compressIO
  dsimp only
  rw [EIO.bind_of_ok _ (pure_apply x s)]
  change (pure (Grpc.Message.encodeId x) : IO ByteArray) s = _
  exact pure_apply _ s

private theorem payload_of_body {left right : ByteArray}
    (eq : Grpc.Message.encodeId left = Grpc.Message.encodeId right) : left = right := by
  have unframe (x : ByteArray) :
      (Grpc.Message.encodeId x).data.toList.drop 5 = x.data.toList := by
    change (((ByteArray.empty.push 0 ++ Bytes.BE.u32Bytes x.size.toUInt32) ++ x).data.toList.drop 5) = _
    rw [ByteArray.data_append, Array.toList_append, List.drop_left' (by rfl)]
  have same := congrArg (fun b : ByteArray => b.data.toList.drop 5) eq
  apply ByteArray.ext
  simpa [unframe] using same

private theorem dispatch {method route : String}
    (stream : UInt32) {data input : ByteArray} {s : World}
    (fits : data.size ≤ (register scope service).maxMsgSize + 5)
    (framed : Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray data) true .identity
        Grpc.Message.defaultMaxMsgSize s = .ok (.ok #[input]) a)
    (path : headerAscii (Grpc.Metadata.path "hydra.adhoc.v1.BuildIngress" method) =
      (":path", route))
    (found : findHandler (register scope service) route =
      some (.clientStream (oneRequest (handle scope decode operation encode)))) :
    (Grpc.Server.handlerFor (register scope service) : H2.StreamHandler) stream
        (requestHeaders method) data true false s = .ok (successResponse payload) b ↔
      oneRequest (handle scope decode operation encode) #[input] a = .ok (payload, Grpc.Status.ok) b := by
  have ct : headerAscii ⟨Grpc.Metadata.ascii "content-type", Grpc.Metadata.ascii "application/grpc"⟩ =
      ("content-type", "application/grpc") := by decide +kernel
  have auth : headerAscii ⟨Grpc.Metadata.ascii ":authority", Grpc.Metadata.ascii "localhost"⟩ =
      (":authority", "localhost") := by decide +kernel
  have post : headerAscii Grpc.Metadata.methodPost = (":method", "POST") := by decide +kernel
  have scheme : headerAscii Grpc.Metadata.schemeHttp = (":scheme", "http") := by decide +kernel
  have te : headerAscii Grpc.Metadata.teTrailers = ("te", "trailers") := by decide +kernel
  conv => lhs; lhs; whnf
  simp +decide only [requestHeaders, List.forIn_toArray, List.forIn_cons, List.forIn_nil,
    path, ct, auth, post, scheme, te, pure_bind, ↓reduceIte]
  conv => lhs; lhs; change ((pure (route, "application/grpc", "", "identity", "identity") : IO _) >>= _) s
  rw [EIO.bind_of_ok _ (pure_apply _ s)]
  dsimp only
  simp +decide only [identity_negotiated, found, ite_eq_right (Nat.not_lt.mpr fits), ↓reduceIte]
  constructor
  · intro sent
    obtain ⟨_, _, first, rest⟩ := bind_ok.mp sent
    cases first.symm.trans framed
    obtain ⟨⟨reply, status⟩, mid, got, last⟩ := bind_ok.mp rest
    rcases reply_status got with rfl | ⟨fail, rfl⟩
    · simp +decide only [Grpc.Status.ok] at last
      obtain ⟨_, _, enc, ret⟩ := bind_ok.mp last
      rw [encodeIO_eq] at enc
      cases enc
      rw [pure_apply] at ret
      obtain ⟨same, rfl⟩ := EST.Out.ok.inj ret
      obtain rfl := payload_of_body (congrArg H2.StreamResponse.body same)
      exact got
    · simp +decide only [fail, Bool.true_and, ↓reduceIte] at last
      rw [pure_apply] at last
      obtain ⟨same, rfl⟩ := EST.Out.ok.inj last
      have emptySize := congrArg (fun r : H2.StreamResponse => r.body.size) same
      change ByteArray.empty.size = ((ByteArray.empty.push 0 ++ Bytes.BE.u32Bytes payload.size.toUInt32) ++ payload).size at emptySize
      simp only [ByteArray.size_append, ByteArray.size_push] at emptySize
      omega
  · intro ran
    refine bind_ok.mpr ⟨_, _, framed, ?_⟩
    refine bind_ok.mpr ⟨_, _, ran, ?_⟩
    simp +decide only [Grpc.Status.ok]
    exact bind_ok.mpr ⟨Grpc.Message.encodeId payload, b, encodeIO_eq payload b, pure_apply _ b⟩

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
    (found : findHandler (register scope service) route =
      some (.clientStream (oneRequest (handle scope decode operation encode)))) :
    streamHandler scope service stream (requestHeaders method) data true false s =
      .ok (successResponse payload) b ↔ Ran scope service route #[input] payload Grpc.Status.ok a b := by
  rw [frame.dispatch]
  have fits : data.size ≤ maxRequestBytes + 5 := frame.size ▸ Nat.add_le_add_right frame.bounded 5
  have cap : data.size ≤ (register scope service).maxMsgSize + 5 :=
    fits.trans (show maxRequestBytes + 5 ≤ Grpc.Message.defaultMaxMsgSize + 5 by decide)
  rw [dispatch stream cap frame.decoded path found]
  simp only [Ran, found, Option.some.injEq, Grpc.MethodHandler.clientStream.injEq, exists_eq_left']

/-- The exact identity response identifies the installed Submit handler's
result, including application refusals. -/
public theorem submit_served_iff (stream : UInt32) (frame : Framed data input s a) :
    streamHandler scope service stream (requestHeaders "Submit") data true false s =
      .ok (successResponse payload) b ↔
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" #[input] payload Grpc.Status.ok a b :=
  served (decode := submission) (operation := service.submit) (encode := encodeReceipt)
    stream frame (by decide +kernel) rfl

/-- This callback fixes the encoded observation at the invocation. Recovering
a typed answer from those bytes also requires representability. -/
public theorem observe_served_iff (stream : UInt32) (frame : Framed data input s a) :
    streamHandler scope service stream (requestHeaders "Observe") data true false s =
      .ok (successResponse payload) b ↔
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" #[input] payload Grpc.Status.ok a b :=
  served (decode := query) (operation := service.observe) (encode := observation)
    stream frame (by decide +kernel) rfl

/-- The Submit invocation determines the callback response, including a
refusal. This concerns the server's return, before any socket writes. -/
public theorem submit_served {build : Build} {result : Result} (stream : UInt32)
    (frame : Framed data input s a)
    (parsed : decodeRequest submission input = .ok (id, build))
    (called : Invoked scope service.submit id build result a b) :
    streamHandler scope service stream (requestHeaders "Submit") data true false s =
      .ok (successResponse (receipt (echo input) result)) b := by
  apply (submit_served_iff stream frame).mpr
  exact submit_route.mpr (answered frame.bounded parsed called (pure_apply _ b))

/-- The service read fixes the observation encoded by this callback.
A later invocation with identical input can observe a different state. -/
public theorem observe_served {expected : Option Hydra.Completion.Key} {result : Observation}
    (stream : UInt32) (frame : Framed data input s a)
    (parsed : decodeRequest query input = .ok (id, expected))
    (called : Invoked scope service.observe id expected result a b)
    (supported : Observe.Representable result) :
    ∃ payload, observation (echo input) result b = .ok payload b ∧
      streamHandler scope service stream (requestHeaders "Observe") data true false s =
        .ok (successResponse payload) b := by
  obtain ⟨bytes, encoded⟩ := observation_total input supported b
  refine ⟨bytes, encoded, ?_⟩
  apply (observe_served_iff stream frame).mpr
  exact observe_route.mpr (answered frame.bounded parsed called encoded)

end Hydra.Controller.BuildIngress.Native
