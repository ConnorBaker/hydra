module

public import HydraSystemLaws.EvaluationRpc.Start.Observation.Core
import all HydraSystemLaws.EvaluationRpc.Start.Observation.Core
import all HydraEvaluationRpc.Grpc.Start
import all HydraEvaluationRpc.Grpc.Start.Client

/-! Legacy `Start` transport observation laws, specialized from `Observation.Core`. -/

open Hydra.Transport.Grpc (CallError)

namespace Hydra.Evaluator.Grpc.Start.Legacy

open Hydra.Evaluator.Profiles (Admission Request Service)
open Hydra.Transport.Proto.WireRoundtrip
open Hydra.Evaluator.Grpc.Start.Core
open Hydra.WP Std.WP

variable {s t : World} {endpoint : Endpoint}

private theorem encodeReply_size_le {q : Submission} (a : Admission)
    (hkey : Profiles.validKey q.request.profile = true)
    (hop : Profiles.validOperation q.operation = true) :
    (encodeReply q.request a (some q.operation)).size ≤ maxReplyBytes := by
  obtain ⟨hkeyNE, hkeySz⟩ := validKey_props hkey
  obtain ⟨hopSz, hopNE⟩ := validOperation_props hop
  have hs1NE := toString_uint64_isEmpty q.request.attempt.invocation
  have hs2NE := toString_uint64_isEmpty q.request.attempt.number
  have hs1Sz := toString_uint64_utf8ByteSize_le q.request.attempt.invocation
  have hs2Sz := toString_uint64_utf8ByteSize_le q.request.attempt.number
  have hl1 := varint_size_le_1 (toString q.request.attempt.invocation).toUTF8.size.toUInt64
    (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
  have hl2 := varint_size_le_1 (toString q.request.attempt.number).toUTF8.size.toUInt64
    (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
  have hl3 := varint_size_le_2 q.request.profile.toUTF8.size.toUInt64
    (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
  have hl5' := varint_size_le_1 (Nat.toUInt64 32) (by decide)
  have h1s := varint_size_le_1 (1 : UInt32).toUInt64 (by decide)
  have h2s := varint_size_le_1 (2 : UInt32).toUInt64 (by decide)
  cases a <;>
  · simp only [encodeReply, hydra_evaluator_v1.StartReply.encode,
      Hydra.Transport.Proto.ProtoSchema.MessageIso.encode,
      hydra_evaluator_v1.StartReply.iso, hydra_evaluator_v1.StartReply.schema,
      Hydra.Transport.Proto.ProtoSchema.encodeSchema,
      Hydra.Transport.Proto.ProtoSchema.encodeSchemaAux,
      Hydra.Transport.Proto.ProtoSchema.encodeField,
      Hydra.Transport.Proto.ProtoSchema.shouldEmit,
      Hydra.Transport.Proto.Strict.FieldKind.isDefault,
      Hydra.Transport.Proto.Strict.FieldKind.encodeOne,
      Bool.false_or, Bool.not_false, Option.getD_some,
      hs1NE, hs2NE, hkeyNE, hopNE, ↓reduceIte, show ((1 : UInt32) == 0) = false by decide,
      show ((2 : UInt32) == 0) = false by decide]
    rw [encodeBytes_eq_append _ 5, encodeUInt32_eq_append _ 4,
      encodeString_eq_append _ 3, encodeString_eq_append _ 2]
    simp only [ByteArray.size_append, encodeString_size, encodeUInt32_size,
      encodeBytes_size, ByteArray.size_empty, Nat.zero_add,
      encodeKey_size_eq_one 1 .lengthDelimited (by decide),
      encodeKey_size_eq_one 2 .lengthDelimited (by decide),
      encodeKey_size_eq_one 3 .lengthDelimited (by decide),
      encodeKey_size_eq_one 4 .varint (by decide),
      encodeKey_size_eq_one 5 .lengthDelimited (by decide), hopSz]
    change _ ≤ 512
    omega

/-- Validated attributed Start inputs and both possible replies round trip
through the pinned protobuf and canonical wire codecs without a runtime self-decode. -/
private theorem Submission.codec_of_valid {q : Submission}
    (hbind : q.binding.isEmpty = false)
    (hop : Profiles.validOperation q.operation = true)
    (hkey : Profiles.validKey q.request.profile = true)
    (hsize : q.bytes.size ≤ maxRequestBytes) : q.Codec := by
  have ⟨hkeyNE, _⟩ := validKey_props hkey
  have ⟨_, hopNE⟩ := validOperation_props hop
  constructor
  · let reqMsg : hydra_evaluator_v1.StartRequest :=
      ⟨toString q.request.attempt.invocation, toString q.request.attempt.number,
        q.request.profile, q.binding, q.operation⟩
    have hcanon := Hydra.Transport.Proto.Strict.decodeCanonical_encode
      (message := "noncanonical evaluation start request")
      (startRequest_decode_encode reqMsg (Nat.lt_of_le_of_lt hsize (by decide)))
    unfold decodeRequest
    change (do
      unless q.bytes.size ≤ maxRequestBytes do throw "evaluation start request exceeds its size limit"
      let wire ← Hydra.Transport.Proto.Strict.decodeCanonical
        hydra_evaluator_v1.StartRequest.decode hydra_evaluator_v1.StartRequest.encode
        (hydra_evaluator_v1.StartRequest.encode reqMsg) "noncanonical evaluation start request"
      unless Profiles.validKey wire.profile do throw "invalid evaluation profile key"
      let request : Request := ⟨⟨← identifier wire.invocation, ← identifier wire.attempt⟩, wire.profile⟩
      let expectedBinding := if wire.expected_binding.isEmpty then none else some wire.expected_binding
      let operation := if wire.operation.isEmpty then none else some wire.operation
      if let some token := operation then
        unless Profiles.validOperation token && expectedBinding.isSome do
          throw "attributed evaluation start requires a registration token and an expected profile binding"
      return (request, expectedBinding, operation)) = _
    simp only [hsize, ↓reduceIte, hcanon, bind, Except.bind, pure, Except.pure, reqMsg, hkey,
      identifier, canonicalUInt64_toString, hbind, hopNE, Bool.false_eq_true, hop,
      Option.isSome_some, Bool.and_self]
  · intro a
    have hrepSz : (encodeReply q.request a (some q.operation)).size ≤ maxReplyBytes :=
      encodeReply_size_le a hkey hop
    cases a
    · simp only [encodeReply, Option.getD_some] at hrepSz ⊢
      let repMsg : hydra_evaluator_v1.StartReply :=
        ⟨toString q.request.attempt.invocation, toString q.request.attempt.number,
          q.request.profile, 1, q.operation⟩
      have hwire := startReply_decode_encode repMsg (Nat.lt_of_le_of_lt hrepSz (by decide))
      unfold decodeReply
      simp only [encodeReply, Option.getD_some, hrepSz, ↓reduceIte, hwire, bind, Except.bind,
        decodeAdmission, hkeyNE, Option.all_some, hopNE, Bool.not_false, beq_self_eq_true, Bool.and_self,
        pure, Except.pure, repMsg]
    · simp only [encodeReply, Option.getD_some] at hrepSz ⊢
      let repMsg : hydra_evaluator_v1.StartReply :=
        ⟨toString q.request.attempt.invocation, toString q.request.attempt.number,
          q.request.profile, 2, q.operation⟩
      have hwire := startReply_decode_encode repMsg (Nat.lt_of_le_of_lt hrepSz (by decide))
      unfold decodeReply
      simp only [encodeReply, Option.getD_some, hrepSz, ↓reduceIte, hwire, bind, Except.bind,
        decodeAdmission, hkeyNE, Option.all_some, hopNE, Bool.not_false, beq_self_eq_true, Bool.and_self,
        pure, Except.pure, repMsg]

/-- Either this client rejected its own input or this particular request
and both possible replies round trip through the pinned codecs. -/
public theorem submission_codec {q : Submission} {result}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok result t) :
    q.Codec ∨ ∃ message, result = .error (.invalidRequest message) := by
  apply Triple.of_ok run; unfold startAttributedOn startModeOn startAttributedImpl
  set_option experimental.vcgen true in vcgen
  all_goals first
    | (subst_vars; exact .inr ⟨_, rfl⟩)
    | (exact .inl (Submission.codec_of_valid (by simp_all) (by simp_all) (by simp_all)
        (Nat.le_of_not_lt ‹_›)))

/-- Match the checked response to this invocation externally. -/
public def Delivered (i : Invocation) (q : Submission) (endpoint : Endpoint) (s t : World) : Prop :=
  ∀ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    Hydra.Transport.Grpc.PairedUnary (fun bytes => receive endpoint deadline bytes >>= IO.ofExcept)
      (handleOne i.worker) q.bytes u t i.initial i.final

variable {i : Invocation} {q : Submission}

private theorem handled {bytes : ByteArray} {status : _root_.Grpc.Status} (codec : q.Codec)
    (run : handleOne i.worker q.bytes i.initial = .ok (bytes, status) i.final) :
    (status.code = .ok → ∃ a, i.applied q (.ok a) ∧ encodeReply q.request a (some q.operation) = bytes) ∧
    (status.code = .notFound → i.applied q (.error .unknownProfile)) := by
  unfold handleOne at run; simp only [codec.1] at run
  have h := beginReply_inv run; exact ⟨h.1, h.2.1⟩

/-- Attribute an admission issued by the handler even if no caller heard it. -/
public theorem issued {bytes : ByteArray} (codec : q.Codec)
    (run : handle i.worker #[q.bytes] i.initial = .ok (bytes, .ok) i.final) :
    ∃ a, i.applied q (.ok a) := by
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton] at run
  obtain ⟨a, effect, _⟩ := (handled codec run).1 rfl; exact ⟨a, effect⟩

/-- Attribution of a checked admission, a routed unknown-profile refusal,
or the unsuccessful physical call itself. Other errors remain unclassified. -/
public def Result (i : Invocation) (q : Submission) (endpoint : Endpoint) (s t : World) :
    Except CallError Admission → Prop
  | .ok a => Delivered i q endpoint s t → i.applied q (.ok a)
  | .error (.status status) => status.code = .notFound → Delivered i q endpoint s t → i.applied q (.error .unknownProfile)
  | .error (.transport cause) => ∃ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      receive endpoint deadline q.bytes u = .error cause t
  | _ => True

private theorem startAttributed_send {result : Except CallError Admission}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok result t) :
    (∃ msg, result = .error (.invalidRequest msg)) ∨
    q.Codec ∧ ∃ deadline u, endpoint.deadline s = .mk deadline u ∧
      Hydra.Transport.Grpc.receiveChecked (receive endpoint deadline q.bytes)
        (decodeReply q.request (some q.operation)) u = .ok result t := by
  apply Triple.of_ok run; unfold startAttributedOn startModeOn startAttributedImpl send
  set_option experimental.vcgen true in vcgen
  all_goals first
    | (subst_vars; exact .inl ⟨_, rfl⟩)
    | (subst_vars
       exact .inr ⟨Submission.codec_of_valid (by simp_all) (by simp_all) (by simp_all)
         (Nat.le_of_not_lt ‹_›), _, _, ‹_›, ‹_›⟩)

/-- A transport error witnesses the attempted call without certifying any effect.
A matched checked response traces back to the service on the original input. -/
public theorem observed {result : Except CallError Admission}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok result t) :
    Received endpoint (fun d => receive endpoint d q.bytes) 512 (decodeReply q.request (some q.operation)) s t result ∧
    Result i q endpoint s t result := by
  rcases startAttributed_send run with ⟨_, rfl⟩ | ⟨codec, deadline, u, clock, rest⟩
  · exact ⟨trivial, trivial⟩
  have hclock : (liftM endpoint.deadline : IO Nat) s = .ok deadline u := BaseIO.toEIO_eq_ok.mpr clock
  simpa [Received, legacySpec, maxReplyBytes] using
    Core.receiveChecked_observed (call := fun d => receive endpoint d q.bytes)
      endpoint_callCheckedBefore_framed hclock rest (R := Result i q endpoint s t)
      (onOk := by
        rintro a result rfl received code ok paired
        obtain ⟨_, run, good'⟩ := (paired _ _ hclock).handler_ok (checked_call_ok received) code
        obtain ⟨a', effect, eq⟩ := (handled codec run).1 good'; rw [← eq, codec.2] at ok; cases ok; exact effect)
      (onStatus := by
        rintro status result rfl received rfl codeNe _ statusCode paired
        obtain ⟨_, run, same, _⟩ := (paired _ _ hclock).refusal (checked_call_ok received) codeNe
        exact (handled codec run).2 (same.trans statusCode))
      (onTransport := by rintro cause rfl err; exact ⟨_, _, hclock, err⟩)
      (onOther := by rintro msg (rfl | rfl) <;> trivial)

public theorem attributed {result : Except CallError Admission}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok result t) :
    Result i q endpoint s t result := (observed (i := i) run).2

/-- A checked positive reply identifies the exact service application and
configured binding. Its journal interpretation belongs to the provider. -/
public theorem accepted {prior : Entry} {a : Admission}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.ok a) t)
    (paired : Delivered i q endpoint s t) (faithful : i.Faithful q prior) :
    let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
    i.applied q (.ok a) ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
    i.heard q prior after q.logical (.accepted (admission a)) ∧
    Exchange i q prior after (.accepted (admission a)) :=
  Invocation.exchange ((attributed (i := i) run) paired) faithful

open Hydra.Protocol.AsyncEvaluationStart (dispatch Envelope)

/-- A transport error, followed by an exact retry. If the first handler
actually succeeded and its journal entry survived, a matched second success
must be replay. -/
public theorem retry {old : Endpoint} {x y : World} {cause : IO.Error} {bytes : ByteArray}
    {first : Invocation} {initial prior : Entry} {a : Admission}
    (cut : startAttributedOn old q.request q.binding q.operation x = .ok (.error (.transport cause)) y)
    (hidden : handle first.worker #[q.bytes] first.initial = .ok (bytes, .ok) first.final)
    (start : first.Faithful q initial)
    (kept : Hydra.Evaluation.Prelaunch.Extends (Hydra.Evaluation.Prelaunch.begin initial q.source).2 prior)
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.ok a) t)
    (paired : Delivered i q endpoint s t) (faithful : i.Faithful q prior) :
    (∃ deadline u, (liftM old.deadline : IO Nat) x = .ok deadline u ∧ receive old deadline q.bytes u = .error cause y) ∧
    (∃ hidden, first.applied q (.ok hidden) ∧
      (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = Profiles.Service.decision hidden) ∧
    a = .existing ∧ (dispatch.transport q.logical (retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)] (.complete 1 .existing) := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨original, effect⟩ := issued codec hidden
  exact ⟨attributed (i := first) cut, ⟨original, effect, start original effect⟩,
    Invocation.retry ((attributed (i := i) run) paired) faithful kept⟩

end Hydra.Evaluator.Grpc.Start.Legacy
