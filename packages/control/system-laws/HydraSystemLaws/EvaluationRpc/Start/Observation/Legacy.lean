module

public import HydraSystemLaws.EvaluationRpc.Start.Observation.Core
import all HydraSystemLaws.EvaluationRpc.Start.Observation.Core
import all HydraEvaluationRpc.Grpc.Start
import all HydraEvaluationRpc.Grpc.Start.Client

/-! Legacy `Start` transport observation laws, specialized from `Observation.Core`. -/

namespace Hydra.Evaluator.Grpc.Start.Legacy

open Hydra.Evaluator.Profiles (Admission Request Service)
open Hydra.Transport.Proto.WireRoundtrip
open Hydra.Evaluator.Grpc.Start.Core
open Hydra.WP Std.WP

export Core (Submission Invocation Received Entry Exchange admission retryObservation)

variable {s t : World} {endpoint : Endpoint}

theorem endpoint_callCheckedBefore_framed {spec : Hydra.Transport.Grpc.UnaryEndpoint} {deadline : Nat}
    {request : ByteArray} {resolve : Hydra.Transport.Grpc.AddressResolver} {result : _root_.Grpc.CallResult}
    (ok : endpoint.callCheckedBefore spec deadline request resolve s = .ok (.ok result) t) :
    Hydra.Transport.Grpc.Framed spec.maxReplyBytes result :=
  Core.endpoint_callCheckedBefore_framed ok

theorem checked_call_ok {call : Endpoint → Nat → ByteArray → IO (Except String _root_.Grpc.CallResult)}
    {deadline : Nat} {bytes : ByteArray} {result : _root_.Grpc.CallResult}
    (ok : call endpoint deadline bytes s = .ok (.ok result) t) :
    (fun x => call endpoint deadline x >>= IO.ofExcept) bytes s = .ok result t :=
  Core.checked_call_ok ok

theorem beginReply_inv {worker : Service} {request : Request}
    {expectedBinding operation : Option ByteArray} {encode : Admission → ByteArray}
    {bytes : ByteArray} {status : _root_.Grpc.Status}
    (ok : beginReply worker request expectedBinding operation encode s = .ok (bytes, status) t) :
    (status.code = .ok → ∃ a, worker.start request expectedBinding operation s = .ok (.ok a) t ∧ encode a = bytes) ∧
    (status.code = .notFound → worker.start request expectedBinding operation s = .ok (.error .unknownProfile) t) ∧
    (status.code = .failedPrecondition →
      worker.start request expectedBinding operation s = .ok (.error .bindingMismatch) t ∨
      worker.start request expectedBinding operation s = .ok (.error .bindingConflict) t) ∧
    (status.code = .unavailable → ∃ cause, worker.start request expectedBinding operation s = .error cause t) :=
  Core.beginReply_inv ok

theorem unknownProfile_heard {i : Invocation} {q : Submission} {prior : Entry}
    (absent : (i.worker.profileBinding? q.request.profile).toOption.join = none) :
    i.heard q prior prior q.logical (.refused .unknownProfile) :=
  Core.unknownProfile_heard absent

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
  have hcode : (match a with | .admitted => (1 : UInt32) | .existing => 2) ≠ 0 := by
    cases a <;> decide
  have hl1 : (Proto.Wire.encodeVarint ByteArray.empty
      (toString q.request.attempt.invocation).toUTF8.size.toUInt64).size ≤ 1 := by
    apply encodeVarint_empty_size_le_of_lt 1 _ _ (by decide)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  have hl2 : (Proto.Wire.encodeVarint ByteArray.empty
      (toString q.request.attempt.number).toUTF8.size.toUInt64).size ≤ 1 := by
    apply encodeVarint_empty_size_le_of_lt 1 _ _ (by decide)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  have hl3 : (Proto.Wire.encodeVarint ByteArray.empty q.request.profile.toUTF8.size.toUInt64).size ≤ 2 := by
    apply encodeVarint_empty_size_le_of_lt 2 _ _ (by decide)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  have hl5' : (Proto.Wire.encodeVarint ByteArray.empty (Nat.toUInt64 32)).size ≤ 1 :=
    encodeVarint_empty_size_le_of_lt 1 _ (by decide) (by decide)
  have h1s : (Proto.Wire.encodeVarint ByteArray.empty (1 : UInt32).toUInt64).size ≤ 1 :=
    encodeVarint_empty_size_le_of_lt 1 _ (by decide) (by decide)
  have h2s : (Proto.Wire.encodeVarint ByteArray.empty (2 : UInt32).toUInt64).size ≤ 1 :=
    encodeVarint_empty_size_le_of_lt 1 _ (by decide) (by decide)
  unfold encodeReply
  rw [startReply_encode_active_eq _ hs1NE hs2NE hkeyNE hcode hopNE]
  simp only [Option.getD_some, ByteArray.size_append, encodeString_size, encodeUInt32_size,
    encodeBytes_size, ByteArray.size_empty, Nat.zero_add,
    encodeKey_size_eq_one 1 .lengthDelimited (by decide),
    encodeKey_size_eq_one 2 .lengthDelimited (by decide),
    encodeKey_size_eq_one 3 .lengthDelimited (by decide),
    encodeKey_size_eq_one 4 .varint (by decide),
    encodeKey_size_eq_one 5 .lengthDelimited (by decide), hopSz]
  change _ ≤ 512
  cases a <;> dsimp only <;> omega

/-- Validated attributed Start inputs and both possible replies round trip
through the pinned protobuf and strict wire codecs without a runtime self-decode. -/
private theorem Submission.codec_of_valid {q : Submission}
    (hbind : q.binding.isEmpty = false)
    (hop : Profiles.validOperation q.operation = true)
    (hkey : Profiles.validKey q.request.profile = true)
    (hsize : q.bytes.size ≤ maxRequestBytes) : q.Codec := by
  obtain ⟨hkeyNE, hkeySz⟩ := validKey_props hkey
  obtain ⟨hopSz, hopNE⟩ := validOperation_props hop
  have hs1NE := toString_uint64_isEmpty q.request.attempt.invocation
  have hs2NE := toString_uint64_isEmpty q.request.attempt.number
  have hs1Sz := toString_uint64_utf8ByteSize_le q.request.attempt.invocation
  have hs2Sz := toString_uint64_utf8ByteSize_le q.request.attempt.number
  have hu32 : UInt32.size = 4294967296 := rfl
  have hu64 : UInt64.size = 18446744073709551616 := rfl
  have hmax : maxRequestBytes = 65536 := rfl
  have hreqEq : q.bytes =
      Proto.Wire.encodeString ByteArray.empty 1 (toString q.request.attempt.invocation) ++
      Proto.Wire.encodeString ByteArray.empty 2 (toString q.request.attempt.number) ++
      Proto.Wire.encodeString ByteArray.empty 3 q.request.profile ++
      Proto.Wire.encodeBytes ByteArray.empty 4 q.binding ++
      Proto.Wire.encodeBytes ByteArray.empty 5 q.operation :=
    startRequest_encode_active_eq _ hs1NE hs2NE hkeyNE hbind hopNE
  have hbindSz32 : q.binding.size < UInt32.size := by
    have : q.binding.size ≤ q.bytes.size := by
      rw [hreqEq]; simp only [ByteArray.size_append, encodeBytes_size]; omega
    omega
  constructor
  · have hstrict := decodeStrict_req5
      (toString q.request.attempt.invocation) (toString q.request.attempt.number)
      q.request.profile q.binding q.operation maxRequestBytes "evaluation start"
      (by rw [hu32]; omega) (by rw [hu32]; omega) (by rw [hu32]; omega) hbindSz32 (by rw [hu32]; omega)
      (by rwa [← hreqEq])
    have hwire := startRequest_decode_encode
      ⟨toString q.request.attempt.invocation, toString q.request.attempt.number,
        q.request.profile, q.binding, q.operation⟩
      (by
        refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
          dsimp only [Hydra.Transport.Proto.ProtoSchema.Fits64Field] <;> omega)
    unfold decodeRequest
    rw [hreqEq, hstrict]
    simp only [bind, Except.bind, pure, Except.pure]
    have hqbytes : q.bytes = hydra_evaluator_v1.StartRequest.encode
        ⟨toString q.request.attempt.invocation, toString q.request.attempt.number,
          q.request.profile, q.binding, q.operation⟩ := rfl
    rw [← hreqEq, hqbytes, hwire]
    have hinv := canonicalUInt64_toString q.request.attempt.invocation "start identifier"
    have hatt := canonicalUInt64_toString q.request.attempt.number "start identifier"
    have hf4 : Proto.Wire.fieldBytes? #[⟨1, .lengthDelimited, (toString q.request.attempt.invocation).toUTF8⟩,
        ⟨2, .lengthDelimited, (toString q.request.attempt.number).toUTF8⟩,
        ⟨3, .lengthDelimited, q.request.profile.toUTF8⟩,
        ⟨4, .lengthDelimited, q.binding⟩, ⟨5, .lengthDelimited, q.operation⟩] 4 = some q.binding := by
      rw [fieldBytes?_cons_skip _ _ 4 (.inl (by intro h; cases h)),
        fieldBytes?_cons_skip _ _ 4 (.inl (by intro h; cases h)),
        fieldBytes?_cons_skip _ _ 4 (.inl (by intro h; cases h))]
      exact fieldBytes?_cons_match _ _ 4 rfl rfl
    have hf5 : Proto.Wire.fieldBytes? #[⟨1, .lengthDelimited, (toString q.request.attempt.invocation).toUTF8⟩,
        ⟨2, .lengthDelimited, (toString q.request.attempt.number).toUTF8⟩,
        ⟨3, .lengthDelimited, q.request.profile.toUTF8⟩,
        ⟨4, .lengthDelimited, q.binding⟩, ⟨5, .lengthDelimited, q.operation⟩] 5 = some q.operation := by
      rw [fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h)),
        fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h)),
        fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h)),
        fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h))]
      exact fieldBytes?_cons_match _ _ 5 rfl rfl
    simp only [hkey, ↓reduceIte, identifier, hinv, hatt, hf4, hf5, hop,
      Option.any_some, Bool.not_false, hbind, Bool.and_self]
  · intro a
    let code : UInt32 := match a with | .admitted => 1 | .existing => 2
    have hcodeNE : code ≠ 0 := by cases a <;> decide
    have hrepEq : encodeReply q.request a (some q.operation) =
        Proto.Wire.encodeString ByteArray.empty 1 (toString q.request.attempt.invocation) ++
        Proto.Wire.encodeString ByteArray.empty 2 (toString q.request.attempt.number) ++
        Proto.Wire.encodeString ByteArray.empty 3 q.request.profile ++
        Proto.Wire.encodeUInt32 ByteArray.empty 4 code ++
        Proto.Wire.encodeBytes ByteArray.empty 5 q.operation :=
      startReply_encode_active_eq _ hs1NE hs2NE hkeyNE hcodeNE hopNE
    have hrepSz := encodeReply_size_le a hkey hop
    have hstrict := decodeStrict_reply5
      (toString q.request.attempt.invocation) (toString q.request.attempt.number)
      q.request.profile code q.operation maxReplyBytes "evaluation start"
      (by rw [hu32]; omega) (by rw [hu32]; omega) (by rw [hu32]; omega) (by rw [hu32]; omega)
      (by rwa [← hrepEq])
    have hwire := startReply_decode_encode
      ⟨toString q.request.attempt.invocation, toString q.request.attempt.number,
        q.request.profile, code, q.operation⟩
      (by
        refine ⟨?_, ?_, ?_, trivial, ?_, trivial⟩ <;>
          dsimp only [Hydra.Transport.Proto.ProtoSchema.Fits64Field] <;> omega)
    unfold decodeReply
    rw [hrepEq, hstrict]
    simp only [bind, Except.bind, pure, Except.pure]
    have hrepEnc : encodeReply q.request a (some q.operation) =
        hydra_evaluator_v1.StartReply.encode
          ⟨toString q.request.attempt.invocation, toString q.request.attempt.number,
            q.request.profile, code, q.operation⟩ := by cases a <;> rfl
    rw [← hrepEq, hrepEnc, hwire]
    have hf5 : Proto.Wire.fieldBytes? #[⟨1, .lengthDelimited, (toString q.request.attempt.invocation).toUTF8⟩,
        ⟨2, .lengthDelimited, (toString q.request.attempt.number).toUTF8⟩,
        ⟨3, .lengthDelimited, q.request.profile.toUTF8⟩,
        ⟨4, .varint, Proto.Wire.encodeVarint ByteArray.empty code.toUInt64⟩,
        ⟨5, .lengthDelimited, q.operation⟩] 5 = some q.operation := by
      rw [fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h)),
        fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h)),
        fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h)),
        fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h))]
      exact fieldBytes?_cons_match _ _ 5 rfl rfl
    simp only [hf5, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    cases a <;> rfl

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
    Except Error Admission → Prop
  | .ok a => Delivered i q endpoint s t → i.applied q (.ok a)
  | .error (.status status) => status.code = .notFound → Delivered i q endpoint s t → i.applied q (.error .unknownProfile)
  | .error (.transport cause) => ∃ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      receive endpoint deadline q.bytes u = .error cause t
  | _ => True

private theorem startAttributed_send {result : Except Error Admission}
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
public theorem observed {result : Except Error Admission}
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

public theorem attributed {result : Except Error Admission}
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

open Hydra.Protocol.AsyncEvaluationStart (transport Envelope)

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
    a = .existing ∧ (transport q.logical (retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)] (.complete 1 .existing) := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨original, effect⟩ := issued codec hidden
  exact ⟨attributed (i := first) cut, ⟨original, effect, start original effect⟩,
    Invocation.retry ((attributed (i := i) run) paired) faithful kept⟩

end Hydra.Evaluator.Grpc.Start.Legacy
