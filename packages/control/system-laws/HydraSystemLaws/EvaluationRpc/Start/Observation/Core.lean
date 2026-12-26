module

public import HydraTransportLaws.Grpc.Unary
public import HydraTransportLaws.Proto.WireRoundtrip
public import HydraTransportLaws.Proto.StrictRoundtrip
public import HydraTransportLaws.Proto.ProtoSchema
public import HydraTransportLaws.Proto.ProtoSchema.MessageIso
public import HydraTransportLaws.Proto.Strict
public import HydraEvaluationRpc.Grpc.Start
public import HydraFoundationProof.WP
public import HydraEvaluationLaws.Prelaunch
public import HydraEvaluationApi.Prelaunch
public import HydraSystemLaws.Profiles.ManagedObservation
public import HydraEvaluationSession.Protocol.AsyncEvaluationStart
public import HydraAdmissionRpc.Shard.Calls
public import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
public import HydraEvaluationLaws.Remote.Poll
import all HydraEvaluationApi.Prelaunch
import all HydraEvaluationApi.Profiles.Binding
import all HydraEvaluationApi.JournalAuthority
import all HydraEvaluationLaws.Prelaunch
import all Init.Data.String.TakeDrop
import all Init.Data.String.Defs
import all Init.Data.String.Slice.Pattern
import all Init.Data.String.Basic
import all HydraEvaluationRpc.Grpc.Endpoint
import all HydraEvaluationRpc.Grpc.Start
import all HydraEvaluationRpc.Grpc.Start.Client
import all HydraEvaluationSession.Protocol.EvaluationStart
import all HydraIngestion.Remote
import all HydraEvaluationLaws.Remote.Poll
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmissionRpc.Shard.Calls
import all HydraAdmissionRpc.RemoteEvaluationWork.Grpc

/-! Shared wire round-trip laws (via `ProtoSchema`), server-callback inversions,
client observation decomposition, and logical exchange projections for legacy
and authority-qualified `Start` calls. -/

namespace Hydra.Evaluator.Grpc.Start.Core

open Hydra.Evaluator.Profiles (Admission Request Service)
open Hydra.Transport.Proto.ProtoSchema
open Hydra.Transport.Proto.WireRoundtrip
open Hydra.WP Std.WP

variable {s t : World} {endpoint : Endpoint}

theorem of_lift {α : Type} {x : IO α} {a : Except IO.Error α}
    (seen : (liftM x.toBaseIO : IO _) s = .ok a t) :
    x s = (match a with | .ok b => .ok b t | .error e => .error e t) := by
  cases a <;> [exact EIO.toBaseIO_eq_error.mp (EIO.lift_BaseIO_ok seen); exact EIO.lift_toBaseIO_ok seen]

theorem endpoint_callCheckedBefore_framed {spec : Hydra.Transport.Grpc.UnaryEndpoint} {deadline : Nat}
    {request : ByteArray} {resolve : Hydra.Transport.Grpc.AddressResolver} {result : _root_.Grpc.CallResult}
    (ok : endpoint.callCheckedBefore spec deadline request resolve s = .ok (.ok result) t) :
    Hydra.Transport.Grpc.Framed spec.maxReplyBytes result := by
  unfold Endpoint.callCheckedBefore at ok; obtain ⟨_, _, _, sent⟩ := EIO.bind_ok ok
  exact Hydra.Transport.Grpc.UnaryEndpoint.callCheckedBefore_framed sent

theorem checked_call_ok {call : Endpoint → Nat → ByteArray → IO (Except String _root_.Grpc.CallResult)}
    {deadline : Nat} {bytes : ByteArray} {result : _root_.Grpc.CallResult}
    (ok : call endpoint deadline bytes s = .ok (.ok result) t) :
    (fun x => call endpoint deadline x >>= IO.ofExcept) bytes s = .ok result t := by
  dsimp only; rw [EIO.bind_of_ok _ ok, IO.ofExcept_ok_eq, EIO.pure_eq]

/-! ### Validation & key-size helpers -/

theorem validKey_props {key : String} (h : Profiles.validKey key = true) :
    key.isEmpty = false ∧ key.toUTF8.size ≤ 256 := by
  unfold Profiles.validKey at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  refine ⟨?_, h.2⟩
  rw [Bool.eq_false_iff]
  intro he
  have hk : key = "" := String.isEmpty_iff.mp he
  subst hk
  have htrim : ("".trimAscii).isEmpty = true := by
    have h1 : "".trimAscii.str = "" := by
      simp [String.trimAscii, String.Slice.trimAscii, String.Slice.trimAsciiStart,
        String.Slice.trimAsciiEnd, String.Slice.dropWhile, String.Slice.dropEndWhile]
    have h2 : "".trimAscii.endExclusive.offset.byteIdx ≤ "".trimAscii.str.utf8ByteSize :=
      "".trimAscii.endExclusive.offset_le_rawEndPos
    have h3 : "".trimAscii.str.utf8ByteSize = 0 := by
      have := congrArg String.utf8ByteSize h1
      simpa using this
    have hle : "".trimAscii.endExclusive.offset.byteIdx ≤ 0 := by omega
    simp [String.Slice.isEmpty, String.Slice.utf8ByteSize, String.Pos.Raw.byteDistance]
    omega
  rw [htrim] at h
  cases h.1

theorem validOperation_props {op : ByteArray} (h : Profiles.validOperation op = true) :
    op.size = 32 ∧ op.isEmpty = false := by
  have hs : op.size = 32 := by simpa [Profiles.validOperation] using h
  refine ⟨hs, ?_⟩
  rw [Bool.eq_false_iff]
  intro he
  have h0 : op.size = 0 := by simpa [ByteArray.isEmpty] using he
  omega

theorem validAuthority_isEmpty {auth : String} (h : JournalAuthority.valid auth = true) :
    auth.isEmpty = false := by
  unfold JournalAuthority.valid at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [Bool.eq_false_iff]
  intro he
  have ha : auth = "" := String.isEmpty_iff.mp he
  subst ha
  have hlen : (0 : Nat) = JournalAuthority.marker.length + 64 := h.1.2
  omega

theorem encodeKey_size_eq_one (field : Nat) (wt : Proto.Wire.WireType)
    (h : ((field <<< 3) + wt.toNat) < 128) :
    (Proto.Wire.encodeKey ByteArray.empty field wt).size = 1 := by
  unfold Proto.Wire.encodeKey
  have hlt : (((field <<< 3) + wt.toNat).toUInt64) < 0x80 := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
    exact h
  rw [Proto.Wire.encodeVarint, dite_eq_left hlt]
  rfl

/-! ### `MessageIso`-driven wire round-trips for Start and StartAtAuthority -/

theorem startRequest_decode_encode (m : hydra_evaluator_v1.StartRequest)
    (hsize : (hydra_evaluator_v1.StartRequest.encode m).size < UInt64.size) :
    hydra_evaluator_v1.StartRequest.decode (hydra_evaluator_v1.StartRequest.encode m) = .ok m :=
  hydra_evaluator_v1.StartRequest.iso.decode_encode m (fun _ => rfl) ⟨by decide, by decide⟩ hsize

theorem startReply_decode_encode (m : hydra_evaluator_v1.StartReply)
    (hsize : (hydra_evaluator_v1.StartReply.encode m).size < UInt64.size) :
    hydra_evaluator_v1.StartReply.decode (hydra_evaluator_v1.StartReply.encode m) = .ok m :=
  hydra_evaluator_v1.StartReply.iso.decode_encode m (fun _ => rfl) ⟨by decide, by decide⟩ hsize

theorem startAtAuthorityRequest_decode_encode (m : hydra_evaluator_v1.StartAtAuthorityRequest)
    (hsize : (hydra_evaluator_v1.StartAtAuthorityRequest.encode m).size < UInt64.size) :
    hydra_evaluator_v1.StartAtAuthorityRequest.decode
      (hydra_evaluator_v1.StartAtAuthorityRequest.encode m) = .ok m :=
  hydra_evaluator_v1.StartAtAuthorityRequest.iso.decode_encode m (fun _ => rfl) ⟨by decide, by decide⟩ hsize

theorem startRequest_encode_active_eq (m : hydra_evaluator_v1.StartRequest)
    (h1 : m.invocation.isEmpty = false) (h2 : m.attempt.isEmpty = false)
    (h3 : m.profile.isEmpty = false) (h4 : m.expected_binding.isEmpty = false)
    (h5 : m.operation.isEmpty = false) :
    hydra_evaluator_v1.StartRequest.encode m =
      Proto.Wire.encodeString ByteArray.empty 1 m.invocation ++
      Proto.Wire.encodeString ByteArray.empty 2 m.attempt ++
      Proto.Wire.encodeString ByteArray.empty 3 m.profile ++
      Proto.Wire.encodeBytes ByteArray.empty 4 m.expected_binding ++
      Proto.Wire.encodeBytes ByteArray.empty 5 m.operation := by
  simp only [hydra_evaluator_v1.StartRequest.encode, MessageIso.encode,
    hydra_evaluator_v1.StartRequest.iso, hydra_evaluator_v1.StartRequest.schema,
    encodeSchema, encodeSchemaAux, encodeField, shouldEmit, Bool.false_or,
    ScalarKind.isDefault, ScalarKind.encodeOne, h1, h2, h3, h4, h5, Bool.not_false, ↓reduceIte]
  rw [encodeBytes_eq_append _ 5, encodeBytes_eq_append _ 4,
    encodeString_eq_append _ 3, encodeString_eq_append _ 2]

theorem startReply_encode_active_eq (m : hydra_evaluator_v1.StartReply)
    (h1 : m.invocation.isEmpty = false) (h2 : m.attempt.isEmpty = false)
    (h3 : m.profile.isEmpty = false) (h4 : m.admission ≠ 0)
    (h5 : m.operation.isEmpty = false) :
    hydra_evaluator_v1.StartReply.encode m =
      Proto.Wire.encodeString ByteArray.empty 1 m.invocation ++
      Proto.Wire.encodeString ByteArray.empty 2 m.attempt ++
      Proto.Wire.encodeString ByteArray.empty 3 m.profile ++
      Proto.Wire.encodeUInt32 ByteArray.empty 4 m.admission ++
      Proto.Wire.encodeBytes ByteArray.empty 5 m.operation := by
  have hbeq : (m.admission == 0) = false := beq_false_of_ne h4
  simp only [hydra_evaluator_v1.StartReply.encode, MessageIso.encode,
    hydra_evaluator_v1.StartReply.iso, hydra_evaluator_v1.StartReply.schema,
    encodeSchema, encodeSchemaAux, encodeField, shouldEmit, Bool.false_or,
    ScalarKind.isDefault, ScalarKind.encodeOne, h1, h2, h3, hbeq, h5, Bool.not_false, ↓reduceIte]
  rw [encodeBytes_eq_append _ 5, encodeUInt32_eq_append _ 4,
    encodeString_eq_append _ 3, encodeString_eq_append _ 2]

theorem decodeAuthorityRequest_encode_of_valid {id : JournalAuthority.Id}
    {attempt : Journal.Attempt} {profile : String} {binding operation : ByteArray}
    (hsize : (Authority.encode id ⟨attempt, profile, binding, operation⟩).size ≤
      Wire.maxAuthorityRequestBytes) :
    Authority.decodeRequest (Authority.encode id ⟨attempt, profile, binding, operation⟩) =
      .ok (id.val, ⟨attempt, profile, binding, operation⟩) := by
  let msg : hydra_evaluator_v1.StartAtAuthorityRequest :=
    ⟨toString attempt.invocation, toString attempt.number, profile, binding, operation, id.val⟩
  have hrt := startAtAuthorityRequest_decode_encode msg (Nat.lt_of_le_of_lt hsize (by decide))
  have hcanon := Hydra.Transport.Proto.Strict.decodeCanonical_encode
    (message := "noncanonical authority start request") hrt
  unfold Authority.decodeRequest Authority.encode
  change (do
    let wire ← Hydra.Transport.Proto.Strict.decodeCanonical
      hydra_evaluator_v1.StartAtAuthorityRequest.decode
      hydra_evaluator_v1.StartAtAuthorityRequest.encode
      (hydra_evaluator_v1.StartAtAuthorityRequest.encode msg)
      "noncanonical authority start request"
    return (wire.authority, Prelaunch.Request.mk
      (Journal.Attempt.mk (← identifier wire.invocation) (← identifier wire.attempt))
      wire.profile wire.expected_binding wire.operation)) = _
  rw [hcanon]
  simp only [bind, Except.bind, pure, Except.pure, identifier, msg,
    canonicalUInt64_toString attempt.invocation "start identifier",
    canonicalUInt64_toString attempt.number "start identifier"]

theorem varint_size_le_1 (v : UInt64) (hv : v.toNat < 128) :
    (Proto.Wire.encodeVarint ByteArray.empty v).size ≤ 1 :=
  encodeVarint_empty_size_le_of_lt 1 v (by simpa using hv) (by decide)

theorem varint_size_le_2 (v : UInt64) (hv : v.toNat < 16384) :
    (Proto.Wire.encodeVarint ByteArray.empty v).size ≤ 2 :=
  encodeVarint_empty_size_le_of_lt 2 v (by simpa using hv) (by decide)

/-! ### Shared server inversion & receiveChecked observation -/

theorem beginReply_inv {worker : Service} {request : Request}
    {expectedBinding operation : Option ByteArray} {encode : Admission → ByteArray}
    {bytes : ByteArray} {status : _root_.Grpc.Status}
    (ok : beginReply worker request expectedBinding operation encode s = .ok (bytes, status) t) :
    (status.code = .ok → ∃ a, worker.start request expectedBinding operation s = .ok (.ok a) t ∧ encode a = bytes) ∧
    (status.code = .notFound → worker.start request expectedBinding operation s = .ok (.error .unknownProfile) t) ∧
    (status.code = .failedPrecondition →
      worker.start request expectedBinding operation s = .ok (.error .bindingMismatch) t ∨
      worker.start request expectedBinding operation s = .ok (.error .bindingConflict) t) ∧
    (status.code = .unavailable → ∃ cause, worker.start request expectedBinding operation s = .error cause t) := by
  unfold beginReply at ok; obtain ⟨res, _, seen, rest⟩ := EIO.bind_ok ok; have effect := of_lift seen
  rcases res with cause | (reason | a)
  · obtain ⟨h1, h2⟩ := EIO.pure_ok rest; cases h1; cases h2
    refine ⟨?_, ?_, ?_, fun _ => ⟨_, effect⟩⟩ <;> intro h <;> cases h
  · cases reason <;> obtain ⟨h1, h2⟩ := EIO.pure_ok rest <;> cases h1 <;> cases h2 <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
    · exact effect
    · exact .inl effect
    · exact .inr effect
  · obtain ⟨h1, h2⟩ := EIO.pure_ok rest; cases h1; cases h2
    refine ⟨fun _ => ⟨_, effect, rfl⟩, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- A single attributed submission, shared by both attempts when a caller retries. -/
public structure Submission where
  /-- Attempt and configured profile name. -/
  request : Request
  /-- Profile precondition. The legacy reply does not echo it. -/
  binding : ByteArray
  /-- Registration token echoed by the reply. -/
  operation : ByteArray

/-- Serialized payload submitted by the attributed legacy client. -/
public def Submission.bytes (q : Submission) :=
  Legacy.encode q.request (some q.binding) (some q.operation)

/-- The request and successful replies survive the protobuf round trip for this input. -/
public def Submission.Codec (q : Submission) : Prop :=
  Legacy.decodeRequest q.bytes = .ok (q.request, some q.binding, some q.operation) ∧
  ∀ a, Legacy.decodeReply q.request (some q.operation)
    (Legacy.encodeReply q.request a (some q.operation)) = .ok a

/-- One complete server invocation, associated externally with its corresponding caller. -/
public structure Invocation where
  /-- The routed service. -/
  worker : Service
  /-- Service input token, independent of the client's tokens. -/
  initial : World
  /-- Service output token. -/
  final : World

/-- The actual service invocation for the submitted command. -/
public def Invocation.applied (i : Invocation) (q : Submission)
    (result : Except Profiles.Refusal Admission) :=
  i.worker.start q.request (some q.binding) (some q.operation) i.initial = .ok result i.final

/-- The response consumed on this attempt, independently of its origin. -/
public def Received {α : Type} (endpoint : Endpoint)
    (call : Nat → IO (Except String _root_.Grpc.CallResult))
    (limit : Nat) (decode : ByteArray → Except String α) (s t : World) : Except Error α → Prop
  | .ok value => ∃ deadline u result, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      call deadline u = .ok (.ok result) t ∧ Hydra.Transport.Grpc.Framed limit result ∧
      result.status.code = .ok ∧ decode result.message = .ok value
  | .error (.status status) => ∃ deadline u result, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      call deadline u = .ok (.ok result) t ∧ Hydra.Transport.Grpc.Framed limit result ∧
      result.status = status ∧ status.code ≠ .ok
  | .error (.invalidReply message) => ∃ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      (call deadline u = .ok (.error message) t ∨ ∃ result, call deadline u = .ok (.ok result) t ∧
        Hydra.Transport.Grpc.Framed limit result ∧ result.status.code = .ok ∧ decode result.message = .error message)
  | _ => True

theorem receiveChecked_observed {α : Type} {limit : Nat}
    {call : Nat → IO (Except String _root_.Grpc.CallResult)}
    (framed_of : ∀ {d result u v}, call d u = .ok (.ok result) v → Hydra.Transport.Grpc.Framed limit result)
    {decode : ByteArray → Except String α} {answer : Except Error α} {deadline : Nat} {u t : World}
    {R : Except Error α → Prop} (clock : (liftM endpoint.deadline : IO Nat) s = .ok deadline u)
    (rest : Hydra.Transport.Grpc.receiveChecked (call deadline) decode u = .ok answer t)
    (onOk : ∀ {a result}, answer = .ok a → call deadline u = .ok (.ok result) t →
      result.status.code = .ok → decode result.message = .ok a → R answer)
    (onStatus : ∀ {status result}, answer = .error (.status status) →
      call deadline u = .ok (.ok result) t → result.status = status → status.code ≠ .ok →
      Received endpoint call limit decode s t answer → R answer)
    (onTransport : ∀ {cause}, answer = .error (.transport cause) → call deadline u = .error cause t → R answer)
    (onOther : ∀ {msg}, (answer = .error (.invalidRequest msg) ∨ answer = .error (.invalidReply msg)) → R answer) :
    Received endpoint call limit decode s t answer ∧ R answer :=
  Hydra.Transport.Grpc.CallError.receiveChecked_observed
    (R := fun ans => Received endpoint call limit decode s t ans ∧ R ans)
    (framed_of (d := deadline)) rest
    (fun heq hok hfr hcode hdec =>
      ⟨heq ▸ ⟨deadline, u, _, clock, hok, hfr, hcode, hdec⟩, onOk heq hok hcode hdec⟩)
    (fun heq hok hfr hst hne =>
      let recv : Received endpoint call limit decode s t answer :=
        heq ▸ ⟨deadline, u, _, clock, hok, hfr, hst, hne⟩
      ⟨recv, onStatus heq hok hst hne recv⟩)
    (fun heq herr => ⟨heq ▸ trivial, onTransport heq herr⟩)
    (fun heq herr =>
      ⟨heq ▸ ⟨deadline, u, clock, herr⟩, onOther (.inr heq)⟩)

/-! ### Logical Start exchange projections shared by both modes -/

open Hydra.Protocol
open Hydra.Evaluation.Prelaunch (Winner)
open Hydra.Protocol.AsyncEvaluationStart (transport Step Envelope)

/-- Full attributed request, including the binding absent from legacy reply bytes. -/
public def Submission.logical (q : Submission) : EvaluationStart.Request String ByteArray :=
  ⟨q.request.attempt, q.request.profile, some q.binding, some q.operation⟩

/-- The journal binds the configured bytes together with the registration token. -/
public def Submission.source (q : Submission) := Profiles.journalBinding q.binding (some q.operation)

/-- The first decision at the requested attempt, if any. -/
public abbrev Entry := Option (Winner ByteArray ByteArray)

/-- View of a single journal cell, including a prelaunch seal. -/
public def Submission.view (q : Submission) (entry : Entry) (a : Journal.Attempt) : Option ByteArray :=
  if a = q.request.attempt then
    match entry with
    | none => none
    | some (.producer b) | some (.stopped b _) => some b
  else none

/-- A provider assumption about returned decisions on this one request. -/
public def Invocation.Faithful (i : Invocation) (q : Submission) (prior : Entry) :=
  ∀ a, i.applied q (.ok a) →
    (Hydra.Evaluation.Prelaunch.begin prior q.source).1 = Profiles.Service.decision a

/-- Profile and journal observations at one application of Start. -/
public def Invocation.heard (i : Invocation) (q : Submission) (before after : Entry) :=
  EvaluationStart.observesWith Profiles.journalBinding
    (fun name => (i.worker.profileBinding? name).toOption.join) (q.view before) (q.view after)

/-- Admission reported by the evaluator. -/
public def admission : Admission → EvaluationStart.Admission
  | .existing => .existing
  | .admitted => .admitted

/-- Observable exchange between the projected caller and evaluator. -/
public def Exchange (i : Invocation) (q : Submission) (before after : Entry)
    (answer : EvaluationStart.Reply) :=
  ∃ final : EvaluationStart.Configuration String ByteArray,
    EvaluationStart.endpointLts.MTr
      (EvaluationStart.initial (i.heard q before after) q.logical (.request q.logical))
      [.com .caller .evaluator (.request q.logical : EvaluationStart.Value String ByteArray),
       .com .evaluator .caller (.reply answer : EvaluationStart.Value String ByteArray)] final ∧
    final.store .caller () = .reply answer ∧ ∀ role, final.net role = .nil

theorem unknownProfile_heard {i : Invocation} {q : Submission} {prior : Entry}
    (absent : (i.worker.profileBinding? q.request.profile).toOption.join = none) :
    i.heard q prior prior q.logical (.refused .unknownProfile) :=
  ⟨by simp [Submission.logical, absent], rfl⟩

/-- Project one applied Start to the logical exchange, independently of mode. -/
public theorem Invocation.exchange {i : Invocation} {q : Submission} {prior : Entry} {a : Admission}
    (exactCall : i.applied q (.ok a)) (faithful : i.Faithful q prior) :
    let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
    i.applied q (.ok a) ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
    i.heard q prior after q.logical (.accepted (admission a)) ∧
    Exchange i q prior after (.accepted (admission a)) := by
  have configured := (Profiles.Service.attributed exactCall).1 _ rfl
  have decision := faithful a exactCall
  have selected : (i.worker.profileBinding? q.logical.profile).toOption.join = some q.binding := by
    rw [show q.logical.profile = q.request.profile from rfl, configured]; rfl
  have heard : i.heard q prior (Hydra.Evaluation.Prelaunch.begin prior q.source).2
      q.logical (.accepted (admission a)) := by
    cases a <;> refine ⟨_, selected, fun _ eq => Option.some.inj eq, ?_⟩ <;>
      rcases prior with _ | ⟨original | ⟨original, terminal⟩⟩ <;>
      simp [Hydra.Evaluation.Prelaunch.begin, Profiles.Service.decision, Submission.view, Submission.logical] at decision ⊢ <;>
      first | rfl | exact decision.symm | split at decision <;> contradiction
  exact ⟨exactCall, configured, heard, EvaluationStart.exchange_trace _ _ _ _ heard⟩

/-- Two-call explanation attributing the observed admission only to the retry. -/
public def retryObservation (i : Invocation) (q : Submission) (prior : Entry) :
    AsyncEvaluationStart.Observation String ByteArray :=
  fun call request reply => call = 1 ∧ i.heard q prior (Hydra.Evaluation.Prelaunch.begin prior q.source).2 request reply

/-- A retained decision precludes fresh admission on the exact retry. -/
public theorem Invocation.retry {i : Invocation} {q : Submission} {prior initial : Entry} {a : Admission}
    (applied : i.applied q (.ok a)) (faithful : i.Faithful q prior)
    (kept : Hydra.Evaluation.Prelaunch.Extends (Hydra.Evaluation.Prelaunch.begin initial q.source).2 prior) :
    a = .existing ∧ (transport q.logical (retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)] (.complete 1 .existing) := by
  have occupied : prior ≠ none := by
    rcases initial with _ | ⟨source | ⟨source, terminal⟩⟩ <;> · rw [kept _ rfl]; intro h; cases h
  obtain ⟨_, _, observed, _⟩ := Invocation.exchange applied faithful
  cases a with
  | admitted => exact (occupied ((Hydra.Evaluation.Prelaunch.begin_created_iff _ _).mp (faithful _ applied))).elim
  | existing => exact ⟨rfl, .stepL Step.submit (.stepL (Step.cut 0) (.stepL (Step.retry 0)
      (.stepL (Step.confirm ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, observed⟩) .refl)))⟩

end Hydra.Evaluator.Grpc.Start.Core
