module

public import HydraTransportLaws.Grpc.Unary
public import HydraTransportLaws.Proto.WireRoundtrip
public import HydraTransportLaws.Proto.StrictRoundtrip
public import HydraTransportLaws.Proto.ProtoSchema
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

/-! ### Schema-driven wire round-trips for Start and StartAtAuthority -/

private def startReqSchema : ProtoSchema :=
  [⟨1, .text, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩, ⟨4, .bytes, false⟩, ⟨5, .bytes, false⟩]

private def startReplySchema : ProtoSchema :=
  [⟨1, .text, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩, ⟨4, .uint32, false⟩, ⟨5, .bytes, false⟩]

private def authReqSchema : ProtoSchema :=
  [⟨1, .text, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩, ⟨4, .bytes, false⟩,
   ⟨5, .bytes, false⟩, ⟨8, .text, false⟩]

private theorem encode_step_str (acc : ByteArray) (f : Nat) (s : String) :
    (if (!s.isEmpty) = true then Proto.Wire.encodeString acc f s else acc) =
      encodeField acc ⟨f, .text, false⟩ s := by
  simp [encodeField, shouldEmit, ScalarKind.isDefault, ScalarKind.encodeOne]

private theorem encode_step_bytes (acc : ByteArray) (f : Nat) (b : ByteArray) :
    (if (!b.isEmpty) = true then Proto.Wire.encodeBytes acc f b else acc) =
      encodeField acc ⟨f, .bytes, false⟩ b := by
  simp [encodeField, shouldEmit, ScalarKind.isDefault, ScalarKind.encodeOne]

private theorem encode_step_uint32 (acc : ByteArray) (f : Nat) (v : UInt32) :
    (if (v != 0) = true then Proto.Wire.encodeUInt32 acc f v else acc) =
      encodeField acc ⟨f, .uint32, false⟩ v := by
  simp [encodeField, shouldEmit, ScalarKind.isDefault, ScalarKind.encodeOne, bne]

private theorem encode_if_seq {α β : Type} (c : Bool) (t e : α) (k : α → β) :
    (if c = true then k t else k e) = k (if c = true then t else e) := by
  cases c <;> rfl

private theorem startReq_encode_eq (m : hydra_evaluator_v1.StartRequest) :
    hydra_evaluator_v1.StartRequest.encode m =
      encodeSchema startReqSchema
        (m.invocation, m.attempt, m.profile, m.expected_binding, m.operation, PUnit.unit) := by
  let f1 a := encodeField a ⟨1, .text, false⟩ m.invocation
  let f2 a := encodeField a ⟨2, .text, false⟩ m.attempt
  let f3 a := encodeField a ⟨3, .text, false⟩ m.profile
  let f4 a := encodeField a ⟨4, .bytes, false⟩ m.expected_binding
  let f5 a := encodeField a ⟨5, .bytes, false⟩ m.operation
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.invocation.isEmpty then acc := Proto.Wire.encodeString acc 1 m.invocation
    if !m.attempt.isEmpty then acc := Proto.Wire.encodeString acc 2 m.attempt
    if !m.profile.isEmpty then acc := Proto.Wire.encodeString acc 3 m.profile
    if !m.expected_binding.isEmpty then acc := Proto.Wire.encodeBytes acc 4 m.expected_binding
    if !m.operation.isEmpty then acc := Proto.Wire.encodeBytes acc 5 m.operation
    return acc) = f5 (f4 (f3 (f2 (f1 ByteArray.empty))))
  have step1 : ∀ (a : ByteArray), (if (!m.operation.isEmpty) = true then Proto.Wire.encodeBytes a 5 m.operation else a) = f5 a :=
    fun a => encode_step_bytes a 5 m.operation
  have step2 : ∀ (a : ByteArray), (if (!m.expected_binding.isEmpty) = true then f5 (Proto.Wire.encodeBytes a 4 m.expected_binding) else f5 a) = f5 (f4 a) :=
    fun a => by simp only [encode_if_seq]; exact congrArg f5 (encode_step_bytes a 4 m.expected_binding)
  have step3 : ∀ (a : ByteArray), (if (!m.profile.isEmpty) = true then f5 (f4 (Proto.Wire.encodeString a 3 m.profile)) else f5 (f4 a)) = f5 (f4 (f3 a)) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f5 (f4 x)) (encode_step_str a 3 m.profile)
  have step4 : ∀ (a : ByteArray), (if (!m.attempt.isEmpty) = true then f5 (f4 (f3 (Proto.Wire.encodeString a 2 m.attempt))) else f5 (f4 (f3 a))) = f5 (f4 (f3 (f2 a))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f5 (f4 (f3 x))) (encode_step_str a 2 m.attempt)
  have step5 : ∀ (a : ByteArray), (if (!m.invocation.isEmpty) = true then f5 (f4 (f3 (f2 (Proto.Wire.encodeString a 1 m.invocation)))) else f5 (f4 (f3 (f2 a)))) = f5 (f4 (f3 (f2 (f1 a)))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f5 (f4 (f3 (f2 x)))) (encode_step_str a 1 m.invocation)
  dsimp only [Id.run, pure]
  simp only [step1, step2, step3, step4, step5]

private theorem startReply_encode_eq (m : hydra_evaluator_v1.StartReply) :
    hydra_evaluator_v1.StartReply.encode m =
      encodeSchema startReplySchema
        (m.invocation, m.attempt, m.profile, m.admission, m.operation, PUnit.unit) := by
  let f1 a := encodeField a ⟨1, .text, false⟩ m.invocation
  let f2 a := encodeField a ⟨2, .text, false⟩ m.attempt
  let f3 a := encodeField a ⟨3, .text, false⟩ m.profile
  let f4 a := encodeField a ⟨4, .uint32, false⟩ m.admission
  let f5 a := encodeField a ⟨5, .bytes, false⟩ m.operation
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.invocation.isEmpty then acc := Proto.Wire.encodeString acc 1 m.invocation
    if !m.attempt.isEmpty then acc := Proto.Wire.encodeString acc 2 m.attempt
    if !m.profile.isEmpty then acc := Proto.Wire.encodeString acc 3 m.profile
    if m.admission != 0 then acc := Proto.Wire.encodeUInt32 acc 4 m.admission
    if !m.operation.isEmpty then acc := Proto.Wire.encodeBytes acc 5 m.operation
    return acc) = f5 (f4 (f3 (f2 (f1 ByteArray.empty))))
  have step1 : ∀ (a : ByteArray), (if (!m.operation.isEmpty) = true then Proto.Wire.encodeBytes a 5 m.operation else a) = f5 a :=
    fun a => encode_step_bytes a 5 m.operation
  have step2 : ∀ (a : ByteArray), (if (m.admission != 0) = true then f5 (Proto.Wire.encodeUInt32 a 4 m.admission) else f5 a) = f5 (f4 a) :=
    fun a => by simp only [encode_if_seq]; exact congrArg f5 (encode_step_uint32 a 4 m.admission)
  have step3 : ∀ (a : ByteArray), (if (!m.profile.isEmpty) = true then f5 (f4 (Proto.Wire.encodeString a 3 m.profile)) else f5 (f4 a)) = f5 (f4 (f3 a)) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f5 (f4 x)) (encode_step_str a 3 m.profile)
  have step4 : ∀ (a : ByteArray), (if (!m.attempt.isEmpty) = true then f5 (f4 (f3 (Proto.Wire.encodeString a 2 m.attempt))) else f5 (f4 (f3 a))) = f5 (f4 (f3 (f2 a))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f5 (f4 (f3 x))) (encode_step_str a 2 m.attempt)
  have step5 : ∀ (a : ByteArray), (if (!m.invocation.isEmpty) = true then f5 (f4 (f3 (f2 (Proto.Wire.encodeString a 1 m.invocation)))) else f5 (f4 (f3 (f2 a)))) = f5 (f4 (f3 (f2 (f1 a)))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f5 (f4 (f3 (f2 x)))) (encode_step_str a 1 m.invocation)
  dsimp only [Id.run, pure]
  simp only [step1, step2, step3, step4, step5]

private theorem authReq_encode_eq (m : hydra_evaluator_v1.StartAtAuthorityRequest) :
    hydra_evaluator_v1.StartAtAuthorityRequest.encode m =
      encodeSchema authReqSchema
        (m.invocation, m.attempt, m.profile, m.expected_binding, m.operation, m.authority, PUnit.unit) := by
  let f1 a := encodeField a ⟨1, .text, false⟩ m.invocation
  let f2 a := encodeField a ⟨2, .text, false⟩ m.attempt
  let f3 a := encodeField a ⟨3, .text, false⟩ m.profile
  let f4 a := encodeField a ⟨4, .bytes, false⟩ m.expected_binding
  let f5 a := encodeField a ⟨5, .bytes, false⟩ m.operation
  let f8 a := encodeField a ⟨8, .text, false⟩ m.authority
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.invocation.isEmpty then acc := Proto.Wire.encodeString acc 1 m.invocation
    if !m.attempt.isEmpty then acc := Proto.Wire.encodeString acc 2 m.attempt
    if !m.profile.isEmpty then acc := Proto.Wire.encodeString acc 3 m.profile
    if !m.expected_binding.isEmpty then acc := Proto.Wire.encodeBytes acc 4 m.expected_binding
    if !m.operation.isEmpty then acc := Proto.Wire.encodeBytes acc 5 m.operation
    if !m.authority.isEmpty then acc := Proto.Wire.encodeString acc 8 m.authority
    return acc) = f8 (f5 (f4 (f3 (f2 (f1 ByteArray.empty)))))
  have step1 : ∀ (a : ByteArray), (if (!m.authority.isEmpty) = true then Proto.Wire.encodeString a 8 m.authority else a) = f8 a :=
    fun a => encode_step_str a 8 m.authority
  have step2 : ∀ (a : ByteArray), (if (!m.operation.isEmpty) = true then f8 (Proto.Wire.encodeBytes a 5 m.operation) else f8 a) = f8 (f5 a) :=
    fun a => by simp only [encode_if_seq]; exact congrArg f8 (encode_step_bytes a 5 m.operation)
  have step3 : ∀ (a : ByteArray), (if (!m.expected_binding.isEmpty) = true then f8 (f5 (Proto.Wire.encodeBytes a 4 m.expected_binding)) else f8 (f5 a)) = f8 (f5 (f4 a)) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f5 x)) (encode_step_bytes a 4 m.expected_binding)
  have step4 : ∀ (a : ByteArray), (if (!m.profile.isEmpty) = true then f8 (f5 (f4 (Proto.Wire.encodeString a 3 m.profile))) else f8 (f5 (f4 a))) = f8 (f5 (f4 (f3 a))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f5 (f4 x))) (encode_step_str a 3 m.profile)
  have step5 : ∀ (a : ByteArray), (if (!m.attempt.isEmpty) = true then f8 (f5 (f4 (f3 (Proto.Wire.encodeString a 2 m.attempt)))) else f8 (f5 (f4 (f3 a)))) = f8 (f5 (f4 (f3 (f2 a)))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f5 (f4 (f3 x)))) (encode_step_str a 2 m.attempt)
  have step6 : ∀ (a : ByteArray), (if (!m.invocation.isEmpty) = true then f8 (f5 (f4 (f3 (f2 (Proto.Wire.encodeString a 1 m.invocation))))) else f8 (f5 (f4 (f3 (f2 a))))) = f8 (f5 (f4 (f3 (f2 (f1 a))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f5 (f4 (f3 (f2 x))))) (encode_step_str a 1 m.invocation)
  dsimp only [Id.run, pure]
  simp only [step1, step2, step3, step4, step5, step6]

theorem startRequest_decode_encode (m : hydra_evaluator_v1.StartRequest)
    (hfits : Fits64Schema startReqSchema
      (m.invocation, m.attempt, m.profile, m.expected_binding, m.operation, PUnit.unit)) :
    hydra_evaluator_v1.StartRequest.decode (hydra_evaluator_v1.StartRequest.encode m) = .ok m := by
  let vs : HValues startReqSchema :=
    (m.invocation, m.attempt, m.profile, m.expected_binding, m.operation, PUnit.unit)
  rw [startReq_encode_eq]
  unfold hydra_evaluator_v1.StartRequest.decode
  rw [decodeFields_encodeSchema startReqSchema vs (by decide) hfits]
  have hp := projectSchema_rawFields startReqSchema vs (by decide)
  have h1 : (Proto.Wire.fieldString? (rawFields startReqSchema vs).toArray 1).getD "" = m.invocation :=
    congrArg (fun (t : HValues startReqSchema) => t.1) hp
  have h2 : (Proto.Wire.fieldString? (rawFields startReqSchema vs).toArray 2).getD "" = m.attempt :=
    congrArg (fun (t : HValues startReqSchema) => t.2.1) hp
  have h3 : (Proto.Wire.fieldString? (rawFields startReqSchema vs).toArray 3).getD "" = m.profile :=
    congrArg (fun (t : HValues startReqSchema) => t.2.2.1) hp
  have h4 : (Proto.Wire.fieldBytes? (rawFields startReqSchema vs).toArray 4).getD ByteArray.empty = m.expected_binding :=
    congrArg (fun (t : HValues startReqSchema) => t.2.2.2.1) hp
  have h5 : (Proto.Wire.fieldBytes? (rawFields startReqSchema vs).toArray 5).getD ByteArray.empty = m.operation :=
    congrArg (fun (t : HValues startReqSchema) => t.2.2.2.2.1) hp
  simp only [bind, Except.bind, pure, Except.pure]
  change Except.ok (⟨(Proto.Wire.fieldString? (rawFields startReqSchema vs).toArray 1).getD "",
    (Proto.Wire.fieldString? (rawFields startReqSchema vs).toArray 2).getD "",
    (Proto.Wire.fieldString? (rawFields startReqSchema vs).toArray 3).getD "",
    (Proto.Wire.fieldBytes? (rawFields startReqSchema vs).toArray 4).getD ByteArray.empty,
    (Proto.Wire.fieldBytes? (rawFields startReqSchema vs).toArray 5).getD ByteArray.empty⟩ :
      hydra_evaluator_v1.StartRequest) = .ok m
  rw [h1, h2, h3, h4, h5]

theorem startReply_decode_encode (m : hydra_evaluator_v1.StartReply)
    (hfits : Fits64Schema startReplySchema
      (m.invocation, m.attempt, m.profile, m.admission, m.operation, PUnit.unit)) :
    hydra_evaluator_v1.StartReply.decode (hydra_evaluator_v1.StartReply.encode m) = .ok m := by
  let vs : HValues startReplySchema :=
    (m.invocation, m.attempt, m.profile, m.admission, m.operation, PUnit.unit)
  rw [startReply_encode_eq]
  unfold hydra_evaluator_v1.StartReply.decode
  rw [decodeFields_encodeSchema startReplySchema vs (by decide) hfits]
  have hp := projectSchema_rawFields startReplySchema vs (by decide)
  have h1 : (Proto.Wire.fieldString? (rawFields startReplySchema vs).toArray 1).getD "" = m.invocation :=
    congrArg (fun (t : HValues startReplySchema) => t.1) hp
  have h2 : (Proto.Wire.fieldString? (rawFields startReplySchema vs).toArray 2).getD "" = m.attempt :=
    congrArg (fun (t : HValues startReplySchema) => t.2.1) hp
  have h3 : (Proto.Wire.fieldString? (rawFields startReplySchema vs).toArray 3).getD "" = m.profile :=
    congrArg (fun (t : HValues startReplySchema) => t.2.2.1) hp
  have h4 : (Proto.Wire.fieldUInt32? (rawFields startReplySchema vs).toArray 4).getD 0 = m.admission :=
    congrArg (fun (t : HValues startReplySchema) => t.2.2.2.1) hp
  have h5 : (Proto.Wire.fieldBytes? (rawFields startReplySchema vs).toArray 5).getD ByteArray.empty = m.operation :=
    congrArg (fun (t : HValues startReplySchema) => t.2.2.2.2.1) hp
  simp only [bind, Except.bind, pure, Except.pure]
  change Except.ok (⟨(Proto.Wire.fieldString? (rawFields startReplySchema vs).toArray 1).getD "",
    (Proto.Wire.fieldString? (rawFields startReplySchema vs).toArray 2).getD "",
    (Proto.Wire.fieldString? (rawFields startReplySchema vs).toArray 3).getD "",
    (Proto.Wire.fieldUInt32? (rawFields startReplySchema vs).toArray 4).getD 0,
    (Proto.Wire.fieldBytes? (rawFields startReplySchema vs).toArray 5).getD ByteArray.empty⟩ :
      hydra_evaluator_v1.StartReply) = .ok m
  rw [h1, h2, h3, h4, h5]

theorem startAtAuthorityRequest_decode_encode (m : hydra_evaluator_v1.StartAtAuthorityRequest)
    (hfits : Fits64Schema authReqSchema
      (m.invocation, m.attempt, m.profile, m.expected_binding, m.operation, m.authority, PUnit.unit)) :
    hydra_evaluator_v1.StartAtAuthorityRequest.decode
      (hydra_evaluator_v1.StartAtAuthorityRequest.encode m) = .ok m := by
  let vs : HValues authReqSchema :=
    (m.invocation, m.attempt, m.profile, m.expected_binding, m.operation, m.authority, PUnit.unit)
  rw [authReq_encode_eq]
  unfold hydra_evaluator_v1.StartAtAuthorityRequest.decode
  rw [decodeFields_encodeSchema authReqSchema vs (by decide) hfits]
  have hp := projectSchema_rawFields authReqSchema vs (by decide)
  have h1 : (Proto.Wire.fieldString? (rawFields authReqSchema vs).toArray 1).getD "" = m.invocation :=
    congrArg (fun (t : HValues authReqSchema) => t.1) hp
  have h2 : (Proto.Wire.fieldString? (rawFields authReqSchema vs).toArray 2).getD "" = m.attempt :=
    congrArg (fun (t : HValues authReqSchema) => t.2.1) hp
  have h3 : (Proto.Wire.fieldString? (rawFields authReqSchema vs).toArray 3).getD "" = m.profile :=
    congrArg (fun (t : HValues authReqSchema) => t.2.2.1) hp
  have h4 : (Proto.Wire.fieldBytes? (rawFields authReqSchema vs).toArray 4).getD ByteArray.empty = m.expected_binding :=
    congrArg (fun (t : HValues authReqSchema) => t.2.2.2.1) hp
  have h5 : (Proto.Wire.fieldBytes? (rawFields authReqSchema vs).toArray 5).getD ByteArray.empty = m.operation :=
    congrArg (fun (t : HValues authReqSchema) => t.2.2.2.2.1) hp
  have h8 : (Proto.Wire.fieldString? (rawFields authReqSchema vs).toArray 8).getD "" = m.authority :=
    congrArg (fun (t : HValues authReqSchema) => t.2.2.2.2.2.1) hp
  simp only [bind, Except.bind, pure, Except.pure]
  change Except.ok (⟨(Proto.Wire.fieldString? (rawFields authReqSchema vs).toArray 1).getD "",
    (Proto.Wire.fieldString? (rawFields authReqSchema vs).toArray 2).getD "",
    (Proto.Wire.fieldString? (rawFields authReqSchema vs).toArray 3).getD "",
    (Proto.Wire.fieldBytes? (rawFields authReqSchema vs).toArray 4).getD ByteArray.empty,
    (Proto.Wire.fieldBytes? (rawFields authReqSchema vs).toArray 5).getD ByteArray.empty,
    (Proto.Wire.fieldString? (rawFields authReqSchema vs).toArray 8).getD ""⟩ :
      hydra_evaluator_v1.StartAtAuthorityRequest) = .ok m
  rw [h1, h2, h3, h4, h5, h8]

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
  rw [startReq_encode_eq]
  simp only [encodeSchema, encodeSchemaAux, startReqSchema, encodeField, shouldEmit,
    Bool.false_or, ScalarKind.isDefault, ScalarKind.encodeOne, h1, h2, h3, h4, h5,
    Bool.not_false, ↓reduceIte]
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
  rw [startReply_encode_eq]
  simp only [encodeSchema, encodeSchemaAux, startReplySchema, encodeField, shouldEmit,
    Bool.false_or, ScalarKind.isDefault, ScalarKind.encodeOne, h1, h2, h3, hbeq, h5,
    Bool.not_false, ↓reduceIte]
  rw [encodeBytes_eq_append _ 5, encodeUInt32_eq_append _ 4,
    encodeString_eq_append _ 3, encodeString_eq_append _ 2]

private theorem authReq_field_size_le (m : hydra_evaluator_v1.StartAtAuthorityRequest) :
    m.expected_binding.size ≤ (hydra_evaluator_v1.StartAtAuthorityRequest.encode m).size ∧
    m.authority.toUTF8.size ≤ (hydra_evaluator_v1.StartAtAuthorityRequest.encode m).size := by
  rw [authReq_encode_eq]
  dsimp only [encodeSchema, encodeSchemaAux, authReqSchema]
  have hstep_str : ∀ (acc : ByteArray) (f : Nat) (s : String),
      acc.size ≤ (encodeField acc ⟨f, .text, false⟩ s).size := by
    intro acc f s; unfold encodeField; split
    · dsimp only [ScalarKind.encodeOne]; rw [encodeString_size]; omega
    · exact Nat.le_refl _
  have hstep_bytes : ∀ (acc : ByteArray) (f : Nat) (b : ByteArray),
      acc.size ≤ (encodeField acc ⟨f, .bytes, false⟩ b).size := by
    intro acc f b; unfold encodeField; split
    · dsimp only [ScalarKind.encodeOne]; rw [encodeBytes_size]; omega
    · exact Nat.le_refl _
  have hself_bytes : ∀ (acc : ByteArray) (f : Nat) (b : ByteArray),
      b.size ≤ (encodeField acc ⟨f, .bytes, false⟩ b).size := by
    intro acc f b; unfold encodeField; split
    · dsimp only [ScalarKind.encodeOne]; rw [encodeBytes_size]; omega
    · rename_i h
      have h0 : b.size = 0 := by
        simpa [shouldEmit, ScalarKind.isDefault, ByteArray.isEmpty] using h
      omega
  have hself_str : ∀ (acc : ByteArray) (f : Nat) (s : String),
      s.toUTF8.size ≤ (encodeField acc ⟨f, .text, false⟩ s).size := by
    intro acc f s; unfold encodeField; split
    · dsimp only [ScalarKind.encodeOne]; rw [encodeString_size]; omega
    · rename_i h
      have h0 : s = "" := String.isEmpty_iff.mp (by simpa [shouldEmit, ScalarKind.isDefault] using h)
      simp [h0]
  exact ⟨Nat.le_trans (hself_bytes _ 4 _)
    (Nat.le_trans (hstep_bytes _ 5 _) (hstep_str _ 8 _)), hself_str _ 8 _⟩

theorem startAtAuthorityRequest_size_bound (m : hydra_evaluator_v1.StartAtAuthorityRequest)
    (hmax : (hydra_evaluator_v1.StartAtAuthorityRequest.encode m).size ≤ Wire.maxAuthorityRequestBytes) :
    m.expected_binding.size < UInt64.size ∧ m.authority.toUTF8.size < UInt64.size := by
  have ⟨hb, ha⟩ := authReq_field_size_le m
  have hu64 : UInt64.size = 18446744073709551616 := rfl
  have hm : Wire.maxAuthorityRequestBytes = 65536 + 1024 + 3 := rfl
  exact ⟨by omega, by omega⟩

theorem decodeAuthorityRequest_encode_of_valid {id : JournalAuthority.Id}
    {attempt : Journal.Attempt} {profile : String} {binding operation : ByteArray}
    (hvalid : (Prelaunch.Request.mk attempt profile binding operation).validate = .ok ())
    (hsize : (Authority.encode id ⟨attempt, profile, binding, operation⟩).size ≤
      Wire.maxAuthorityRequestBytes) :
    Authority.decodeRequest (Authority.encode id ⟨attempt, profile, binding, operation⟩) =
      .ok (id.val, ⟨attempt, profile, binding, operation⟩) := by
  have hfields : Profiles.validKey profile = true ∧ Profiles.validOperation operation = true := by
    unfold Prelaunch.Request.validate at hvalid
    split at hvalid
    · rename_i good; simp only [Bool.and_eq_true, beq_iff_eq] at good; exact ⟨good.1.1, good.1.2⟩
    · cases hvalid
  obtain ⟨hkey, hop⟩ := hfields
  obtain ⟨_, hkeySz⟩ := validKey_props hkey
  obtain ⟨hopSz, _⟩ := validOperation_props hop
  let msg : hydra_evaluator_v1.StartAtAuthorityRequest :=
    ⟨toString attempt.invocation, toString attempt.number, profile, binding, operation, id.val⟩
  obtain ⟨hbindSz, hauthSz⟩ := startAtAuthorityRequest_size_bound msg hsize
  have hs1Sz := toString_uint64_utf8ByteSize_le attempt.invocation
  have hs2Sz := toString_uint64_utf8ByteSize_le attempt.number
  have hu64 : UInt64.size = 18446744073709551616 := rfl
  have hrt := startAtAuthorityRequest_decode_encode msg
    (by
      refine ⟨?_, ?_, ?_, hbindSz, ?_, hauthSz, trivial⟩ <;>
        dsimp only [Fits64Field, msg] <;> omega)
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
