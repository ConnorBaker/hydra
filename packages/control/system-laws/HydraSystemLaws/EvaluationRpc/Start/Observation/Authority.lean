module

public import HydraTransportLaws.Grpc.Unary
public import HydraSystemLaws.EvaluationRpc.Start.Observation.Legacy
import all HydraSystemLaws.EvaluationRpc.Start.Observation.Legacy
public import HydraTransportLaws.Proto.WireRoundtrip
public import HydraTransportLaws.Proto.StrictRoundtrip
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

/-! The legacy and authority-qualified methods share the logical Start exchange,
and parallel evaluation routes project onto the same Start and page-poll laws.
Attributed clients check request decoding before transport. Physical call
attribution is still required. For the qualified method, the canonical reply
check determines the reported admission. Logical begin and recovery require
provider evidence. -/

namespace Hydra.Evaluator.Grpc.Start.Authority

open Hydra.Protocol Hydra.Evaluator.JournalAuthority
open Profiles (Admission)
open Legacy (Invocation Submission Entry)
open hydra_evaluator_v1 (StartAtAuthorityReply)
open Hydra.WP Std.WP

/-- Immutable input shared by StartAtAuthority and Prelaunch. -/
public def identity (q : Submission) : Prelaunch.Request :=
  ⟨q.request.attempt, q.request.profile, q.binding, q.operation⟩

variable {id server : Id} {q : Submission} {i : Invocation} {bytes : ByteArray}
  {receipt : Receipt id Admission} {s t : World} {endpoint : Endpoint}

private theorem startAtAuthorityRequest_encode_eq_empty_binding
    (m : hydra_evaluator_v1.StartAtAuthorityRequest)
    (h1 : m.invocation.isEmpty = false) (h2 : m.attempt.isEmpty = false)
    (h3 : m.profile.isEmpty = false) (h4 : m.expected_binding.isEmpty = true)
    (h5 : m.operation.isEmpty = false) (h8 : m.authority.isEmpty = false) :
    hydra_evaluator_v1.StartAtAuthorityRequest.encode m =
      Proto.Wire.encodeString ByteArray.empty 1 m.invocation ++
      Proto.Wire.encodeString ByteArray.empty 2 m.attempt ++
      Proto.Wire.encodeString ByteArray.empty 3 m.profile ++
      Proto.Wire.encodeBytes ByteArray.empty 5 m.operation ++
      Proto.Wire.encodeString ByteArray.empty 8 m.authority := by
  unfold hydra_evaluator_v1.StartAtAuthorityRequest.encode
  simp only [Id.run, pure, h1, h2, h3, h4, h5, h8, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true]
  rw [Hydra.Transport.Proto.WireRoundtrip.encodeString_eq_append _ 8,
    Hydra.Transport.Proto.WireRoundtrip.encodeBytes_eq_append _ 5,
    Hydra.Transport.Proto.WireRoundtrip.encodeString_eq_append _ 3,
    Hydra.Transport.Proto.WireRoundtrip.encodeString_eq_append _ 2]

private theorem startAtAuthorityRequest_encode_eq (m : hydra_evaluator_v1.StartAtAuthorityRequest)
    (h1 : m.invocation.isEmpty = false) (h2 : m.attempt.isEmpty = false)
    (h3 : m.profile.isEmpty = false) (h4 : m.expected_binding.isEmpty = false)
    (h5 : m.operation.isEmpty = false) (h8 : m.authority.isEmpty = false) :
    hydra_evaluator_v1.StartAtAuthorityRequest.encode m =
      Proto.Wire.encodeString ByteArray.empty 1 m.invocation ++
      Proto.Wire.encodeString ByteArray.empty 2 m.attempt ++
      Proto.Wire.encodeString ByteArray.empty 3 m.profile ++
      Proto.Wire.encodeBytes ByteArray.empty 4 m.expected_binding ++
      Proto.Wire.encodeBytes ByteArray.empty 5 m.operation ++
      Proto.Wire.encodeString ByteArray.empty 8 m.authority := by
  unfold hydra_evaluator_v1.StartAtAuthorityRequest.encode
  simp only [Id.run, h1, h2, h3, h4, h5, h8, Bool.not_false, ↓reduceIte]
  rw [Hydra.Transport.Proto.WireRoundtrip.encodeString_eq_append _ 8,
    Hydra.Transport.Proto.WireRoundtrip.encodeBytes_eq_append _ 5,
    Hydra.Transport.Proto.WireRoundtrip.encodeBytes_eq_append _ 4,
    Hydra.Transport.Proto.WireRoundtrip.encodeString_eq_append _ 3,
    Hydra.Transport.Proto.WireRoundtrip.encodeString_eq_append _ 2]
  simp only [ByteArray.append_assoc]
  rfl

private theorem startAtAuthorityRequest_decode_encode
    (m : hydra_evaluator_v1.StartAtAuthorityRequest)
    (h1 : m.invocation.isEmpty = false) (h2 : m.attempt.isEmpty = false)
    (h3 : m.profile.isEmpty = false) (h4 : m.expected_binding.isEmpty = false)
    (h5 : m.operation.isEmpty = false) (h8 : m.authority.isEmpty = false)
    (hs1 : m.invocation.toUTF8.size < UInt64.size) (hs2 : m.attempt.toUTF8.size < UInt64.size)
    (hs3 : m.profile.toUTF8.size < UInt64.size) (hs4 : m.expected_binding.size < UInt64.size)
    (hs5 : m.operation.size < UInt64.size) (hs8 : m.authority.toUTF8.size < UInt64.size) :
    hydra_evaluator_v1.StartAtAuthorityRequest.decode
      (hydra_evaluator_v1.StartAtAuthorityRequest.encode m) = .ok m := by
  open Hydra.Transport.Proto.WireRoundtrip in
  let f1 := Proto.Wire.encodeString ByteArray.empty 1 m.invocation
  let f2 := Proto.Wire.encodeString ByteArray.empty 2 m.attempt
  let f3 := Proto.Wire.encodeString ByteArray.empty 3 m.profile
  let f4 := Proto.Wire.encodeBytes ByteArray.empty 4 m.expected_binding
  let f5 := Proto.Wire.encodeBytes ByteArray.empty 5 m.operation
  let f8 := Proto.Wire.encodeString ByteArray.empty 8 m.authority
  let buf := f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ f8
  have henc : hydra_evaluator_v1.StartAtAuthorityRequest.encode m = buf :=
    startAtAuthorityRequest_encode_eq m h1 h2 h3 h4 h5 h8
  have hdec : Proto.Wire.decodeFields (Bytes.Slice.ofByteArray buf) =
      .ok #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
            ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
            ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
            ⟨4, .lengthDelimited, m.expected_binding⟩,
            ⟨5, .lengthDelimited, m.operation⟩,
            ⟨8, .lengthDelimited, m.authority.toUTF8⟩] := by
    unfold Proto.Wire.decodeFields
    have e1 : buf = ByteArray.empty ++ f1 ++ (f2 ++ f3 ++ f4 ++ f5 ++ f8) := by
      simp only [buf, ByteArray.empty_append, ByteArray.append_assoc]
    have e2 : buf = f1 ++ f2 ++ (f3 ++ f4 ++ f5 ++ f8) := by simp only [buf, ByteArray.append_assoc]
    have e3 : buf = (f1 ++ f2) ++ f3 ++ (f4 ++ f5 ++ f8) := by simp only [buf, ByteArray.append_assoc]
    have e4 : buf = (f1 ++ f2 ++ f3) ++ f4 ++ (f5 ++ f8) := by simp only [buf, ByteArray.append_assoc]
    have e5 : buf = (f1 ++ f2 ++ f3 ++ f4) ++ f5 ++ f8 := by simp only [buf, ByteArray.append_assoc]
    have e8 : buf = (f1 ++ f2 ++ f3 ++ f4 ++ f5) ++ f8 ++ ByteArray.empty := by
      simp only [buf, ByteArray.append_empty, ByteArray.append_assoc]
    have s1 := decodeFieldsAux_step_string 1 (by decide) m.invocation hs1
      ByteArray.empty (f2 ++ f3 ++ f4 ++ f5 ++ f8) #[]
    rw [← e1, show ByteArray.empty.size = 0 from rfl, Nat.zero_add,
      show (#[] : Array Proto.Wire.Field).push ⟨1, .lengthDelimited, m.invocation.toUTF8⟩ =
        #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩] from rfl] at s1
    have s2 := decodeFieldsAux_step_string 2 (by decide) m.attempt hs2 f1 (f3 ++ f4 ++ f5 ++ f8)
      #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩]
    rw [← e2,
      show (#[⟨1, .lengthDelimited, m.invocation.toUTF8⟩] : Array Proto.Wire.Field).push
        ⟨2, .lengthDelimited, m.attempt.toUTF8⟩ =
        #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩] from rfl] at s2
    have s3 := decodeFieldsAux_step_string 3 (by decide) m.profile hs3 (f1 ++ f2) (f4 ++ f5 ++ f8)
      #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩]
    rw [← e3, ByteArray.size_append,
      show (#[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
        ⟨2, .lengthDelimited, m.attempt.toUTF8⟩] : Array Proto.Wire.Field).push
        ⟨3, .lengthDelimited, m.profile.toUTF8⟩ =
        #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
          ⟨3, .lengthDelimited, m.profile.toUTF8⟩] from rfl] at s3
    have s4 := decodeFieldsAux_step_bytes 4 (by decide) m.expected_binding hs4 (f1 ++ f2 ++ f3)
      (f5 ++ f8) #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
        ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩]
    rw [← e4, ByteArray.size_append, ByteArray.size_append,
      show (#[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
        ⟨3, .lengthDelimited, m.profile.toUTF8⟩] : Array Proto.Wire.Field).push
        ⟨4, .lengthDelimited, m.expected_binding⟩ =
        #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
          ⟨3, .lengthDelimited, m.profile.toUTF8⟩, ⟨4, .lengthDelimited, m.expected_binding⟩] from rfl] at s4
    have s5 := decodeFieldsAux_step_bytes 5 (by decide) m.operation hs5 (f1 ++ f2 ++ f3 ++ f4) f8
      #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
        ⟨3, .lengthDelimited, m.profile.toUTF8⟩, ⟨4, .lengthDelimited, m.expected_binding⟩]
    rw [← e5, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
      show (#[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
        ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
        ⟨4, .lengthDelimited, m.expected_binding⟩] : Array Proto.Wire.Field).push
        ⟨5, .lengthDelimited, m.operation⟩ =
        #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
          ⟨3, .lengthDelimited, m.profile.toUTF8⟩, ⟨4, .lengthDelimited, m.expected_binding⟩,
          ⟨5, .lengthDelimited, m.operation⟩] from rfl] at s5
    have s8 := decodeFieldsAux_step_string 8 (by decide) m.authority hs8 (f1 ++ f2 ++ f3 ++ f4 ++ f5)
      ByteArray.empty
      #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
        ⟨3, .lengthDelimited, m.profile.toUTF8⟩, ⟨4, .lengthDelimited, m.expected_binding⟩,
        ⟨5, .lengthDelimited, m.operation⟩]
    rw [← e8, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
      ByteArray.size_append,
      show (#[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
        ⟨3, .lengthDelimited, m.profile.toUTF8⟩, ⟨4, .lengthDelimited, m.expected_binding⟩,
        ⟨5, .lengthDelimited, m.operation⟩] : Array Proto.Wire.Field).push
        ⟨8, .lengthDelimited, m.authority.toUTF8⟩ =
        #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
          ⟨3, .lengthDelimited, m.profile.toUTF8⟩, ⟨4, .lengthDelimited, m.expected_binding⟩,
          ⟨5, .lengthDelimited, m.operation⟩, ⟨8, .lengthDelimited, m.authority.toUTF8⟩] from rfl] at s8
    rw [s1, s2, s3, s4, s5, s8,
      show f1.size + f2.size + f3.size + f4.size + f5.size +
        (Proto.Wire.encodeString ByteArray.empty 8 m.authority).size = buf.size by
          simp only [buf, ByteArray.size_append]; rfl]
    exact decodeFieldsAux_end buf _
  rw [henc]
  unfold hydra_evaluator_v1.StartAtAuthorityRequest.decode
  rw [hdec]
  simp only [bind, Except.bind, pure, Except.pure]
  have hf1 : Proto.Wire.fieldString? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨4, .lengthDelimited, m.expected_binding⟩, ⟨5, .lengthDelimited, m.operation⟩,
      ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 1 = some m.invocation :=
    fieldString?_cons_match_utf8 _ _ 1 m.invocation rfl rfl rfl
  have hf2 : Proto.Wire.fieldString? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨4, .lengthDelimited, m.expected_binding⟩, ⟨5, .lengthDelimited, m.operation⟩,
      ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 2 = some m.attempt := by
    rw [fieldString?_cons_skip _ _ 2 (.inl (by intro h; cases h))]
    exact fieldString?_cons_match_utf8 _ _ 2 m.attempt rfl rfl rfl
  have hf3 : Proto.Wire.fieldString? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨4, .lengthDelimited, m.expected_binding⟩, ⟨5, .lengthDelimited, m.operation⟩,
      ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 3 = some m.profile := by
    rw [fieldString?_cons_skip _ _ 3 (.inl (by intro h; cases h)),
      fieldString?_cons_skip _ _ 3 (.inl (by intro h; cases h))]
    exact fieldString?_cons_match_utf8 _ _ 3 m.profile rfl rfl rfl
  have hf4 : Proto.Wire.fieldBytes? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨4, .lengthDelimited, m.expected_binding⟩, ⟨5, .lengthDelimited, m.operation⟩,
      ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 4 = some m.expected_binding := by
    rw [fieldBytes?_cons_skip _ _ 4 (.inl (by intro h; cases h)),
      fieldBytes?_cons_skip _ _ 4 (.inl (by intro h; cases h)),
      fieldBytes?_cons_skip _ _ 4 (.inl (by intro h; cases h))]
    exact fieldBytes?_cons_match _ _ 4 rfl rfl
  have hf5 : Proto.Wire.fieldBytes? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨4, .lengthDelimited, m.expected_binding⟩, ⟨5, .lengthDelimited, m.operation⟩,
      ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 5 = some m.operation := by
    rw [fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h)),
      fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h)),
      fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h)),
      fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h))]
    exact fieldBytes?_cons_match _ _ 5 rfl rfl
  have hf8 : Proto.Wire.fieldString? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨4, .lengthDelimited, m.expected_binding⟩, ⟨5, .lengthDelimited, m.operation⟩,
      ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 8 = some m.authority := by
    rw [fieldString?_cons_skip _ _ 8 (.inl (by intro h; cases h)),
      fieldString?_cons_skip _ _ 8 (.inl (by intro h; cases h)),
      fieldString?_cons_skip _ _ 8 (.inl (by intro h; cases h)),
      fieldString?_cons_skip _ _ 8 (.inl (by intro h; cases h)),
      fieldString?_cons_skip _ _ 8 (.inl (by intro h; cases h))]
    exact fieldString?_cons_match_utf8 _ _ 8 m.authority rfl rfl rfl
  rw [hf1, hf2, hf3, hf4, hf5, hf8]
  rfl

private theorem startAtAuthorityRequest_decode_encode_empty_binding
    (m : hydra_evaluator_v1.StartAtAuthorityRequest)
    (h1 : m.invocation.isEmpty = false) (h2 : m.attempt.isEmpty = false)
    (h3 : m.profile.isEmpty = false) (h4 : m.expected_binding.isEmpty = true)
    (h5 : m.operation.isEmpty = false) (h8 : m.authority.isEmpty = false)
    (hs1 : m.invocation.toUTF8.size < UInt64.size) (hs2 : m.attempt.toUTF8.size < UInt64.size)
    (hs3 : m.profile.toUTF8.size < UInt64.size)
    (hs5 : m.operation.size < UInt64.size) (hs8 : m.authority.toUTF8.size < UInt64.size) :
    hydra_evaluator_v1.StartAtAuthorityRequest.decode
      (hydra_evaluator_v1.StartAtAuthorityRequest.encode m) = .ok m := by
  open Hydra.Transport.Proto.WireRoundtrip in
  have hbEmpty : m.expected_binding = ByteArray.empty :=
    ByteArray.ext (Array.eq_empty_of_size_eq_zero (by simpa [ByteArray.isEmpty] using h4))
  let f1 := Proto.Wire.encodeString ByteArray.empty 1 m.invocation
  let f2 := Proto.Wire.encodeString ByteArray.empty 2 m.attempt
  let f3 := Proto.Wire.encodeString ByteArray.empty 3 m.profile
  let f5 := Proto.Wire.encodeBytes ByteArray.empty 5 m.operation
  let f8 := Proto.Wire.encodeString ByteArray.empty 8 m.authority
  let buf := f1 ++ f2 ++ f3 ++ f5 ++ f8
  have henc : hydra_evaluator_v1.StartAtAuthorityRequest.encode m = buf :=
    startAtAuthorityRequest_encode_eq_empty_binding m h1 h2 h3 h4 h5 h8
  have hdec : Proto.Wire.decodeFields (Bytes.Slice.ofByteArray buf) =
      .ok #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
            ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
            ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
            ⟨5, .lengthDelimited, m.operation⟩,
            ⟨8, .lengthDelimited, m.authority.toUTF8⟩] := by
    unfold Proto.Wire.decodeFields
    have e1 : buf = ByteArray.empty ++ f1 ++ (f2 ++ f3 ++ f5 ++ f8) := by
      simp only [buf, ByteArray.empty_append, ByteArray.append_assoc]
    have e2 : buf = f1 ++ f2 ++ (f3 ++ f5 ++ f8) := by simp only [buf, ByteArray.append_assoc]
    have e3 : buf = (f1 ++ f2) ++ f3 ++ (f5 ++ f8) := by simp only [buf, ByteArray.append_assoc]
    have e5 : buf = (f1 ++ f2 ++ f3) ++ f5 ++ f8 := by simp only [buf, ByteArray.append_assoc]
    have e8 : buf = (f1 ++ f2 ++ f3 ++ f5) ++ f8 ++ ByteArray.empty := by
      simp only [buf, ByteArray.append_empty, ByteArray.append_assoc]
    have s1 := decodeFieldsAux_step_string 1 (by decide) m.invocation hs1
      ByteArray.empty (f2 ++ f3 ++ f5 ++ f8) #[]
    rw [← e1, show ByteArray.empty.size = 0 from rfl, Nat.zero_add,
      show (#[] : Array Proto.Wire.Field).push ⟨1, .lengthDelimited, m.invocation.toUTF8⟩ =
        #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩] from rfl] at s1
    have s2 := decodeFieldsAux_step_string 2 (by decide) m.attempt hs2 f1 (f3 ++ f5 ++ f8)
      #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩]
    rw [← e2,
      show (#[⟨1, .lengthDelimited, m.invocation.toUTF8⟩] : Array Proto.Wire.Field).push
        ⟨2, .lengthDelimited, m.attempt.toUTF8⟩ =
        #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩] from rfl] at s2
    have s3 := decodeFieldsAux_step_string 3 (by decide) m.profile hs3 (f1 ++ f2) (f5 ++ f8)
      #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩]
    rw [← e3, ByteArray.size_append,
      show (#[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
        ⟨2, .lengthDelimited, m.attempt.toUTF8⟩] : Array Proto.Wire.Field).push
        ⟨3, .lengthDelimited, m.profile.toUTF8⟩ =
        #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
          ⟨3, .lengthDelimited, m.profile.toUTF8⟩] from rfl] at s3
    have s5 := decodeFieldsAux_step_bytes 5 (by decide) m.operation hs5 (f1 ++ f2 ++ f3) f8
      #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
        ⟨3, .lengthDelimited, m.profile.toUTF8⟩]
    rw [← e5, ByteArray.size_append, ByteArray.size_append,
      show (#[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
        ⟨3, .lengthDelimited, m.profile.toUTF8⟩] : Array Proto.Wire.Field).push
        ⟨5, .lengthDelimited, m.operation⟩ =
        #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
          ⟨3, .lengthDelimited, m.profile.toUTF8⟩, ⟨5, .lengthDelimited, m.operation⟩] from rfl] at s5
    have s8 := decodeFieldsAux_step_string 8 (by decide) m.authority hs8 (f1 ++ f2 ++ f3 ++ f5)
      ByteArray.empty
      #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
        ⟨3, .lengthDelimited, m.profile.toUTF8⟩, ⟨5, .lengthDelimited, m.operation⟩]
    rw [← e8, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
      show (#[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
        ⟨3, .lengthDelimited, m.profile.toUTF8⟩, ⟨5, .lengthDelimited, m.operation⟩] : Array Proto.Wire.Field).push
        ⟨8, .lengthDelimited, m.authority.toUTF8⟩ =
        #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩, ⟨2, .lengthDelimited, m.attempt.toUTF8⟩,
          ⟨3, .lengthDelimited, m.profile.toUTF8⟩, ⟨5, .lengthDelimited, m.operation⟩,
          ⟨8, .lengthDelimited, m.authority.toUTF8⟩] from rfl] at s8
    rw [s1, s2, s3, s5, s8,
      show f1.size + f2.size + f3.size + f5.size +
        (Proto.Wire.encodeString ByteArray.empty 8 m.authority).size = buf.size by
          simp only [buf, ByteArray.size_append]; rfl]
    exact decodeFieldsAux_end buf _
  rw [henc]
  unfold hydra_evaluator_v1.StartAtAuthorityRequest.decode
  rw [hdec]
  simp only [bind, Except.bind, pure, Except.pure]
  have hf1 : Proto.Wire.fieldString? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨5, .lengthDelimited, m.operation⟩, ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 1 =
      some m.invocation :=
    fieldString?_cons_match_utf8 _ _ 1 m.invocation rfl rfl rfl
  have hf2 : Proto.Wire.fieldString? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨5, .lengthDelimited, m.operation⟩, ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 2 =
      some m.attempt := by
    rw [fieldString?_cons_skip _ _ 2 (.inl (by intro h; cases h))]
    exact fieldString?_cons_match_utf8 _ _ 2 m.attempt rfl rfl rfl
  have hf3 : Proto.Wire.fieldString? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨5, .lengthDelimited, m.operation⟩, ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 3 =
      some m.profile := by
    rw [fieldString?_cons_skip _ _ 3 (.inl (by intro h; cases h)),
      fieldString?_cons_skip _ _ 3 (.inl (by intro h; cases h))]
    exact fieldString?_cons_match_utf8 _ _ 3 m.profile rfl rfl rfl
  have hf4 : Proto.Wire.fieldBytes? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨5, .lengthDelimited, m.operation⟩, ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 4 = none := by
    rw [fieldBytes?_cons_skip _ _ 4 (.inl (by intro h; cases h)),
      fieldBytes?_cons_skip _ _ 4 (.inl (by intro h; cases h)),
      fieldBytes?_cons_skip _ _ 4 (.inl (by intro h; cases h)),
      fieldBytes?_cons_skip _ _ 4 (.inl (by intro h; cases h)),
      fieldBytes?_cons_skip _ _ 4 (.inl (by intro h; cases h))]
    exact fieldBytes?_nil 4
  have hf5 : Proto.Wire.fieldBytes? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨5, .lengthDelimited, m.operation⟩, ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 5 =
      some m.operation := by
    rw [fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h)),
      fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h)),
      fieldBytes?_cons_skip _ _ 5 (.inl (by intro h; cases h))]
    exact fieldBytes?_cons_match _ _ 5 rfl rfl
  have hf8 : Proto.Wire.fieldString? #[⟨1, .lengthDelimited, m.invocation.toUTF8⟩,
      ⟨2, .lengthDelimited, m.attempt.toUTF8⟩, ⟨3, .lengthDelimited, m.profile.toUTF8⟩,
      ⟨5, .lengthDelimited, m.operation⟩, ⟨8, .lengthDelimited, m.authority.toUTF8⟩] 8 =
      some m.authority := by
    rw [fieldString?_cons_skip _ _ 8 (.inl (by intro h; cases h)),
      fieldString?_cons_skip _ _ 8 (.inl (by intro h; cases h)),
      fieldString?_cons_skip _ _ 8 (.inl (by intro h; cases h)),
      fieldString?_cons_skip _ _ 8 (.inl (by intro h; cases h))]
    exact fieldString?_cons_match_utf8 _ _ 8 m.authority rfl rfl rfl
  rw [hf1, hf2, hf3, hf4, hf5, hf8]
  cases m
  simp_all

private theorem decodeRequest_encode_of_valid {id : Id} {q : Submission}
    (hvalid : (identity q).validate = .ok ())
    (hsize : (encode id (identity q)).size ≤ Wire.maxAuthorityRequestBytes) :
    decodeRequest (encode id (identity q)) = .ok (id.val, identity q) := by
  open Hydra.Transport.Proto.WireRoundtrip in
  have hfields : Profiles.validKey q.request.profile = true ∧
      Profiles.validOperation q.operation = true := by
    unfold Prelaunch.Request.validate at hvalid
    split at hvalid
    · rename_i good
      simp only [Bool.and_eq_true, beq_iff_eq] at good
      exact ⟨good.1.1, good.1.2⟩
    · cases hvalid
  obtain ⟨hkey, hop⟩ := hfields
  obtain ⟨hkeyNE, hkeySz⟩ := Legacy.validKey_props hkey
  obtain ⟨hopSz, hopNE⟩ := Legacy.validOperation_props hop
  have hauthNE := Legacy.validAuthority_isEmpty id.property
  have hs1NE := toString_uint64_isEmpty q.request.attempt.invocation
  have hs2NE := toString_uint64_isEmpty q.request.attempt.number
  have hs1Sz := toString_uint64_utf8ByteSize_le q.request.attempt.invocation
  have hs2Sz := toString_uint64_utf8ByteSize_le q.request.attempt.number
  let msg : hydra_evaluator_v1.StartAtAuthorityRequest :=
    ⟨toString q.request.attempt.invocation, toString q.request.attempt.number,
      q.request.profile, q.binding, q.operation, id.val⟩
  have hu64 : UInt64.size = 18446744073709551616 := rfl
  have hmax : Wire.maxAuthorityRequestBytes = 65536 + 1024 + 3 := rfl
  have hrt : hydra_evaluator_v1.StartAtAuthorityRequest.decode
      (hydra_evaluator_v1.StartAtAuthorityRequest.encode msg) = .ok msg := by
    cases hbind : q.binding.isEmpty
    · have hreqEq : encode id (identity q) =
          Proto.Wire.encodeString ByteArray.empty 1 msg.invocation ++
          Proto.Wire.encodeString ByteArray.empty 2 msg.attempt ++
          Proto.Wire.encodeString ByteArray.empty 3 msg.profile ++
          Proto.Wire.encodeBytes ByteArray.empty 4 msg.expected_binding ++
          Proto.Wire.encodeBytes ByteArray.empty 5 msg.operation ++
          Proto.Wire.encodeString ByteArray.empty 8 msg.authority :=
        startAtAuthorityRequest_encode_eq msg hs1NE hs2NE hkeyNE hbind hopNE hauthNE
      have hbindSz : q.binding.size < UInt64.size := by
        have hle : q.binding.size ≤ (encode id (identity q)).size := by
          rw [hreqEq]; simp only [ByteArray.size_append, encodeBytes_size, msg]; omega
        rw [hu64]; omega
      have hauthSz : id.val.toUTF8.size < UInt64.size := by
        have hle : id.val.toUTF8.size ≤ (encode id (identity q)).size := by
          rw [hreqEq]; simp only [ByteArray.size_append, encodeString_size, msg]; omega
        rw [hu64]; omega
      exact startAtAuthorityRequest_decode_encode msg hs1NE hs2NE hkeyNE hbind hopNE hauthNE
        (by dsimp only [msg]; rw [hu64]; omega) (by dsimp only [msg]; rw [hu64]; omega)
        (by dsimp only [msg]; rw [hu64]; omega)
        hbindSz (by dsimp only [msg]; rw [hu64]; omega) hauthSz
    · have hreqEq : encode id (identity q) =
          Proto.Wire.encodeString ByteArray.empty 1 msg.invocation ++
          Proto.Wire.encodeString ByteArray.empty 2 msg.attempt ++
          Proto.Wire.encodeString ByteArray.empty 3 msg.profile ++
          Proto.Wire.encodeBytes ByteArray.empty 5 msg.operation ++
          Proto.Wire.encodeString ByteArray.empty 8 msg.authority :=
        startAtAuthorityRequest_encode_eq_empty_binding msg hs1NE hs2NE hkeyNE hbind hopNE hauthNE
      have hauthSz : id.val.toUTF8.size < UInt64.size := by
        have hle : id.val.toUTF8.size ≤ (encode id (identity q)).size := by
          rw [hreqEq]; simp only [ByteArray.size_append, encodeString_size, msg]; omega
        rw [hu64]; omega
      exact startAtAuthorityRequest_decode_encode_empty_binding msg hs1NE hs2NE hkeyNE hbind hopNE hauthNE
        (by dsimp only [msg]; rw [hu64]; omega) (by dsimp only [msg]; rw [hu64]; omega)
        (by dsimp only [msg]; rw [hu64]; omega)
        (by dsimp only [msg]; rw [hu64]; omega) hauthSz
  have hcanon := Hydra.Transport.Proto.Strict.decodeCanonical_encode
    (message := "noncanonical authority start request") hrt
  unfold decodeRequest encode
  change (do
    let wire ← Hydra.Transport.Proto.Strict.decodeCanonical
      hydra_evaluator_v1.StartAtAuthorityRequest.decode
      hydra_evaluator_v1.StartAtAuthorityRequest.encode
      (hydra_evaluator_v1.StartAtAuthorityRequest.encode msg)
      "noncanonical authority start request"
    return (wire.authority, Prelaunch.Request.mk (Journal.Attempt.mk (← identifier wire.invocation) (← identifier wire.attempt))
      wire.profile wire.expected_binding wire.operation)) = _
  rw [hcanon]
  simp only [bind, Except.bind, pure, Except.pure, identifier, msg,
    canonicalUInt64_toString q.request.attempt.invocation "start identifier",
    canonicalUInt64_toString q.request.attempt.number "start identifier"]
  rfl

/-- Before a qualified call can receive any response or encounter
transport failure, the exact encoded request satisfies canonical decoding. -/
public theorem submission_codec {result}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok result t) :
    decodeRequest (encode id (identity q)) = .ok (id.val, identity q) ∨
      ∃ message, result = .error (.invalidRequest message) := by
  apply Triple.of_ok run; unfold startAtAuthorityOn callMutation
  set_option experimental.vcgen true in vcgen
  all_goals first
    | (subst_vars; exact .inr ⟨_, rfl⟩)
    | (have hle : (encode id (Authority.identity q)).size ≤ Wire.maxAuthorityRequestBytes := Nat.le_of_not_lt ‹_›
       have hval : (Authority.identity q).validate = .ok () := by
         cases eq : (Authority.identity q).validate with
         | ok => rfl
         | error cause =>
           dsimp only [identity] at *
           simp_all [Authority.identity]
       exact .inl (decodeRequest_encode_of_valid hval hle))

/-- Every nonlocal response or transport failure passed the client validation shared with
Prelaunch, including the token width and the profile key in the binding. -/
private theorem submitted_input {answer}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t)
    (sent : ∀ message, answer ≠ .error (.invalidRequest message)) :
    (identity q).validate = .ok () ∧ Profiles.validOperation q.operation := by
  apply Triple.of_ok run; unfold startAtAuthorityOn callMutation
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars
  all_goals first
    | exact absurd rfl (sent _)
    | (have checked : (Authority.identity q).validate = .ok () := by
         cases eq : (Authority.identity q).validate with
         | ok => rfl | error cause => exact (‹∀ cause, identity.validate = .error cause → False› cause eq).elim
       first | exact checked | (unfold Prelaunch.Request.validate at checked; split at checked; { rename_i f; simp only [Bool.and_eq_true] at f; exact f.1.2 }; contradiction))

private theorem handleOne_inv {status : _root_.Grpc.Status}
    (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (ok : handleOne i.worker server (encode id (identity q)) i.initial = .ok (bytes, status) i.final) :
    (status.code = .ok → server = id ∧ ∃ a, i.applied q (.ok a) ∧ encodeReply id.val (identity q) a = bytes) ∧
    (status.code = .notFound → server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧
      i.initial = i.final) ∧
    (status.code = .failedPrecondition → (server ≠ id ∧ i.initial = i.final) ∨
      (server = id ∧ ((∃ actual, i.worker.profileBinding? q.request.profile = .ok (some actual) ∧
        actual ≠ q.binding ∧ i.initial = i.final) ∨
        (i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧ i.applied q (.error .bindingConflict))))) ∧
    (status.code = .unavailable → server = id ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
      ∃ cause, i.worker.start q.request (some q.binding) (some q.operation) i.initial = .error cause i.final) := by
  obtain ⟨worker, initial, final⟩ := i
  apply Triple.of_ok ok; unfold handleOne handleMutationOne; erw [codec]
  set_option experimental.vcgen true in vcgen
  all_goals (subst_vars; obtain ⟨rfl, rfl⟩ := Prod.mk.inj ‹(_, _) = (bytes, status)›; simp only [beq_iff_eq] at *)
  all_goals first
    | exact absurd ‹_ = Grpc.StatusCode.ok› (by intro h; cases h)
    | exact absurd ‹_ = Grpc.StatusCode.notFound› (by intro h; cases h)
    | exact absurd ‹_ = Grpc.StatusCode.failedPrecondition› (by intro h; cases h)
    | exact absurd ‹_ = Grpc.StatusCode.unavailable› (by intro h; cases h)
    | exact Subtype.ext (show id.val = server.val from ‹_›).symm
    | (have hprof : ∀ b, worker.profileBinding? q.request.profile = .ok (some b) → False := ‹_›
       cases hp : worker.profileBinding? q.request.profile with
       | error => rfl | ok f => cases f with | none => rfl | some b => exact (hprof b hp).elim)
    | (have hb := Legacy.beginReply_inv ‹beginReply _ _ _ _ _ _ = _›
       have heq : server = id := Subtype.ext (show id.val = server.val from ‹_›).symm; subst heq
       have hbind : _ = q.binding := ‹_ = (Authority.identity q).profileBinding›
       have selected : worker.profileBinding? q.request.profile = .ok (some q.binding) := by
         rw [← hbind]; exact ‹worker.profileBinding? _ = _›
       first
       | exact selected | exact hb.1 ‹_ = Grpc.StatusCode.ok›
       | (have unavail := ((Profiles.Service.attributed (hb.2.1 ‹_ = Grpc.StatusCode.notFound›)).2 rfl).1
          change worker.profileBinding? q.request.profile = .ok none at unavail; rw [selected] at unavail; cases unavail)
       | (rcases hb.2.2.1 ‹_ = Grpc.StatusCode.failedPrecondition› with mismatch | conflict
          · exact (Profiles.Service.mismatch mismatch selected).elim
          · exact .inr ⟨rfl, .inr ⟨selected, conflict⟩⟩)
       | exact hb.2.2.2 ‹_ = Grpc.StatusCode.unavailable›)
    | exact .inr ⟨Subtype.ext (show id.val = server.val from ‹_›).symm,
        .inl ⟨_, ‹worker.profileBinding? _ = .ok (some _)›, fun heq => absurd heq ‹¬_ = _›, trivial⟩⟩
    | exact .inl ⟨fun hs => ‹¬id.val = server.val› (congrArg Subtype.val hs.symm), trivial⟩

private theorem issued_of_ok {status : _root_.Grpc.Status}
    (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (ok : handleOne i.worker server (encode id (identity q)) i.initial = .ok (bytes, status) i.final)
    (good : status.code = .ok) : server = id ∧ ∃ a, i.applied q (.ok a) ∧ encodeReply id.val (identity q) a = bytes :=
  (handleOne_inv codec ok).1 good

/-- Invert the actual registered callback. The request decoder assumption
concerns only this submission. The server identity is an output. -/
public theorem issued (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (ok : handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, .ok) i.final) :
    server = id ∧ ∃ a, i.applied q (.ok a) ∧ encodeReply id.val (identity q) a = bytes := by
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton] at ok; exact issued_of_ok codec ok rfl

/-- An accepted receipt fixes the complete canonical response body. -/
public theorem decoded {request : Prelaunch.Request} (ok : decodeReply id request bytes = .ok receipt) :
    encodeReply id.val request receipt.value = bytes := by
  unfold decodeReply at ok
  cases d : StartAtAuthorityReply.decode bytes with
  | error => simp [d, Bind.bind, Except.bind] at ok
  | ok wire =>
    simp only [d, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok; all_goals repeat' first | split at ok | cases ok
    all_goals try contradiction
    all_goals rw [(Wire.checked_value ok).2]; exact beq_iff_eq.mp (by assumption)

private theorem last (answer : Admission) (name request) :
    (encodeReply name request answer).data.back? = some (match answer with | .admitted => 1 | .existing => 2) := by
  have push (n : UInt32) (small : n.toUInt64 < 128) (x : ByteArray) :
      (Proto.Wire.encodeUInt32 x 9 n).data.back? = some n.toUInt8 := by
    rw [Proto.Wire.encodeUInt32, Proto.Wire.encodeVarint]; split <;> [simp [ByteArray.push]; contradiction]
  cases answer <;> unfold encodeReply StartAtAuthorityReply.encode <;>
    simp [apply_ite (fun x : _root_.Id ByteArray => x.run.data.back?), push]

private theorem unique {a b : Admission} {name request} (same : encodeReply name request a = encodeReply name request b) :
    a = b := by
  have eq := congrArg (·.data.back?) same; simp only [last] at eq
  cases a <;> cases b <;> first | rfl | cases eq

/-- The exact request routed to this endpoint under the caller's deadline. -/
public def receive (endpoint : Endpoint) (deadline : Nat) (bytes : ByteArray) :
    IO (Except String _root_.Grpc.CallResult) :=
  endpoint.callCheckedBefore (mutationSpec Wire.authorityMethod) deadline bytes

/-- Match the received body to the designated handler on this physical call.
This premise needs independent evidence even for a canonical response. -/
public def Delivered (i : Invocation) (server id : Id) (q : Submission) (endpoint : Endpoint) (s t : World) : Prop :=
  ∀ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    Hydra.Transport.Grpc.PairedUnary (fun bytes => receive endpoint deadline bytes >>= IO.ofExcept)
      (handleOne i.worker server) (encode id (identity q)) u t i.initial i.final

/-- A status has no canonical echo. Match its code to the designated handler
on this physical call independently of successful body delivery. -/
public def StatusDelivered (i : Invocation) (server id : Id) (q : Submission) (endpoint : Endpoint) (s t : World) : Prop :=
  ∀ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    Hydra.Transport.Grpc.PairedUnaryStatus (fun bytes => receive endpoint deadline bytes >>= IO.ofExcept)
      (handleOne i.worker server) (encode id (identity q)) u t i.initial i.final

/-- The authority check precedes profile lookup. Missing profiles and failed
binding computations both refuse before the service's journal action. -/
private theorem missing {status : _root_.Grpc.Status}
    (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (run : handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, status) i.final)
    (absent : status.code = .notFound) :
    server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧ i.initial = i.final := by
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton] at run; exact (handleOne_inv codec run).2.1 absent

/-- Match admissions to the worker and expose the transport observation for
status replies and failed attempts. Neither alone establishes a service effect. -/
public def Result (i : Invocation) (server id : Id) (q : Submission) (endpoint : Endpoint)
    (s t : World) : Except Error (Receipt id Admission) → Prop
  | .ok r => Delivered i server id q endpoint s t → server = id ∧ i.applied q (.ok r.value)
  | .error (.status status) => Legacy.Received endpoint (fun d => receive endpoint d (encode id (identity q)))
      maxAuthorityReplyBytes (decodeReply id (identity q)) s t (.error (.status status))
  | .error (.transport cause) => ∃ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      receive endpoint deadline (encode id (identity q)) u = .error cause t
  | _ => True

private theorem startAtAuthority_send {answer}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t) :
    (∃ msg, answer = .error (.invalidRequest msg)) ∨
    decodeRequest (encode id (identity q)) = .ok (id.val, identity q) ∧
      ∃ deadline u, endpoint.deadline s = .mk deadline u ∧
        receiveChecked (receive endpoint deadline (encode id (identity q))) (decodeReply id (identity q)) u = .ok answer t := by
  apply Triple.of_ok run; unfold startAtAuthorityOn callMutation receive; set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | (have hle : (encode id (Authority.identity q)).size ≤ Wire.maxAuthorityRequestBytes := Nat.le_of_not_lt ‹_›
       have hval : (Authority.identity q).validate = .ok () := by
         cases eq : (Authority.identity q).validate with
         | ok => rfl
         | error cause => exact (‹∀ cause, identity.validate = Except.error cause → False› cause eq).elim
       exact .inr ⟨decodeRequest_encode_of_valid hval hle, _, _, ‹_›, ‹_›⟩)

/-- Invert the qualified client. No round-trip law for reply bytes is needed. -/
public theorem observed {answer} (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t) :
    Legacy.Received endpoint (fun d => receive endpoint d (encode id (identity q))) maxAuthorityReplyBytes (decodeReply id (identity q)) s t answer ∧
    Result i server id q endpoint s t answer := by
  rcases startAtAuthority_send run with ⟨_, rfl⟩ | ⟨codec, deadline, u, clock, rest⟩
  · exact ⟨trivial, trivial⟩
  have hclock : (liftM endpoint.deadline : IO Nat) s = .ok deadline u := BaseIO.toEIO_eq_ok.mpr clock
  simpa [Legacy.Received, mutationSpec, maxAuthorityReplyBytes] using
    Legacy.receiveChecked_observed (call := fun d => receive endpoint d (encode id (identity q)))
      Legacy.endpoint_callCheckedBefore_framed hclock rest (R := Result i server id q endpoint s t)
      (onOk := by
        rintro r result rfl received code ok paired
        obtain ⟨_, call, good'⟩ := (paired _ _ hclock).handler_ok (Legacy.checked_call_ok received) code
        obtain ⟨same, _, effect, encoded⟩ := issued_of_ok codec call good'
        exact ⟨same, unique (encoded.trans (decoded ok).symm) ▸ effect⟩)
      (onStatus := by rintro status result rfl received rfl codeNe recv; simpa [Result, Legacy.Received, mutationSpec, maxAuthorityReplyBytes] using recv)
      (onTransport := by rintro cause rfl err; exact ⟨_, _, hclock, err⟩) (onOther := by rintro msg (rfl | rfl) <;> trivial)

public theorem attributed {answer} (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t) :
    Result i server id q endpoint s t answer := (observed (i := i) (server := server) run).2

variable {prior : Entry}

private theorem refusal_call {status : _root_.Grpc.Status}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (paired : StatusDelivered i server id q endpoint s t) :
    decodeRequest (encode id (identity q)) = .ok (id.val, identity q) ∧
    ∃ bytes actual, handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, actual) i.final ∧
      actual.code = status.code := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨deadline, u, result, clock, response, _, rfl, failedCode⟩ := attributed (i := i) (server := server) run
  obtain ⟨bytes, actual, call, same⟩ := (paired deadline u clock).refusal (Legacy.checked_call_ok response) failedCode
  rw [← Hydra.Transport.Grpc.oneRequest_singleton (handleOne i.worker server), ← handle] at call
  exact ⟨codec, bytes, actual, call, same⟩

/-- The protocol erases authority labels. Only a refusal from the selected
authority may be projected onto this caller and evaluator. -/
public def RefusalTrace (i : Invocation) (q : Submission) (entry : Entry) (reason : EvaluationStart.Refusal) :=
  Legacy.Exchange i q entry entry (.refused reason) ∧
    (EvaluationStart.caller q.logical (i.heard q entry entry)).MTr .ready [.submit q.logical, .response (.refused reason)] (.refused reason)

private theorem refusal_trace {reason : EvaluationStart.Refusal} (heard : i.heard q prior prior q.logical (.refused reason)) :
    RefusalTrace i q prior reason :=
  ⟨EvaluationStart.exchange_trace _ _ _ _ heard, .stepL ⟨.request, rfl⟩ (.stepL ⟨.refused reason heard, rfl⟩ .refl)⟩

/-- A matched unknown-profile status projects to refusal at any prior journal
state. This identifies no usable binding, without implying the key is absent. -/
private theorem refused {status : _root_.Grpc.Status}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (absent : status.code = .notFound) (paired : StatusDelivered i server id q endpoint s t) :
    server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧
    i.initial = i.final ∧ ∀ initial, Legacy.Exchange i q initial initial (.refused .unknownProfile) ∧
      (EvaluationStart.caller q.logical (i.heard q initial initial)).MTr .ready
        [.submit q.logical, .response (.refused .unknownProfile)] (.refused .unknownProfile) := by
  obtain ⟨codec, _, _, call, same⟩ := refusal_call run paired
  obtain ⟨matched, unavailable, unchanged⟩ := missing codec call (same.trans absent)
  exact ⟨matched, unavailable, unchanged, fun _ => refusal_trace (Legacy.unknownProfile_heard unavailable)⟩

/-- One status code covers two checks before the service call and a
conflict reported by the service. The precheck and the service use the
same immutable profile inventory. -/
private theorem precondition {status : _root_.Grpc.Status}
    (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (call : handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, status) i.final)
    (failed : status.code = .failedPrecondition) :
    (server ≠ id ∧ i.initial = i.final) ∨
    (server = id ∧ ((∃ actual, i.worker.profileBinding? q.request.profile = .ok (some actual) ∧
      actual ≠ q.binding ∧ i.initial = i.final) ∨
      (i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧ i.applied q (.error .bindingConflict)))) := by
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton] at call; exact (handleOne_inv codec call).2.2.1 failed

/-- Matching the handler and authority allows a refusal trace for profile
drift at every journal state. A service conflict requires evidence for
the negative begin decision on the actual journal history. -/
public theorem failed_precondition {status : _root_.Grpc.Status}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (failed : status.code = .failedPrecondition) (paired : StatusDelivered i server id q endpoint s t) :
    (server ≠ id ∧ i.initial = i.final) ∨
    (server = id ∧ ((∃ actual, i.worker.profileBinding? q.request.profile = .ok (some actual) ∧
      actual ≠ q.binding ∧ i.initial = i.final ∧ ∀ initial, RefusalTrace i q initial .bindingMismatch) ∨
    (i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
      i.applied q (.error .bindingConflict) ∧ ∀ initial,
      (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = .conflict → RefusalTrace i q initial .bindingConflict))) := by
  obtain ⟨codec, _, _, call, same⟩ := refusal_call run paired
  rcases precondition codec call (same.trans failed) with wrong | ⟨matched, reason⟩
  · exact .inl wrong
  refine .inr ⟨matched, ?_⟩
  rcases reason with ⟨actual, configured, different, unchanged⟩ | ⟨selected, applied⟩
  · exact .inl ⟨actual, configured, different, unchanged, fun _ => refusal_trace
      ⟨actual, by simp [Submission.logical, configured]; rfl, fun p => different (p _ rfl), rfl⟩⟩
  · refine .inr ⟨selected, applied, fun initial decision => refusal_trace ?_⟩
    have configured : (i.worker.profileBinding? q.logical.profile).toOption.join = some q.binding := by
      rw [show q.logical.profile = q.request.profile from rfl, selected]; rfl
    rcases initial with _ | ⟨original | ⟨original, _⟩⟩
    · cases decision
    all_goals exact ⟨q.binding, original, configured, fun _ eq => Option.some.inj eq,
      by simp [Submission.view, Submission.logical], by simp [Hydra.Evaluation.Prelaunch.begin] at decision; exact Ne.symm decision,
      by simp [Submission.view, Submission.logical]⟩

/-- A correlated unavailable status identifies the qualified worker's
IO error. On a managed profile the exact callback failed. Nothing in the
status distinguishes failure before begin from failure after commit. -/
public theorem unavailable {status : _root_.Grpc.Status} {start : Profiles.ManagedStart}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (failed : status.code = .unavailable) (paired : StatusDelivered i server id q endpoint s t)
    (managed : i.worker.Managed q.request.profile start) :
    server = id ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
      ∃ (profile : Profiles.Profile) (executable : String) (cause : IO.Error),
        profile.binding executable = q.binding ∧
        i.worker.start q.request (some q.binding) (some q.operation) i.initial = .error cause i.final ∧
        start q.request.attempt profile executable q.operation i.initial = .error cause i.final := by
  have valid := (submitted_input run (by intro _ h; cases h)).2
  obtain ⟨codec, _, _, call, linked⟩ := refusal_call run paired
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton] at call
  obtain ⟨same, configured, cause, effect⟩ := (handleOne_inv codec call).2.2.2 (linked.trans failed)
  obtain ⟨profile, exe, binding, _, error⟩ := Profiles.Service.managed_failure (request := q.request) (s := i.initial) (t := i.final) managed configured valid
  exact ⟨same, configured, profile, exe, cause, binding, effect, error cause effect⟩

/-- Project the checked admission at the selected journal. The logical
exchange retains the binding and operation but erases the authority. -/
public theorem accepted (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (paired : Delivered i server id q endpoint s t) (faithful : i.Faithful q prior) :
    let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
    server = id ∧ i.applied q (.ok receipt.value) ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
    i.heard q prior after q.logical (.accepted (Legacy.admission receipt.value)) ∧
    Legacy.Exchange i q prior after (.accepted (Legacy.admission receipt.value)) := by
  obtain ⟨same, effect⟩ := (attributed (i := i) (server := server) run) paired
  exact ⟨same, Invocation.exchange effect faithful⟩

open AsyncEvaluationStart (transport Envelope)

/-- A qualified retry can use a different endpoint. The successful hidden
handler and retention of its decision must be established separately from
the client's transport failure and the two matching authority labels. -/
public theorem retry {old : Endpoint} {x y : World} {cause : IO.Error} {first : Invocation} {original : Id} {initial : Entry}
    (cut : startAtAuthorityOn old id q.request q.binding q.operation x = .ok (.error (.transport cause)) y)
    (hidden : handle first.worker original #[encode id (identity q)] first.initial = .ok (bytes, .ok) first.final)
    (start : first.Faithful q initial) (kept : Hydra.Evaluation.Prelaunch.Extends (Hydra.Evaluation.Prelaunch.begin initial q.source).2 prior)
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (paired : Delivered i server id q endpoint s t) (faithful : i.Faithful q prior) :
    (∃ deadline u, (liftM old.deadline : IO Nat) x = .ok deadline u ∧ receive old deadline (encode id (identity q)) u = .error cause y) ∧
    original = id ∧ server = id ∧
    (∃ a, first.applied q (.ok a) ∧ (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = Profiles.Service.decision a) ∧
    receipt.value = .existing ∧
    (transport q.logical (Legacy.retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)] (.complete 1 .existing) := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨oldId, a, applied, _⟩ := issued codec hidden
  obtain ⟨newId, effect⟩ := (attributed (i := i) (server := server) run) paired
  exact ⟨attributed (i := first) (server := original) cut, oldId, newId, ⟨a, applied, start a applied⟩, Invocation.retry effect faithful kept⟩

/-- Both winner kinds permit replay. The source is scoped to the
attempt, including the invocation number, in the chosen prior history. -/
public def Retained (entries : Journal.Attempt → Entry) (request : Prelaunch.Request) : Prop :=
  entries request.attempt = some (.producer request.source) ∨ ∃ outcome, entries request.attempt = some (.stopped request.source outcome)

/-- Unified transport refinement for `StartAtAuthority` against an immutable
managed `Profiles.Service`:
- paired `OK` replies identify the selected authority, immutable profile
  binding, valid operation token, managed handler invocation, and logical
  `EvaluationStart` exchange (with `.existing` witnessing an occupied prior
  entry);
- paired `failedPrecondition` replies partition exhaustively into wrong
  authority, profile binding drift (`RefusalTrace .bindingMismatch`), or
  retained journal conflict (`RefusalTrace .bindingConflict` on negative
  `begin`);
- paired `notFound` replies witness an unavailable profile with unchanged
  state;
- paired `unavailable` replies attribute the IO error to the managed handler
  without distinguishing pre-commit failure from hidden commit. -/
public theorem transport_refinement
    {id server : Id} {endpoint : Endpoint} {q : Submission} {i : Invocation}
    {prior : Entry} {start : Profiles.ManagedStart} {s t : World}
    (managed : i.worker.Managed q.request.profile start)
    (faithful : i.Faithful q prior) :
    (∀ receipt : Receipt id Profiles.Admission,
      startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t →
      Delivered i server id q endpoint s t →
      let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
      server = id ∧ Profiles.validOperation q.operation ∧
      i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
      (∃ (profile : Profiles.Profile) (exe : String), profile.binding exe = q.binding ∧
        start q.request.attempt profile exe q.operation i.initial =
          .ok (Profiles.Service.decision receipt.value) i.final) ∧
      (receipt.value = .existing → prior ≠ none) ∧
      Legacy.Exchange i q prior after (.accepted (Legacy.admission receipt.value))) ∧
    (∀ status : _root_.Grpc.Status,
      startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t →
      StatusDelivered i server id q endpoint s t →
      (status.code = .failedPrecondition →
        (server ≠ id ∧ i.initial = i.final) ∨
        (server = id ∧ ((∃ actual, i.worker.profileBinding? q.request.profile = .ok (some actual) ∧
          actual ≠ q.binding ∧ i.initial = i.final ∧ ∀ initial, RefusalTrace i q initial .bindingMismatch) ∨
        (i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
          i.applied q (.error .bindingConflict) ∧ ∀ initial,
          (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = .conflict →
            RefusalTrace i q initial .bindingConflict)))) ∧
      (status.code = .notFound →
        server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧
        i.initial = i.final) ∧
      (status.code = .unavailable →
        server = id ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
        ∃ (profile : Profiles.Profile) (exe : String) (cause : IO.Error),
          profile.binding exe = q.binding ∧
          i.worker.start q.request (some q.binding) (some q.operation) i.initial = .error cause i.final ∧
          start q.request.attempt profile exe q.operation i.initial = .error cause i.final)) := by
  refine ⟨?_, ?_⟩
  · intro receipt run paired
    obtain ⟨hserver, happ, hbind, _, hexch⟩ := accepted run paired faithful
    obtain ⟨hvalid, _, profile, exe, hprofBind, hcall⟩ := Profiles.Service.managed_admission managed happ
    refine ⟨hserver, hvalid, hbind, ⟨profile, exe, hprofBind, hcall⟩, ?_, hexch⟩
    intro hexist hnone
    have hdec := faithful receipt.value happ
    rw [hexist, hnone] at hdec
    cases hdec
  · intro status run paired
    refine ⟨fun hfp => failed_precondition run hfp paired,
      fun hnf => let ⟨hs, hu, hsame, _⟩ := refused run hnf paired; ⟨hs, hu, hsame⟩,
      fun hun => unavailable run hun paired managed⟩

end Hydra.Evaluator.Grpc.Start.Authority
