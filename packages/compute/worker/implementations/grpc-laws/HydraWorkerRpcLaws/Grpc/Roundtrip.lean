module

public import HydraWorkerRpc.Grpc
public import HydraWorkerRpc.Grpc.Activities
public import HydraWorkerRpc.Grpc.Footprint
public import HydraWorkerRpc.Grpc.Footprint.Group
public import HydraWorkerRpc.Grpc.Joint
public import HydraTransport.Proto.Strict
public import HydraTransportLaws.Proto.ProtoSchema
public import HydraTransportLaws.Proto.ProtoSchema.MessageIso
public import HydraTransportLaws.Proto.StrictRoundtrip
public import HydraTransportLaws.Proto.WireRoundtrip
import all HydraWorker.ReservationScope.Core
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.Grpc.Activities
import all HydraWorkerRpc.Grpc.Activities.Generated
import all HydraWorkerRpc.Grpc.DispatchCodec
import all HydraWorkerRpc.Grpc.Footprint
import all HydraWorkerRpc.Grpc.Footprint.Generated
import all HydraWorkerRpc.Grpc.Footprint.Group
import all HydraWorkerRpc.Grpc.Joint
import all HydraWorkerRpc.Grpc.Joint.Generated
import all HydraWorkerRpc.Grpc.Wire
import all HydraTransport.Proto.Strict
import all Proto.Wire
import Std.Data.String.ToNat
import all Init.Data.Nat.ToString
import all Init.Data.String.Basic

/-! `ProtoSchema`/`MessageIso`-backed request round-trip laws for `HeldDispatch`,
`Evidence`, `ControlRequest`, `JointRequest`, and `ActivityQuery`. -/

namespace Hydra.WorkerRpcLaws.Roundtrip

open Hydra.Transport.Proto
open Hydra.Transport.Proto.ProtoSchema
open Hydra.Transport.Proto.WireRoundtrip

/-! ### Canonical decimal helpers -/

public theorem canonicalNat_toString (n : Nat) (label : String) :
    Strict.canonicalNat (toString n) label = .ok n := by
  unfold Strict.canonicalNat
  have hstr : toString n = n.repr := rfl
  have hnat : n.repr.toNat? = some n := Nat.toNat?_repr n
  rw [hstr, hnat]
  simp only [toString, beq_self_eq_true, ↓reduceIte]
  rfl

public theorem canonicalNat_ok_toString {s label : String} {n : Nat}
    (h : Strict.canonicalNat s label = .ok n) : toString n = s := by
  unfold Strict.canonicalNat at h
  cases hn : s.toNat? with
  | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
  | some val =>
    simp only [hn, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    split at h
    · rename_i heq; cases h; exact eq_of_beq heq
    · cases h

public theorem toString_nat_isEmpty (n : Nat) : (toString n).isEmpty = false := by
  have hpos : 0 < n.repr.length := Nat.length_repr_pos
  rw [Bool.eq_false_iff]
  intro h
  have hempty : n.repr = "" := String.isEmpty_iff.mp h
  rw [hempty] at hpos; simp at hpos

public theorem toNat?_option_elim (o : Option Nat) : (o.elim "" toString).toNat? = o := by
  cases o with
  | none =>
    exact String.toNat?_eq_none_iff.mpr (by
      rw [← String.isNat_toSlice, Bool.eq_false_iff]; intro h
      have := (String.Slice.isNat_iff.mp h).1; simp at this)
  | some n => exact Nat.toNat?_repr n

/-! ### 1. `HeldDispatch`, `Evidence`, and `ControlRequest` -/

open Hydra.Agent.Control (DispatchHandle Evidence)
open hydra_worker_v1 (HeldDispatch ControlRequest)

public theorem encodeHandle_isEmpty (h : DispatchHandle) :
    (Hydra.Agent.Grpc.encodeHandle h).isEmpty = false := by
  unfold Hydra.Agent.Grpc.encodeHandle HeldDispatch.encode MessageIso.encode HeldDispatch.iso
  have h1 := shouldEmit_text (num := 1) (toString_uint64_isEmpty h.key.request)
  have hcons := encodeSchema_cons ⟨1, .text, false⟩
    [⟨2, .text, false⟩, ⟨3, .text, false⟩, ⟨4, .text, false⟩, ⟨5, .text, false⟩, ⟨6, .text, false⟩]
    (toString h.key.request)
    (toString h.key.generation, toString h.dispatch.operation,
     toString h.dispatch.claimant, toString h.dispatch.assignment, h.dispatch.descriptor, PUnit.unit)
  have hp : 0 < (encodeField ByteArray.empty ⟨1, .text, false⟩ (toString h.key.request)).size := by
    unfold encodeField; rw [ite_eq_left h1]
    exact encodeBytes_pos 1 (toString h.key.request).toUTF8
  have hsz : 0 < (encodeSchema HeldDispatch.schema
      (toString h.key.request, toString h.key.generation, toString h.dispatch.operation,
       toString h.dispatch.claimant, toString h.dispatch.assignment, h.dispatch.descriptor, PUnit.unit)).size := by
    change 0 < (encodeSchema (⟨1, .text, false⟩ :: _) (_, _)).size
    rw [hcons, ByteArray.size_append]; omega
  exact bytearray_isEmpty_false_of_pos hsz

public theorem decodeHandle_encodeHandle {h : DispatchHandle}
    (hv : Hydra.Agent.Grpc.validHandle h = true) :
    Hydra.Agent.Grpc.decodeHandle (Hydra.Agent.Grpc.encodeHandle h) = .ok h := by
  unfold Hydra.Agent.Grpc.validHandle at hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
  obtain ⟨⟨hprof, hdesc⟩, hsize⟩ := hv
  let m : HeldDispatch :=
    ⟨toString h.key.request, toString h.key.generation, toString h.dispatch.operation,
     toString h.dispatch.claimant, toString h.dispatch.assignment, h.dispatch.descriptor⟩
  have hstrict : Strict.checkPrefixRequired (HeldDispatch.encode m) 6
      (Array.replicate 6 .text) (some Hydra.Agent.Grpc.maxDispatchBytes) "worker control" = .ok () :=
    HeldDispatch.iso.checkPrefixRequired_encode m 6 (Array.replicate 6 .text)
      Hydra.Agent.Grpc.maxDispatchBytes "worker control"
      ⟨by decide, by decide⟩
      (by intro f hf; simp only [HeldDispatch.schema, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨.text, rfl, rfl⟩)
      ⟨fun _ => shouldEmit_text (toString_uint64_isEmpty _),
       fun _ => shouldEmit_text (toString_uint64_isEmpty _),
       fun _ => shouldEmit_text (toString_uint64_isEmpty _),
       fun _ => shouldEmit_text (toString_uint64_isEmpty _),
       fun _ => shouldEmit_text (toString_nat_isEmpty _),
       fun _ => shouldEmit_text hprof,
       trivial⟩
      (by intro idx hlt _; simp only [Array.size_replicate] at hlt
          match idx with
          | 0 => exact ⟨⟨1, .text, false⟩, by simp [HeldDispatch.schema], rfl⟩
          | 1 => exact ⟨⟨2, .text, false⟩, by simp [HeldDispatch.schema], rfl⟩
          | 2 => exact ⟨⟨3, .text, false⟩, by simp [HeldDispatch.schema], rfl⟩
          | 3 => exact ⟨⟨4, .text, false⟩, by simp [HeldDispatch.schema], rfl⟩
          | 4 => exact ⟨⟨5, .text, false⟩, by simp [HeldDispatch.schema], rfl⟩
          | 5 => exact ⟨⟨6, .text, false⟩, by simp [HeldDispatch.schema], rfl⟩
          | _ + 6 => omega)
      (fitsStrict_all_of_le _ _ _ (by decide) hsize (by decide))
      hsize
  have hdec : HeldDispatch.decode (HeldDispatch.encode m) = .ok m :=
    HeldDispatch.iso.decode_encode m (fun _ => rfl) ⟨by decide, by decide⟩
      (Nat.lt_of_le_of_lt hsize (by decide))
  have hdef : Hydra.Agent.Grpc.encodeHandle h = HeldDispatch.encode m := rfl
  unfold Hydra.Agent.Grpc.decodeHandle
  rw [hdef, hstrict, hdec]
  simp only [bind, Except.bind, pure, Except.pure, hdesc, ↓reduceIte,
    canonicalUInt64_toString, canonicalNat_toString, m]

public theorem decodeEvidence_encodeEvidence {e : Evidence}
    (hv : Hydra.Agent.Grpc.validEvidence e = true) :
    Hydra.Agent.Grpc.decodeEvidence (Hydra.Agent.Grpc.encodeEvidence e) = .ok e := by
  unfold Hydra.Agent.Grpc.validEvidence at hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hsize⟩ := hv
  let m : hydra_worker_v1.Evidence := ⟨e.derivationPath, e.outputName, e.outputPath⟩
  have hstrict : Strict.checkPrefixRequired (hydra_worker_v1.Evidence.encode m) 3
      (Array.replicate 3 .text) (some 32768) "worker control" = .ok () :=
    hydra_worker_v1.Evidence.iso.checkPrefixRequired_encode m 3 (Array.replicate 3 .text)
      32768 "worker control"
      ⟨by decide, by decide⟩
      (by intro f hf; simp only [hydra_worker_v1.Evidence.schema, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl <;> exact ⟨.text, rfl, rfl⟩)
      (by simp [hydra_worker_v1.Evidence.schema, hydra_worker_v1.Evidence.iso, AllRequiredEmitted, m,
            shouldEmit_text h1, shouldEmit_text h2, shouldEmit_text h3])
      (by intro idx hlt _; simp only [Array.size_replicate] at hlt
          match idx with
          | 0 => exact ⟨⟨1, .text, false⟩, by simp [hydra_worker_v1.Evidence.schema], rfl⟩
          | 1 => exact ⟨⟨2, .text, false⟩, by simp [hydra_worker_v1.Evidence.schema], rfl⟩
          | 2 => exact ⟨⟨3, .text, false⟩, by simp [hydra_worker_v1.Evidence.schema], rfl⟩
          | _ + 3 => omega)
      (fitsStrict_all_of_le _ _ _ (by decide) hsize (by decide))
      hsize
  have hdec : hydra_worker_v1.Evidence.decode (hydra_worker_v1.Evidence.encode m) = .ok m :=
    hydra_worker_v1.Evidence.iso.decode_encode m (fun _ => rfl) ⟨by decide, by decide⟩
      (Nat.lt_of_le_of_lt hsize (by decide))
  have hne : (!(e.derivationPath.isEmpty) && !(e.outputName.isEmpty) && !(e.outputPath.isEmpty)) = true := by
    simp [h1, h2, h3]
  unfold Hydra.Agent.Grpc.decodeEvidence
  show (do
    Strict.checkPrefixRequired (hydra_worker_v1.Evidence.encode m) 3
      (Array.replicate 3 .text) (some 32768) "worker control"
    let wire ← hydra_worker_v1.Evidence.decode (hydra_worker_v1.Evidence.encode m)
    unless !wire.derivation_path.isEmpty && !wire.output_name.isEmpty && !wire.output_path.isEmpty do
      throw "worker evidence requires the derivation, output name, and output path"
    return (⟨wire.derivation_path, wire.output_name, wire.output_path⟩ : Evidence)) = .ok e
  rw [hstrict, hdec]
  simp only [bind, Except.bind, pure, Except.pure, m, hne, ↓reduceIte]

public theorem decodeRequest_encodeRequest {request : Hydra.Agent.Grpc.Request} {scope : String}
    (hv : Hydra.Agent.Grpc.validRequest request scope = true) :
    Hydra.Agent.Grpc.decodeRequest (Hydra.Agent.Grpc.encodeRequest request scope) =
      .ok (request, scope) := by
  unfold Hydra.Agent.Grpc.validRequest at hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hscope, hhandle⟩, hcmd⟩, hsize⟩ := hv
  let m : ControlRequest :=
    ⟨Hydra.Agent.Grpc.encodeHandle request.handle, request.command.code,
     request.command.data, scope⟩
  have hdispNe := encodeHandle_isEmpty request.handle
  have hopNe : request.command.code ≠ 0 := by
    have hcases : ∀ c : Hydra.Agent.Control.Command, Hydra.Agent.Grpc.Command.code c ≠ 0 := by
      intro c; cases c <;> simp [Hydra.Agent.Grpc.Command.code]
    exact hcases request.command
  have hfits : FitsStrictSchema ControlRequest.schema (ControlRequest.iso.toValues m) :=
    fitsStrict_cons_of_le (by decide) hsize (fun _ => size_pos_of_isEmpty_false hdispNe) <|
    fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..) hsize) trivial <|
    fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..)
      (Nat.le_trans (encodeSchema_tail_le ..) hsize))
      (fun he => size_pos_of_isEmpty_false (by simp [shouldEmit, ScalarKind.isDefault] at he; exact he)) <|
    fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..)
      (Nat.le_trans (encodeSchema_tail_le ..) (Nat.le_trans (encodeSchema_tail_le ..) hsize))) trivial trivial
  have hstrict : Strict.checkPrefixRequired (ControlRequest.encode m) 2
      #[.nonEmptyMessage, .uint32, .nonEmptyMessage, .text] (some 32768) "worker control" = .ok () :=
    ControlRequest.iso.checkPrefixRequired_encode m 2
      #[.nonEmptyMessage, .uint32, .nonEmptyMessage, .text] 32768 "worker control"
      ⟨by decide, by decide⟩
      (by intro f hf; simp only [ControlRequest.schema, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl
          · exact ⟨.nonEmptyMessage, rfl, rfl⟩
          · exact ⟨.uint32, rfl, rfl⟩
          · exact ⟨.nonEmptyMessage, rfl, rfl⟩
          · exact ⟨.text, rfl, rfl⟩)
      (by simp [ControlRequest.schema, ControlRequest.iso, AllRequiredEmitted, m,
            shouldEmit_nonEmpty hdispNe, shouldEmit_uint32 hopNe])
      (by intro idx hlt hreq
          match idx with
          | 0 => exact ⟨⟨1, .nonEmptyMessage, false⟩, by simp [ControlRequest.schema], rfl⟩
          | 1 => exact ⟨⟨2, .uint32, false⟩, by simp [ControlRequest.schema], rfl⟩
          | 2 | 3 => simp at hreq
          | _ + 4 => change _ < 4 at hlt; omega)
      hfits hsize
  have hdec : ControlRequest.decode (ControlRequest.encode m) = .ok m :=
    ControlRequest.iso.decode_encode m (fun _ => rfl) ⟨by decide, by decide⟩
      (Nat.lt_of_le_of_lt hsize (by decide))
  have hsc : (scope.isEmpty || Hydra.Agent.ReservationScope.valid scope) = true := by
    cases hscope with | inl h => simp [h] | inr h => simp [h]
  unfold Hydra.Agent.Grpc.decodeRequest
  change (do
    Strict.checkPrefixRequired (ControlRequest.encode m) 2
      #[.nonEmptyMessage, .uint32, .nonEmptyMessage, .text] (some 32768) "worker control"
    let wire ← ControlRequest.decode (ControlRequest.encode m)
    let handle ← Hydra.Agent.Grpc.decodeHandle wire.dispatch
    unless wire.reservation_scope.isEmpty || Hydra.Agent.ReservationScope.valid wire.reservation_scope do
      throw "invalid worker reservation scope"
    unless wire.operation == 6 || wire.evidence.isEmpty do throw "evidence is only supplied to completion"
    let command ← match wire.operation with
      | 1 => pure Hydra.Protocol.WorkerControl.Command.bind
      | 2 => pure .start
      | 3 => pure .observe
      | 4 => pure .revoke
      | 5 => pure .confirmQuiescence
      | 6 => Hydra.Protocol.WorkerControl.Command.complete <$> Hydra.Agent.Grpc.decodeEvidence wire.evidence
      | 7 => pure .settle
      | _ => throw "unknown worker command"
    let req : Hydra.Agent.Grpc.Request := ⟨handle, command⟩
    if let .complete _ := command then
      unless ControlRequest.encode m == Hydra.Agent.Grpc.encodeRequest req wire.reservation_scope do
        throw "noncanonical worker completion request"
    return (req, wire.reservation_scope)) = .ok (request, scope)
  rw [hstrict, hdec]
  simp only [bind, Except.bind, pure, Except.pure, m, decodeHandle_encodeHandle hhandle, hsc, ↓reduceIte]
  rcases request with ⟨rh, rc⟩
  cases rc with
  | complete e =>
    simp [Hydra.Agent.Grpc.Command.code, Hydra.Agent.Grpc.Command.data,
      decodeEvidence_encodeEvidence hcmd, Hydra.Agent.Grpc.encodeRequest]
  | bind | start | observe | revoke | confirmQuiescence | settle =>
    simp only [Hydra.Agent.Grpc.Command.code, Hydra.Agent.Grpc.Command.data]
    exact rfl

/-! ### 2. `JointRequest` -/

open hydra_joint_v2 (JointRequest)

public theorem joint_decode_encode {token : ByteArray} {q : Hydra.Agent.Grpc.Joint.Request}
    (htok : token.size = 32)
    (hv : Hydra.Agent.Grpc.Joint.validRequest q = true)
    (hsize : (Hydra.Agent.Grpc.Joint.encode token q).size ≤ 1024 * 1024 + 65536) :
    Hydra.Agent.Grpc.Joint.decode (Hydra.Agent.Grpc.Joint.encode token q) = some q := by
  unfold Hydra.Agent.Grpc.Joint.validRequest at hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hhist, hscope⟩, hbne⟩, hblen⟩, hhandle⟩, hclaim⟩, hcmd⟩ := hv
  have hdec : JointRequest.decode (JointRequest.encode _) = .ok _ :=
    JointRequest.iso.decode_encode _ (fun _ => rfl) ⟨by decide, by decide⟩
      (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.Grpc.Joint.decode Hydra.Agent.Grpc.Joint.encode at *
  rcases q with ⟨⟨⟨rh, rs, rc⟩, rb⟩, rhdl, rcmd⟩
  simp only at hclaim hhist hscope hbne hblen hhandle hcmd hdec hsize ⊢
  subst hclaim
  have hcheck : (token.size == 32 && Hydra.Agent.ReservationScope.valid rh &&
      Hydra.Agent.ReservationScope.valid rs && !rb.isEmpty && rb.utf8ByteSize ≤ 128) = true := by
    simp [htok, hhist, hscope, hbne, hblen]
  have hhdl := decodeHandle_encodeHandle hhandle
  cases rcmd with
  | advance | read =>
    simp only [bind, Option.bind, guard, pure,
      show (JointRequest.encode _).size ≤ Hydra.Agent.Grpc.Joint.maxRequest from hsize, ↓reduceIte]
    rw [hdec]
    simp only [Except.toOption, hcheck, hhdl, ↓reduceIte, beq_self_eq_true]
  | commit r | retain r | settle r =>
    have hf : Hydra.Agent.Grpc.Joint.fits r = true := hcmd
    simp only [bind, Option.bind, guard, pure,
      show (JointRequest.encode _).size ≤ Hydra.Agent.Grpc.Joint.maxRequest from hsize, ↓reduceIte]
    rw [hdec]
    simp only [Except.toOption, hcheck, hhdl, ↓reduceIte, hf, SeqRight.seqRight,
      Option.bind_some, beq_self_eq_true]

/-! ### 3. `ActivityQuery` (`Activities` & `NamedObservation`) -/

open hydra_activities_v1 (ActivityQuery)

public theorem activities_decodeRequest_encodeRequest {q : Hydra.Agent.Grpc.Activities.Query}
    (hv : Hydra.Agent.Grpc.Activities.validQuery q = true) :
    Hydra.Agent.Grpc.Activities.decodeRequest (Hydra.Agent.Grpc.Activities.encodeRequest q) =
      some q := by
  unfold Hydra.Agent.Grpc.Activities.validQuery at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hscope, hhandle⟩, hev⟩, hsize⟩ := hv
  have hdec : ActivityQuery.decode (ActivityQuery.encode _) = .ok _ :=
    ActivityQuery.iso.decode_encode _ (fun _ => rfl) ⟨by decide, by decide⟩
      (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.Grpc.Activities.decodeRequest Hydra.Agent.Grpc.Activities.encodeRequest at *
  simp [hdec, hscope, decodeHandle_encodeHandle hhandle, decodeEvidence_encodeEvidence hev,
    show (ActivityQuery.encode _).size ≤ 32768 from hsize,
    Except.toOption, bind, Option.bind, guard, pure]

end Hydra.WorkerRpcLaws.Roundtrip
