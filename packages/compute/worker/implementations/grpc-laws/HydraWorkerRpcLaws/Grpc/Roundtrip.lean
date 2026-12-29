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
public import HydraTransportLaws.Grpc.TypedUnary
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
import all Init.Data.String.Basic

/-! `ProtoSchema`/`MessageIso`-backed request round-trip laws for `HeldDispatch`,
`Evidence`, and `ControlRequest`. -/

namespace Hydra.WorkerRpcLaws.Roundtrip

open Hydra.Transport.Proto
open Hydra.Transport.Proto.ProtoSchema
open Hydra.Transport.Proto.WireRoundtrip

/-- Universal `ProtoMessage` round-trip shorthand backed by `CanonicalCodec.ofProtoMessage_roundtrip`. -/
public theorem protoMessage_decode_encode {α : Type} [ProtoMessage α] (m : α)
    (hv : ValidFieldNums (ProtoMessage.schema (α := α)))
    (hsize : (ProtoMessage.encode m).size < UInt64.size) :
    ProtoMessage.decode (ProtoMessage.encode m) = .ok m :=
  CanonicalCodec.ofProtoMessage_roundtrip "protobuf" m hv hsize

open Hydra.Agent.Control (DispatchHandle Evidence)
open hydra_worker_v1 (HeldDispatch ControlRequest)
open Hydra.Agent.Grpc (decodeControl maxDispatchBytes)

private theorem control_roundtrip {s : ProtoSchema} {α : Type} (iso : MessageIso s α)
    (m : α) (count : Nat) (bound : (iso.encode m).size ≤ maxDispatchBytes)
    (emit : AllRequiredEmitted (· ≤ count) s (iso.toValues m))
    (fit : FitsStrictSchema s (iso.toValues m))
    (inverse : iso.ofValues (iso.toValues m) = m)
    (dense : s.map (·.num) = List.range' 1 s.length := by decide)
    (valid : ValidFieldNums s := by decide)
    (spec : StrictSpecOk (denseKinds s dense) s := by decide) :
    decodeControl iso (iso.encode m) count maxDispatchBytes dense = .ok m := by
  have cov : ∀ idx < (denseKinds s dense).size, decide (idx + 1 ≤ count) = true →
      ∃ f ∈ s, f.num = idx + 1 := by
    intro idx h _
    rw [← List.mem_map, dense, List.mem_range'_1]
    simp only [denseKinds, List.size_toArray, List.length_map] at h; omega
  unfold decodeControl MessageIso.decodeDense
  rw [iso.decodeStrict_encode m _ _ _ _ valid spec emit cov fit bound]
  change Except.ok (iso.ofValues (projectSchema _ s)) = _
  rw [projectSchema_rawFields s _ valid.2, inverse]

public theorem encodeHandle_isEmpty (h : DispatchHandle) :
    (Hydra.Agent.Grpc.encodeHandle h).isEmpty = false := by
  apply bytearray_isEmpty_false_of_pos
  unfold Hydra.Agent.Grpc.encodeHandle HeldDispatch.encode MessageIso.encode HeldDispatch.iso
  apply Nat.lt_of_lt_of_le _ (encodeSchema_head_le ..)
  rw [encodeField, ite_eq_left (shouldEmit_text (toString_uint64_isEmpty _))]
  exact encodeBytes_pos _ _

public theorem decodeHandle_encodeHandle {h : DispatchHandle}
    (hv : Hydra.Agent.Grpc.validHandle h = true) :
    Hydra.Agent.Grpc.decodeHandle (Hydra.Agent.Grpc.encodeHandle h) = .ok h := by
  unfold Hydra.Agent.Grpc.validHandle at hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
  obtain ⟨⟨hprof, hdesc⟩, hsize⟩ := hv
  let m : HeldDispatch :=
    ⟨toString h.key.request, toString h.key.generation, toString h.dispatch.operation,
     toString h.dispatch.claimant, toString h.dispatch.assignment, h.dispatch.descriptor⟩
  have parsed := control_roundtrip HeldDispatch.iso m 6 hsize
    ⟨fun _ => shouldEmit_text (toString_uint64_isEmpty _),
     fun _ => shouldEmit_text (toString_uint64_isEmpty _),
     fun _ => shouldEmit_text (toString_uint64_isEmpty _),
     fun _ => shouldEmit_text (toString_uint64_isEmpty _),
     fun _ => shouldEmit_text (toString_nat_isEmpty _), fun _ => shouldEmit_text hprof, trivial⟩
    (fitsStrict_all_of_le _ _ _ (by decide) hsize (by decide)) rfl
  unfold Hydra.Agent.Grpc.decodeHandle Hydra.Agent.Grpc.encodeHandle HeldDispatch.encode
  rw [parsed]
  simp only [bind, Except.bind, pure, Except.pure, hdesc, ↓reduceIte,
    canonicalUInt64_toString, canonicalNat_toString, m]

public theorem decodeEvidence_encodeEvidence {e : Evidence}
    (hv : Hydra.Agent.Grpc.validEvidence e = true) :
    Hydra.Agent.Grpc.decodeEvidence (Hydra.Agent.Grpc.encodeEvidence e) = .ok e := by
  unfold Hydra.Agent.Grpc.validEvidence at hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hsize⟩ := hv
  let m : hydra_worker_v1.Evidence := ⟨e.derivationPath, e.outputName, e.outputPath⟩
  have parsed := control_roundtrip hydra_worker_v1.Evidence.iso m 3 hsize
    ⟨fun _ => shouldEmit_text h1, fun _ => shouldEmit_text h2, fun _ => shouldEmit_text h3, trivial⟩
    (fitsStrict_all_of_le _ _ _ (by decide) hsize (by decide)) rfl
  unfold Hydra.Agent.Grpc.decodeEvidence Hydra.Agent.Grpc.encodeEvidence hydra_worker_v1.Evidence.encode
  rw [parsed]
  simp only [bind, Except.bind, pure, Except.pure, m, h1, h2, h3, Bool.not_false, Bool.and_self, ↓reduceIte]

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
      (fun he => size_pos_of_isEmpty_false (by simp [shouldEmit, Strict.FieldKind.isDefault] at he; exact he)) <|
    fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..)
      (Nat.le_trans (encodeSchema_tail_le ..) (Nat.le_trans (encodeSchema_tail_le ..) hsize))) trivial trivial
  have parsed := control_roundtrip ControlRequest.iso m 2 hsize
    ⟨fun _ => shouldEmit_nonEmpty hdispNe, fun _ => shouldEmit_uint32 hopNe,
      (fun h => absurd h (by decide)), (fun h => absurd h (by decide)), trivial⟩ hfits rfl
  have hsc : (scope.isEmpty || Hydra.Agent.ReservationScope.valid scope) = true := by
    rw [Bool.or_eq_true]; exact hscope
  unfold Hydra.Agent.Grpc.decodeRequest
  rw [show Hydra.Agent.Grpc.encodeRequest request scope = ControlRequest.iso.encode m from rfl, parsed]
  simp only [bind, Except.bind, pure, Except.pure, m, decodeHandle_encodeHandle hhandle, hsc, ↓reduceIte]
  rcases request with ⟨rh, rc⟩
  cases rc with
  | complete e =>
    simp [Hydra.Agent.Grpc.Command.code, Hydra.Agent.Grpc.Command.data,
      decodeEvidence_encodeEvidence hcmd, Hydra.Agent.Grpc.encodeRequest, ControlRequest.encode]
  | bind | start | observe | revoke | confirmQuiescence | settle =>
    simp only [Hydra.Agent.Grpc.Command.code, Hydra.Agent.Grpc.Command.data]
    exact rfl

end Hydra.WorkerRpcLaws.Roundtrip
