module

public import HydraWorkerRpcLaws.Grpc.Roundtrip
public import HydraWorkerRpc.Grpc.RouteCheck
public import HydraWorkerRpc.NamedAuthority.Grpc
public import HydraWorkerRpc.NamedAuthority.Managed.Codec
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
import all HydraWorker.ReservationScope.Core
import all HydraWorkerRpc.Grpc.DispatchCodec
import all HydraWorkerRpc.Grpc.RouteCheck
import all HydraWorkerRpc.NamedAuthority.Generated
import all HydraWorkerRpc.NamedAuthority.Grpc
import all HydraWorkerRpc.NamedAuthority.Managed.Codec
import all HydraWorkerRpc.NamedAuthority.Managed.Generated
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Generated

/-! `MessageIso`-backed request round-trip laws for `AuthorityRequest`
and `RouteCheck` instance requests. -/

namespace Hydra.WorkerRpcLaws.Roundtrip

open Hydra.Transport.Proto.ProtoSchema
open Hydra.Transport.Proto.WireRoundtrip

/-! ### 1. `AuthorityRequest` (`NamedAuthority.Grpc` & `RouteCheck`) -/

open hydra_authority_v1 (AuthorityRequest)

private theorem authorityRequest_decode_encode (m : AuthorityRequest)
    (hsize : (AuthorityRequest.encode m).size < UInt64.size) :
    AuthorityRequest.decode (AuthorityRequest.encode m) = .ok m :=
  protoMessage_decode_encode m ⟨by decide, by decide⟩ hsize

public theorem namedAuthority_decodeRequest_encodeRequest
    {token : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {cmd : Hydra.Agent.NamedAuthority.Command}
    (htok : token.size = 32)
    (hv : Hydra.Agent.NamedAuthority.Grpc.validRequest route cmd = true)
    (hsize : (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route cmd).size ≤ 32768) :
    Hydra.Agent.NamedAuthority.Grpc.decodeRequest
      (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route cmd) = .ok (route, cmd) := by
  unfold Hydra.Agent.NamedAuthority.Grpc.validRequest at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨hhist, hscope⟩, hcmd⟩ := hv
  unfold Hydra.Agent.NamedAuthority.Grpc.decodeRequest
  have hdec := authorityRequest_decode_encode _ (Nat.lt_of_le_of_lt hsize (by decide))
  cases cmd with
  | verify =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
    simp [bind, Except.bind, pure, Except.pure,
      show (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest from hsize,
      hdec, htok, hhist, hscope, canonicalUInt64_toString]
  | permission h | current h | claim h | retire h | release h =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.validCommand, Bool.and_eq_true, beq_iff_eq] at hcmd
    simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
    simp [bind, Except.bind, pure, Except.pure,
      show (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest from hsize,
      hdec, htok, hhist, hscope, canonicalUInt64_toString, decodeHandle_encodeHandle hcmd.2,
      hcmd.1, Hydra.Agent.NamedAuthority.Grpc.decodeDispatch]
  | resolve h d =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.validCommand, Bool.and_eq_true, beq_iff_eq] at hcmd
    cases d <;>
    · simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
      simp [bind, Except.bind, pure, Except.pure,
        show (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest from hsize,
        hdec, htok, hhist, hscope, canonicalUInt64_toString, decodeHandle_encodeHandle hcmd.2,
        hcmd.1, Hydra.Agent.NamedAuthority.Grpc.decodeDispatch]
  | claimAt h i =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.validCommand, Bool.and_eq_true, beq_iff_eq] at hcmd
    have hi : Hydra.Agent.WorkerInstance.parse i.text = .ok i := by
      unfold Hydra.Agent.WorkerInstance.parse; rw [dite_eq_left i.checked]
    simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
    simp [bind, Except.bind, pure, Except.pure,
      show (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest from hsize,
      hdec, htok, hhist, hscope, canonicalUInt64_toString, decodeHandle_encodeHandle hcmd.2,
      hcmd.1, hi, Hydra.Agent.NamedAuthority.Grpc.decodeDispatch]

end Hydra.WorkerRpcLaws.Roundtrip
