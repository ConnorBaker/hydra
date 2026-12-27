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

public theorem validCheck_encodeRequest_verify
    {token : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    (htok : token.size = 32)
    (hhist : Hydra.Agent.ReservationScope.valid route.history = true)
    (hscope : Hydra.Agent.ReservationScope.valid route.scope = true)
    (hsize : (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route .verify).size ≤ 32768) :
    Hydra.Agent.Grpc.RouteCheck.validCheck
      (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route .verify) = true := by
  unfold Hydra.Agent.Grpc.RouteCheck.validCheck
  rw [namedAuthority_decodeRequest_encodeRequest htok
    (by simp [Hydra.Agent.NamedAuthority.Grpc.validRequest,
      Hydra.Agent.NamedAuthority.Grpc.validCommand, hhist, hscope]) hsize]

public theorem validCheck_instanceRequest_false
    {token : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {actor : Hydra.Agent.WorkerInstance}
    (hsize : (Hydra.Agent.Grpc.RouteCheck.instanceRequest token route actor).size ≤ 400) :
    Hydra.Agent.Grpc.RouteCheck.validCheck
      (Hydra.Agent.Grpc.RouteCheck.instanceRequest token route actor) = false := by
  have hactorNe : actor.text ≠ "" := by
    have hv := actor.checked
    unfold Hydra.Agent.WorkerInstance.valid at hv
    simp only [Bool.and_eq_true] at hv
    intro he; rw [he] at hv; cases hv.1.1
  unfold Hydra.Agent.Grpc.RouteCheck.validCheck
  cases h : Hydra.Agent.NamedAuthority.Grpc.decodeRequest
      (Hydra.Agent.Grpc.RouteCheck.instanceRequest token route actor) with
  | error _ => rfl
  | ok pair =>
    obtain ⟨r, cmd⟩ := pair
    cases cmd with
    | verify =>
      exfalso
      have hdec := authorityRequest_decode_encode
        { invocation := token, history := route.history, scope := route.scope,
          claimant := toString route.claimant, operation := 1, «instance» := actor.text }
        (Nat.lt_of_le_of_lt hsize (by decide))
      unfold Hydra.Agent.NamedAuthority.Grpc.decodeRequest at h
      unfold Hydra.Agent.Grpc.RouteCheck.instanceRequest at h
      simp only [bind, Except.bind, pure, Except.pure, hdec] at h
      split at h <;> try cases h
      split at h <;> try cases h
      cases hc : Hydra.Transport.Proto.Strict.canonicalUInt64 (toString route.claimant)
          "named authority identifier" with
      | error _ => rw [hc] at h; cases h
      | ok c =>
        rw [hc] at h
        simp only [beq_self_eq_true, ↓reduceIte] at h
        split at h <;> cases h
        rename_i heq
        simp only [beq_iff_eq] at heq
        let r' : Hydra.Agent.NamedAuthority.Route := ⟨route.history, route.scope, c⟩
        have heq' : Hydra.Agent.Grpc.RouteCheck.instanceRequest token route actor =
            Hydra.Agent.NamedAuthority.Grpc.encodeRequest token r' .verify := heq
        have hszEq : (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token r' .verify).size ≤ 32768 := by
          have hsz1 := congrArg ByteArray.size heq'
          omega
        have hinst := congrArg (fun b => (AuthorityRequest.decode b).map (·.instance)) heq'
        rw [show Hydra.Agent.Grpc.RouteCheck.instanceRequest token route actor =
              AuthorityRequest.encode {
                invocation := token, history := route.history,
                scope := route.scope, claimant := toString route.claimant,
                operation := 1, «instance» := actor.text } from rfl, hdec] at hinst
        have hplain := authorityRequest_decode_encode
          { invocation := token, history := r'.history, scope := r'.scope,
            claimant := toString r'.claimant, operation := 1 }
          (Nat.lt_of_le_of_lt hszEq (by decide))
        have hinst' : Except.ok actor.text =
            Except.map (fun x => x.instance)
              (AuthorityRequest.decode (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token r' .verify)) := hinst
        rw [Hydra.Agent.NamedAuthority.Grpc.encodeRequest, hplain] at hinst'
        exact hactorNe (Except.ok.inj hinst')
    | _ => rfl

public theorem authorityRequest_plain_size_le_instance (token : ByteArray)
    (route : Hydra.Agent.NamedAuthority.Route) (actor : Hydra.Agent.WorkerInstance) :
    (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route .verify).size ≤
      (Hydra.Agent.Grpc.RouteCheck.instanceRequest token route actor).size := by
  unfold Hydra.Agent.NamedAuthority.Grpc.encodeRequest Hydra.Agent.Grpc.RouteCheck.instanceRequest
    AuthorityRequest.encode MessageIso.encode AuthorityRequest.iso AuthorityRequest.schema
    encodeSchema encodeSchemaAux
  change (encodeField _ ⟨8, .text, false⟩ "").size ≤
    (encodeField _ ⟨8, .text, false⟩ actor.text).size
  rw [show encodeField _ ⟨8, .text, false⟩ "" = _ from rfl]
  exact encodeField_size_mono _ ⟨8, .text, false⟩ actor.text

public theorem instanceCheck_instanceRequest
    {token : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {actor : Hydra.Agent.WorkerInstance}
    (htok : token.size = 32)
    (hhist : Hydra.Agent.ReservationScope.valid route.history = true)
    (hscope : Hydra.Agent.ReservationScope.valid route.scope = true)
    (hsize : (Hydra.Agent.Grpc.RouteCheck.instanceRequest token route actor).size ≤ 400) :
    Hydra.Agent.Grpc.RouteCheck.instanceCheck actor
      (Hydra.Agent.Grpc.RouteCheck.instanceRequest token route actor) =
      some (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route .verify) := by
  let wire : AuthorityRequest :=
    { invocation := token, history := route.history, scope := route.scope,
      claimant := toString route.claimant, operation := 1, «instance» := actor.text }
  have hdec := authorityRequest_decode_encode wire (Nat.lt_of_le_of_lt hsize (by decide))
  have hplainLe : (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route .verify).size ≤ 32768 :=
    Nat.le_trans (authorityRequest_plain_size_le_instance token route actor) (by omega)
  have hvc := validCheck_encodeRequest_verify htok hhist hscope hplainLe
  unfold Hydra.Agent.Grpc.RouteCheck.instanceCheck Hydra.Agent.Grpc.RouteCheck.instanceRequest
  have hsz : (AuthorityRequest.encode wire).size ≤ Hydra.Agent.Grpc.RouteCheck.instanceLimit := hsize
  simp only [hsz, hdec, Except.toOption, bind, Option.bind, guard, pure, wire, and_self,
    ↓reduceIte]
  change (if Hydra.Agent.Grpc.RouteCheck.validCheck
      (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route .verify) = true then
      some () else failure).bind
    (fun _ => some (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route .verify)) =
    some (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route .verify)
  rw [hvc]; rfl

end Hydra.WorkerRpcLaws.Roundtrip
