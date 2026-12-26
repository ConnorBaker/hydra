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

/-! `MessageIso`-backed request round-trip laws for `AuthorityRequest`,
`RouteCheck` instance requests, `ManagedAdmissionRequest`, and `ManagedRequest`. -/

namespace Hydra.WorkerRpcLaws.Roundtrip

open Hydra.Transport.Proto.ProtoSchema
open Hydra.Transport.Proto.WireRoundtrip

/-! ### 1. `AuthorityRequest` (`NamedAuthority.Grpc` & `RouteCheck`) -/

open hydra_authority_v1 (AuthorityRequest ManagedAdmissionRequest ManagedRequest)

private theorem authorityRequest_decode_encode (m : AuthorityRequest)
    (hsize : (AuthorityRequest.encode m).size < UInt64.size) :
    AuthorityRequest.decode (AuthorityRequest.encode m) = .ok m :=
  AuthorityRequest.iso.decode_encode m (fun _ => rfl) ⟨by decide, by decide⟩ hsize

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

/-! ### 2. `ManagedAdmissionRequest` -/

public theorem managedAdmission_decodeRequest_encodeRequest
    {nonce : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {cmd : Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.Command}
    (hn : nonce.size = 32)
    (hv : Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.validRequest route cmd = true)
    (hsize : (Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.encodeRequest nonce route cmd).size ≤
      Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.maxRequest) :
    Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.decodeRequest route
      (Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.encodeRequest nonce route cmd) =
      .ok (nonce, cmd) := by
  unfold Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.validRequest at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨hhist, hscope⟩, hclaim⟩, hhandle⟩, hbd⟩, hocc⟩ := hv
  have hwi : Hydra.Agent.WorkerInstance.parse cmd.worker.text = .ok cmd.worker := by
    unfold Hydra.Agent.WorkerInstance.parse; rw [dite_eq_left cmd.worker.checked]
  have hbd' : Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.identityPart cmd.occurrence.boundary =
      .ok cmd.occurrence.boundary := by
    unfold Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.identityPart
      Hydra.Agent.Grpc.nonEmptyBounded Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.validIdentity at *
    simp [hbd, pure, Except.pure]
  have hocc' : Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.identityPart cmd.occurrence.occurrence =
      .ok cmd.occurrence.occurrence := by
    unfold Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.identityPart
      Hydra.Agent.Grpc.nonEmptyBounded Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.validIdentity at *
    simp [hocc, pure, Except.pure]
  have hdec : ManagedAdmissionRequest.decode (ManagedAdmissionRequest.encode _) = .ok _ :=
    ManagedAdmissionRequest.iso.decode_encode _ (fun _ => rfl) ⟨by decide, by decide⟩
      (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.decodeRequest
    Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.decodeAt
    Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.parseCommand
  rcases cmd with ⟨op, wi, hd, ⟨ob, oo⟩⟩
  cases op <;>
  · simp [Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.encodeRequest,
      show (ManagedAdmissionRequest.encode _).size ≤ _ from hsize,
      hhist, hscope, hdec, hwi, decodeHandle_encodeHandle hhandle, hbd', hocc', hn,
      bind, Except.bind, pure, Except.pure]
    rw [dite_eq_left hclaim]; rfl

/-! ### 3. `ManagedRequest` -/

private theorem managedRequest_decode_encode (m : ManagedRequest)
    (hsize : (ManagedRequest.encode m).size < UInt64.size) :
    ManagedRequest.decode (ManagedRequest.encode m) = .ok m :=
  ManagedRequest.iso.decode_encode m (fun _ => rfl) ⟨by decide, by decide⟩ hsize

private theorem managed_identityPart_ok {s : String}
    (hs : Hydra.Agent.NamedAuthority.Managed.validIdentity s = true) :
    Hydra.Agent.NamedAuthority.Managed.identityPart s = .ok s := by
  unfold Hydra.Agent.NamedAuthority.Managed.identityPart Hydra.Agent.Grpc.nonEmptyBounded
    Hydra.Agent.NamedAuthority.Managed.validIdentity at *
  simp [hs, pure, Except.pure]

private theorem managed_decodeDispatch_ok {route : Hydra.Agent.NamedAuthority.Route}
    {d : Hydra.Agent.NamedAuthority.Managed.Dispatch}
    (hd : Hydra.Agent.NamedAuthority.Managed.validDispatch route d = true) :
    Hydra.Agent.NamedAuthority.Managed.decodeDispatch d.encode route = .ok d := by
  unfold Hydra.Agent.NamedAuthority.Managed.validDispatch at hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  unfold Hydra.Agent.NamedAuthority.Managed.decodeDispatch
    Hydra.Agent.NamedAuthority.Managed.Dispatch.encode
  rw [decodeHandle_encodeHandle hd.2]
  have hcl : d.claimant = route.claimant := hd.1
  cases d; dsimp only at hcl
  simp only [bind, Except.bind, pure, Except.pure, hcl, beq_self_eq_true, ↓reduceIte]

public theorem managed_decodeRequest_encodeRequest
    {nonce : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {cmd : Hydra.Agent.NamedAuthority.Managed.Command}
    (hn : nonce.size = 32)
    (hv : Hydra.Agent.NamedAuthority.Managed.validRequest route cmd = true)
    (hsize : (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route cmd).size ≤
      Hydra.Agent.NamedAuthority.Managed.maxRequest) :
    Hydra.Agent.NamedAuthority.Managed.decodeRequest route
      (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route cmd) = .ok cmd := by
  unfold Hydra.Agent.NamedAuthority.Managed.validRequest at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨hhist, hscope⟩, hcmd⟩ := hv
  have hdec := managedRequest_decode_encode _ (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.NamedAuthority.Managed.decodeRequest
    Hydra.Agent.NamedAuthority.Managed.candidate
    Hydra.Agent.NamedAuthority.Managed.parseCommand
  cases cmd with
  | read d =>
    simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
    simp [hsize, hhist, hscope, hdec, managed_decodeDispatch_ok hcmd, hn,
      bind, Except.bind, pure, Except.pure]
  | claim d b o =>
    simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Bool.and_eq_true] at hcmd
    simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
    simp [hsize, hhist, hscope, hdec, managed_decodeDispatch_ok hcmd.1.1,
      managed_identityPart_ok hcmd.1.2, managed_identityPart_ok hcmd.2, hn,
      bind, Except.bind, pure, Except.pure]
  | quiet d b o e =>
    simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Bool.and_eq_true] at hcmd
    simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
    simp [hsize, hhist, hscope, hdec, managed_decodeDispatch_ok hcmd.1.1.1,
      managed_identityPart_ok hcmd.1.1.2, managed_identityPart_ok hcmd.1.2,
      managed_identityPart_ok hcmd.2, hn, bind, Except.bind, pure, Except.pure]
  | retire d b o =>
    simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Bool.and_eq_true] at hcmd
    simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
    simp [hsize, hhist, hscope, hdec, managed_decodeDispatch_ok hcmd.1.1,
      managed_identityPart_ok hcmd.1.2, managed_identityPart_ok hcmd.2, hn,
      bind, Except.bind, pure, Except.pure]
  | scan b cursor limit =>
    simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Bool.and_eq_true,
      decide_eq_true_eq] at hcmd
    obtain ⟨⟨hb, hpos⟩, hle⟩ := hcmd
    have hlimLt : limit < UInt32.size := Nat.lt_of_le_of_lt hle (by decide)
    have htoNat : limit.toUInt32.toNat = limit := by
      simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlimLt]
    have hpos32 : 0 < UInt32.ofNat limit := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlimLt]; exact hpos
    have hle32 : UInt32.ofNat limit ≤ 32 := by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlimLt]; exact hle
    cases cursor with
    | none =>
      simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest, Option.elim, hle, ↓reduceIte] at hdec hsize ⊢
      simp [hsize, hhist, hscope, hdec, managed_identityPart_ok hb, hpos32, hle32, htoNat, hn, hle,
        bind, Except.bind, pure, Except.pure]
    | some triple =>
      obtain ⟨r, g, a⟩ := triple
      have h11 := toString_uint64_isEmpty r
      have hcanR : Hydra.Agent.NamedAuthority.Managed.number (toString r) = .ok r := canonicalUInt64_toString r _
      have hcanG : Hydra.Agent.NamedAuthority.Managed.number (toString g) = .ok g := canonicalUInt64_toString g _
      have hcanA : Hydra.Agent.NamedAuthority.Managed.assignment (toString a) = .ok a := canonicalNat_toString a _
      simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest, Option.elim, hle, ↓reduceIte] at hdec hsize ⊢
      dsimp only [toString] at hdec hsize h11 hcanR hcanG hcanA ⊢
      simp [hsize, hhist, hscope, hdec, managed_identityPart_ok hb, hpos32, hle32, htoNat, h11,
        hcanR, hcanG, hcanA, hn, hle, bind, Except.bind, pure, Except.pure]
  | winner q =>
    cases q with
    | dispatch r g =>
      simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
      simp [hsize, hhist, hscope, hdec, Hydra.Agent.NamedAuthority.Managed.number,
        canonicalUInt64_toString, hn, bind, Except.bind, pure, Except.pure]
    | retired gr =>
      simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Except.isOk] at hcmd
      cases ha : Hydra.Agent.NamedAuthority.Managed.assignment gr.assignment with
      | error _ => rw [ha] at hcmd; cases hcmd
      | ok n =>
        have hstr : toString n = gr.assignment := canonicalNat_ok_toString ha
        simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest,
          Hydra.Agent.NamedAuthority.Managed.grantFields] at hdec hsize ⊢
        simp [Hydra.Agent.NamedAuthority.Managed.grant, Hydra.Agent.NamedAuthority.Managed.number,
          hsize, hhist, hscope, hdec, canonicalUInt64_toString, ha, hstr, hn,
          bind, Except.bind, pure, Except.pure]
    | approved gr a t b r d =>
      simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Bool.and_eq_true,
        List.all_eq_true, Bool.not_eq_true'] at hcmd
      obtain ⟨haOk, hall⟩ := hcmd
      cases ha : Hydra.Agent.NamedAuthority.Managed.assignment gr.assignment with
      | error _ => rw [ha] at haOk; cases haOk
      | ok n =>
        have hstr : toString n = gr.assignment := canonicalNat_ok_toString ha
        have hall' : [a, t, b, r, d].all (!·.isEmpty) = true := by
          simp only [List.all_eq_true, Bool.not_eq_true']; exact hall
        simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest,
          Hydra.Agent.NamedAuthority.Managed.grantFields] at hdec hsize ⊢
        simp [Hydra.Agent.NamedAuthority.Managed.grant, Hydra.Agent.NamedAuthority.Managed.number,
          hsize, hhist, hscope, hdec, canonicalUInt64_toString, ha, hstr, hall', hn,
          bind, Except.bind, pure, Except.pure]

end Hydra.WorkerRpcLaws.Roundtrip
