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

/-! `ProtoSchema`-backed request round-trip laws for `AuthorityRequest`,
`RouteCheck` instance requests, `ManagedAdmissionRequest`, and `ManagedRequest`. -/

namespace Hydra.WorkerRpcLaws.Roundtrip

open Proto.Wire (encodeBytes encodeString encodeUInt32)
open Hydra.Transport.Proto.ProtoSchema
open Hydra.Transport.Proto.WireRoundtrip

/-! ### 1. `AuthorityRequest` (`NamedAuthority.Grpc` & `RouteCheck`) -/

open hydra_authority_v1 (AuthorityRequest)

private def authorityRequestSchema : ProtoSchema :=
  [⟨1, .bytes, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩, ⟨4, .text, false⟩,
   ⟨5, .uint32, false⟩, ⟨6, .bytes, false⟩, ⟨7, .uint32, false⟩, ⟨8, .text, false⟩]

private theorem authorityRequest_encode_eq (m : AuthorityRequest) :
    AuthorityRequest.encode m = encodeSchema authorityRequestSchema
      (m.invocation, m.history, m.scope, m.claimant, m.operation, m.dispatch, m.decision,
       m.instance, PUnit.unit) := by
  let f1 a := encodeField a ⟨1, .bytes, false⟩ m.invocation
  let f2 a := encodeField a ⟨2, .text, false⟩ m.history
  let f3 a := encodeField a ⟨3, .text, false⟩ m.scope
  let f4 a := encodeField a ⟨4, .text, false⟩ m.claimant
  let f5 a := encodeField a ⟨5, .uint32, false⟩ m.operation
  let f6 a := encodeField a ⟨6, .bytes, false⟩ m.dispatch
  let f7 a := encodeField a ⟨7, .uint32, false⟩ m.decision
  let f8 a := encodeField a ⟨8, .text, false⟩ m.instance
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.invocation.isEmpty then acc := encodeBytes acc 1 m.invocation
    if !m.history.isEmpty then acc := encodeString acc 2 m.history
    if !m.scope.isEmpty then acc := encodeString acc 3 m.scope
    if !m.claimant.isEmpty then acc := encodeString acc 4 m.claimant
    if m.operation != 0 then acc := encodeUInt32 acc 5 m.operation
    if !m.dispatch.isEmpty then acc := encodeBytes acc 6 m.dispatch
    if m.decision != 0 then acc := encodeUInt32 acc 7 m.decision
    if !m.instance.isEmpty then acc := encodeString acc 8 m.instance
    return acc) = f8 (f7 (f6 (f5 (f4 (f3 (f2 (f1 ByteArray.empty)))))))
  have s8 : ∀ a, (if (!m.instance.isEmpty) = true then encodeString a 8 m.instance else a) = f8 a :=
    fun a => encode_step_str a 8 m.instance
  have s7 : ∀ a, (if (m.decision != 0) = true then f8 (encodeUInt32 a 7 m.decision) else f8 a) = f8 (f7 a) :=
    fun a => by simp only [encode_if_seq]; exact congrArg f8 (encode_step_uint32 a 7 m.decision)
  have s6 : ∀ a, (if (!m.dispatch.isEmpty) = true then f8 (f7 (encodeBytes a 6 m.dispatch)) else f8 (f7 a)) = f8 (f7 (f6 a)) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 x)) (encode_step_bytes a 6 m.dispatch)
  have s5 : ∀ a, (if (m.operation != 0) = true then f8 (f7 (f6 (encodeUInt32 a 5 m.operation))) else f8 (f7 (f6 a))) = f8 (f7 (f6 (f5 a))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 (f6 x))) (encode_step_uint32 a 5 m.operation)
  have s4 : ∀ a, (if (!m.claimant.isEmpty) = true then f8 (f7 (f6 (f5 (encodeString a 4 m.claimant)))) else f8 (f7 (f6 (f5 a)))) = f8 (f7 (f6 (f5 (f4 a)))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 (f6 (f5 x)))) (encode_step_str a 4 m.claimant)
  have s3 : ∀ a, (if (!m.scope.isEmpty) = true then f8 (f7 (f6 (f5 (f4 (encodeString a 3 m.scope))))) else f8 (f7 (f6 (f5 (f4 a))))) = f8 (f7 (f6 (f5 (f4 (f3 a))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 (f6 (f5 (f4 x))))) (encode_step_str a 3 m.scope)
  have s2 : ∀ a, (if (!m.history.isEmpty) = true then f8 (f7 (f6 (f5 (f4 (f3 (encodeString a 2 m.history)))))) else f8 (f7 (f6 (f5 (f4 (f3 a)))))) = f8 (f7 (f6 (f5 (f4 (f3 (f2 a)))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 (f6 (f5 (f4 (f3 x)))))) (encode_step_str a 2 m.history)
  have s1 : ∀ a, (if (!m.invocation.isEmpty) = true then f8 (f7 (f6 (f5 (f4 (f3 (f2 (encodeBytes a 1 m.invocation))))))) else f8 (f7 (f6 (f5 (f4 (f3 (f2 a))))))) = f8 (f7 (f6 (f5 (f4 (f3 (f2 (f1 a))))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 (f6 (f5 (f4 (f3 (f2 x))))))) (encode_step_bytes a 1 m.invocation)
  dsimp only [Id.run, pure]
  simp only [s8, s7, s6, s5, s4, s3, s2, s1]

private theorem authorityRequest_decode_encode (m : AuthorityRequest)
    (hsize : (AuthorityRequest.encode m).size < UInt64.size) :
    AuthorityRequest.decode (AuthorityRequest.encode m) = .ok m := by
  rw [authorityRequest_encode_eq] at hsize ⊢
  let vs : HValues authorityRequestSchema :=
    (m.invocation, m.history, m.scope, m.claimant, m.operation, m.dispatch, m.decision,
     m.instance, PUnit.unit)
  unfold AuthorityRequest.decode
  rw [decodeFields_encodeSchema authorityRequestSchema vs (by decide) (fits64_all _ _ hsize)]
  have hp := projectSchema_rawFields authorityRequestSchema vs (by decide)
  dsimp only [projectSchema, ScalarKind.lookupField, ScalarKind.default,
    authorityRequestSchema, HValues, vs] at hp
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg (fun x => x.2.1) hp
  have h3 := congrArg (fun x => x.2.2.1) hp
  have h4 := congrArg (fun x => x.2.2.2.1) hp
  have h5 := congrArg (fun x => x.2.2.2.2.1) hp
  have h6 := congrArg (fun x => x.2.2.2.2.2.1) hp
  have h7 := congrArg (fun x => x.2.2.2.2.2.2.1) hp
  have h8 := congrArg (fun x => x.2.2.2.2.2.2.2.1) hp
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
  show (Except.ok ({
    invocation := (Proto.Wire.fieldBytes? (rawFields authorityRequestSchema vs).toArray 1).getD ByteArray.empty
    history := (Proto.Wire.fieldString? (rawFields authorityRequestSchema vs).toArray 2).getD ""
    scope := (Proto.Wire.fieldString? (rawFields authorityRequestSchema vs).toArray 3).getD ""
    claimant := (Proto.Wire.fieldString? (rawFields authorityRequestSchema vs).toArray 4).getD ""
    operation := (Proto.Wire.fieldUInt32? (rawFields authorityRequestSchema vs).toArray 5).getD 0
    dispatch := (Proto.Wire.fieldBytes? (rawFields authorityRequestSchema vs).toArray 6).getD ByteArray.empty
    decision := (Proto.Wire.fieldUInt32? (rawFields authorityRequestSchema vs).toArray 7).getD 0
    «instance» := (Proto.Wire.fieldString? (rawFields authorityRequestSchema vs).toArray 8).getD ""
  } : AuthorityRequest)) = .ok m
  dsimp only [authorityRequestSchema, vs]
  cases m; congr 1
  exact congr (congr (congr (congr (congr (congr (congr (congrArg AuthorityRequest.mk h1) h2) h3) h4) h5) h6) h7) h8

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
    have hsz : (AuthorityRequest.encode {
        invocation := token, history := route.history,
        scope := route.scope, claimant := toString route.claimant,
        operation := 1 }).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest := hsize
    simp [bind, Except.bind, pure, Except.pure, hsz, hdec, htok, hhist, hscope, canonicalUInt64_toString]
  | permission h =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.validCommand, Bool.and_eq_true, beq_iff_eq] at hcmd
    simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
    have hsz : (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest := hsize
    simp [bind, Except.bind, pure, Except.pure, hsz, hdec, htok, hhist, hscope,
      canonicalUInt64_toString, decodeHandle_encodeHandle hcmd.2, hcmd.1,
      Hydra.Agent.NamedAuthority.Grpc.decodeDispatch]
  | current h =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.validCommand, Bool.and_eq_true, beq_iff_eq] at hcmd
    simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
    have hsz : (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest := hsize
    simp [bind, Except.bind, pure, Except.pure, hsz, hdec, htok, hhist, hscope,
      canonicalUInt64_toString, decodeHandle_encodeHandle hcmd.2, hcmd.1,
      Hydra.Agent.NamedAuthority.Grpc.decodeDispatch]
  | claim h =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.validCommand, Bool.and_eq_true, beq_iff_eq] at hcmd
    simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
    have hsz : (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest := hsize
    simp [bind, Except.bind, pure, Except.pure, hsz, hdec, htok, hhist, hscope,
      canonicalUInt64_toString, decodeHandle_encodeHandle hcmd.2, hcmd.1,
      Hydra.Agent.NamedAuthority.Grpc.decodeDispatch]
  | retire h =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.validCommand, Bool.and_eq_true, beq_iff_eq] at hcmd
    simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
    have hsz : (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest := hsize
    simp [bind, Except.bind, pure, Except.pure, hsz, hdec, htok, hhist, hscope,
      canonicalUInt64_toString, decodeHandle_encodeHandle hcmd.2, hcmd.1,
      Hydra.Agent.NamedAuthority.Grpc.decodeDispatch]
  | release h =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.validCommand, Bool.and_eq_true, beq_iff_eq] at hcmd
    simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
    have hsz : (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest := hsize
    simp [bind, Except.bind, pure, Except.pure, hsz, hdec, htok, hhist, hscope,
      canonicalUInt64_toString, decodeHandle_encodeHandle hcmd.2, hcmd.1,
      Hydra.Agent.NamedAuthority.Grpc.decodeDispatch]
  | resolve h d =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.validCommand, Bool.and_eq_true, beq_iff_eq] at hcmd
    cases d <;>
    · simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
      have hsz : (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest := hsize
      simp [bind, Except.bind, pure, Except.pure, hsz, hdec, htok, hhist, hscope,
        canonicalUInt64_toString, decodeHandle_encodeHandle hcmd.2, hcmd.1,
        Hydra.Agent.NamedAuthority.Grpc.decodeDispatch]
  | claimAt h i =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.validCommand, Bool.and_eq_true, beq_iff_eq] at hcmd
    have hi : Hydra.Agent.WorkerInstance.parse i.text = .ok i := by
      unfold Hydra.Agent.WorkerInstance.parse; rw [dite_eq_left i.checked]
    simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
    have hsz : (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest := hsize
    simp [bind, Except.bind, pure, Except.pure, hsz, hdec, htok, hhist, hscope,
      canonicalUInt64_toString, decodeHandle_encodeHandle hcmd.2, hcmd.1, hi,
      Hydra.Agent.NamedAuthority.Grpc.decodeDispatch]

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
    intro he; rw [he] at hv
    have := hv.1.1
    cases this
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
          have hsz2 : (Hydra.Agent.Grpc.RouteCheck.instanceRequest token route actor).size ≤ 400 := hsize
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
  rw [authorityRequest_encode_eq, authorityRequest_encode_eq]
  change (encodeSchemaAux ByteArray.empty authorityRequestSchema
      (token, route.history, route.scope, toString route.claimant, 1, ByteArray.empty, 0, "", PUnit.unit)).size ≤
    (encodeSchemaAux ByteArray.empty authorityRequestSchema
      (token, route.history, route.scope, toString route.claimant, 1, ByteArray.empty, 0, actor.text, PUnit.unit)).size
  dsimp only [authorityRequestSchema, encodeSchemaAux]
  have hempty : ∀ a n, encodeField a ⟨n, .text, false⟩ "" = a := fun a n => rfl
  rw [hempty]
  generalize encodeField (encodeField (encodeField (encodeField (encodeField (encodeField
    (encodeField ByteArray.empty ⟨1, .bytes, false⟩ token) ⟨2, .text, false⟩ route.history)
    ⟨3, .text, false⟩ route.scope) ⟨4, .text, false⟩ (toString route.claimant))
    ⟨5, .uint32, false⟩ 1) ⟨6, .bytes, false⟩ ByteArray.empty) ⟨7, .uint32, false⟩ 0 = p
  cases he : actor.text.isEmpty
  · have : encodeField p ⟨8, .text, false⟩ actor.text = encodeString p 8 actor.text := by
      simp [encodeField, shouldEmit, ScalarKind.isDefault, ScalarKind.encodeOne, he]
    rw [this, encodeString_eq_append, ByteArray.size_append]; omega
  · have : encodeField p ⟨8, .text, false⟩ actor.text = p := by
      simp [encodeField, shouldEmit, ScalarKind.isDefault, he]
    rw [this]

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

open hydra_authority_v1 (ManagedAdmissionRequest)

private def managedAdmissionRequestSchema : ProtoSchema :=
  [⟨1, .bytes, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩, ⟨4, .text, false⟩,
   ⟨5, .uint32, false⟩, ⟨6, .bytes, false⟩, ⟨7, .text, false⟩, ⟨8, .text, false⟩,
   ⟨9, .text, false⟩]

private theorem managedAdmissionRequest_encode_eq (m : ManagedAdmissionRequest) :
    ManagedAdmissionRequest.encode m = encodeSchema managedAdmissionRequestSchema
      (m.invocation, m.history, m.scope, m.claimant, m.kind, m.dispatch, m.worker_instance,
       m.boundary, m.occurrence, PUnit.unit) := by
  let f1 a := encodeField a ⟨1, .bytes, false⟩ m.invocation
  let f2 a := encodeField a ⟨2, .text, false⟩ m.history
  let f3 a := encodeField a ⟨3, .text, false⟩ m.scope
  let f4 a := encodeField a ⟨4, .text, false⟩ m.claimant
  let f5 a := encodeField a ⟨5, .uint32, false⟩ m.kind
  let f6 a := encodeField a ⟨6, .bytes, false⟩ m.dispatch
  let f7 a := encodeField a ⟨7, .text, false⟩ m.worker_instance
  let f8 a := encodeField a ⟨8, .text, false⟩ m.boundary
  let f9 a := encodeField a ⟨9, .text, false⟩ m.occurrence
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.invocation.isEmpty then acc := encodeBytes acc 1 m.invocation
    if !m.history.isEmpty then acc := encodeString acc 2 m.history
    if !m.scope.isEmpty then acc := encodeString acc 3 m.scope
    if !m.claimant.isEmpty then acc := encodeString acc 4 m.claimant
    if m.kind != 0 then acc := encodeUInt32 acc 5 m.kind
    if !m.dispatch.isEmpty then acc := encodeBytes acc 6 m.dispatch
    if !m.worker_instance.isEmpty then acc := encodeString acc 7 m.worker_instance
    if !m.boundary.isEmpty then acc := encodeString acc 8 m.boundary
    if !m.occurrence.isEmpty then acc := encodeString acc 9 m.occurrence
    return acc) = f9 (f8 (f7 (f6 (f5 (f4 (f3 (f2 (f1 ByteArray.empty))))))))
  have s9 : ∀ a, (if (!m.occurrence.isEmpty) = true then encodeString a 9 m.occurrence else a) = f9 a :=
    fun a => encode_step_str a 9 m.occurrence
  have s8 : ∀ a, (if (!m.boundary.isEmpty) = true then f9 (encodeString a 8 m.boundary) else f9 a) = f9 (f8 a) :=
    fun a => by simp only [encode_if_seq]; exact congrArg f9 (encode_step_str a 8 m.boundary)
  have s7 : ∀ a, (if (!m.worker_instance.isEmpty) = true then f9 (f8 (encodeString a 7 m.worker_instance)) else f9 (f8 a)) = f9 (f8 (f7 a)) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f9 (f8 x)) (encode_step_str a 7 m.worker_instance)
  have s6 : ∀ a, (if (!m.dispatch.isEmpty) = true then f9 (f8 (f7 (encodeBytes a 6 m.dispatch))) else f9 (f8 (f7 a))) = f9 (f8 (f7 (f6 a))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f9 (f8 (f7 x))) (encode_step_bytes a 6 m.dispatch)
  have s5 : ∀ a, (if (m.kind != 0) = true then f9 (f8 (f7 (f6 (encodeUInt32 a 5 m.kind)))) else f9 (f8 (f7 (f6 a)))) = f9 (f8 (f7 (f6 (f5 a)))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f9 (f8 (f7 (f6 x)))) (encode_step_uint32 a 5 m.kind)
  have s4 : ∀ a, (if (!m.claimant.isEmpty) = true then f9 (f8 (f7 (f6 (f5 (encodeString a 4 m.claimant))))) else f9 (f8 (f7 (f6 (f5 a))))) = f9 (f8 (f7 (f6 (f5 (f4 a))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f9 (f8 (f7 (f6 (f5 x))))) (encode_step_str a 4 m.claimant)
  have s3 : ∀ a, (if (!m.scope.isEmpty) = true then f9 (f8 (f7 (f6 (f5 (f4 (encodeString a 3 m.scope)))))) else f9 (f8 (f7 (f6 (f5 (f4 a)))))) = f9 (f8 (f7 (f6 (f5 (f4 (f3 a)))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f9 (f8 (f7 (f6 (f5 (f4 x)))))) (encode_step_str a 3 m.scope)
  have s2 : ∀ a, (if (!m.history.isEmpty) = true then f9 (f8 (f7 (f6 (f5 (f4 (f3 (encodeString a 2 m.history))))))) else f9 (f8 (f7 (f6 (f5 (f4 (f3 a))))))) = f9 (f8 (f7 (f6 (f5 (f4 (f3 (f2 a))))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f9 (f8 (f7 (f6 (f5 (f4 (f3 x))))))) (encode_step_str a 2 m.history)
  have s1 : ∀ a, (if (!m.invocation.isEmpty) = true then f9 (f8 (f7 (f6 (f5 (f4 (f3 (f2 (encodeBytes a 1 m.invocation)))))))) else f9 (f8 (f7 (f6 (f5 (f4 (f3 (f2 a)))))))) = f9 (f8 (f7 (f6 (f5 (f4 (f3 (f2 (f1 a)))))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f9 (f8 (f7 (f6 (f5 (f4 (f3 (f2 x)))))))) (encode_step_bytes a 1 m.invocation)
  dsimp only [Id.run, pure]
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1]

private theorem managedAdmissionRequest_decode_encode (m : ManagedAdmissionRequest)
    (hsize : (ManagedAdmissionRequest.encode m).size < UInt64.size) :
    ManagedAdmissionRequest.decode (ManagedAdmissionRequest.encode m) = .ok m := by
  rw [managedAdmissionRequest_encode_eq] at hsize ⊢
  let vs : HValues managedAdmissionRequestSchema :=
    (m.invocation, m.history, m.scope, m.claimant, m.kind, m.dispatch, m.worker_instance,
     m.boundary, m.occurrence, PUnit.unit)
  unfold ManagedAdmissionRequest.decode
  rw [decodeFields_encodeSchema managedAdmissionRequestSchema vs (by decide) (fits64_all _ _ hsize)]
  have hp := projectSchema_rawFields managedAdmissionRequestSchema vs (by decide)
  dsimp only [projectSchema, ScalarKind.lookupField, ScalarKind.default,
    managedAdmissionRequestSchema, HValues, vs] at hp
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg (fun x => x.2.1) hp
  have h3 := congrArg (fun x => x.2.2.1) hp
  have h4 := congrArg (fun x => x.2.2.2.1) hp
  have h5 := congrArg (fun x => x.2.2.2.2.1) hp
  have h6 := congrArg (fun x => x.2.2.2.2.2.1) hp
  have h7 := congrArg (fun x => x.2.2.2.2.2.2.1) hp
  have h8 := congrArg (fun x => x.2.2.2.2.2.2.2.1) hp
  have h9 := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hp
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  show (Except.ok ({
    invocation := (Proto.Wire.fieldBytes? (rawFields managedAdmissionRequestSchema vs).toArray 1).getD ByteArray.empty
    history := (Proto.Wire.fieldString? (rawFields managedAdmissionRequestSchema vs).toArray 2).getD ""
    scope := (Proto.Wire.fieldString? (rawFields managedAdmissionRequestSchema vs).toArray 3).getD ""
    claimant := (Proto.Wire.fieldString? (rawFields managedAdmissionRequestSchema vs).toArray 4).getD ""
    kind := (Proto.Wire.fieldUInt32? (rawFields managedAdmissionRequestSchema vs).toArray 5).getD 0
    dispatch := (Proto.Wire.fieldBytes? (rawFields managedAdmissionRequestSchema vs).toArray 6).getD ByteArray.empty
    worker_instance := (Proto.Wire.fieldString? (rawFields managedAdmissionRequestSchema vs).toArray 7).getD ""
    boundary := (Proto.Wire.fieldString? (rawFields managedAdmissionRequestSchema vs).toArray 8).getD ""
    occurrence := (Proto.Wire.fieldString? (rawFields managedAdmissionRequestSchema vs).toArray 9).getD ""
  } : ManagedAdmissionRequest)) = .ok m
  dsimp only [managedAdmissionRequestSchema, vs]
  cases m; congr 1
  exact congr (congr (congr (congr (congr (congr (congr (congr (congrArg ManagedAdmissionRequest.mk h1) h2) h3) h4) h5) h6) h7) h8) h9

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
      Hydra.Agent.Grpc.nonEmptyBounded
    unfold Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.validIdentity at hbd
    simp [hbd, pure, Except.pure]
  have hocc' : Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.identityPart cmd.occurrence.occurrence =
      .ok cmd.occurrence.occurrence := by
    unfold Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.identityPart
      Hydra.Agent.Grpc.nonEmptyBounded
    unfold Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.validIdentity at hocc
    simp [hocc, pure, Except.pure]
  have hdec := managedAdmissionRequest_decode_encode _ (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.decodeRequest
    Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.decodeAt
    Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.parseCommand
  rcases cmd with ⟨op, wi, hd, ⟨ob, oo⟩⟩
  cases op <;>
  · simp [Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.encodeRequest,
      show (ManagedAdmissionRequest.encode _).size ≤ _ from hsize,
      hhist, hscope, hdec, hwi, decodeHandle_encodeHandle hhandle, hbd', hocc', hn,
      bind, Except.bind, pure, Except.pure]
    rw [dite_eq_left hclaim]
    rfl

/-! ### 3. `ManagedRequest` -/

open hydra_authority_v1 (ManagedRequest)

private def managedRequestSchema : ProtoSchema :=
  [⟨1, .bytes, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩, ⟨4, .text, false⟩,
   ⟨5, .uint32, false⟩, ⟨6, .bytes, false⟩, ⟨7, .text, false⟩, ⟨8, .text, false⟩,
   ⟨9, .text, false⟩, ⟨10, .uint32, false⟩, ⟨11, .text, false⟩, ⟨12, .text, false⟩,
   ⟨13, .text, false⟩, ⟨14, .text, false⟩, ⟨15, .text, false⟩, ⟨16, .text, false⟩,
   ⟨17, .text, false⟩, ⟨18, .text, false⟩, ⟨19, .text, false⟩]

private theorem isEmpty_false_of_size32 {b : ByteArray} (h : b.size = 32) : b.isEmpty = false := by
  simp [ByteArray.isEmpty, h]

private theorem isEmpty_false_of_scope {s : String} (h : Hydra.Agent.ReservationScope.valid s = true) :
    s.isEmpty = false := by
  unfold Hydra.Agent.ReservationScope.valid at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  cases hs : s.isEmpty
  · rfl
  · have he : s = "" := String.isEmpty_iff.mp hs
    rw [he] at h; simp at h

private theorem isEmpty_false_of_validIdentity {s : String}
    (h : Hydra.Agent.NamedAuthority.Managed.validIdentity s = true) : s.isEmpty = false := by
  unfold Hydra.Agent.NamedAuthority.Managed.validIdentity at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

private theorem isEmpty_false_of_canonicalNat {s label : String} {n : Nat}
    (h : Hydra.Transport.Proto.Strict.canonicalNat s label = .ok n) : s.isEmpty = false := by
  rw [← canonicalNat_ok_toString h]; exact toString_nat_isEmpty n

private theorem managedRequest_decode_encode_of (m : ManagedRequest)
    (henc : ManagedRequest.encode m = encodeSchema managedRequestSchema
      (m.invocation, m.history, m.scope, m.claimant, m.kind, m.dispatch, m.boundary,
       m.occurrence, m.evidence, m.limit, m.request, m.generation, m.assignment,
       m.operation, m.authority, m.token, m.build, m.receiver, m.directory, PUnit.unit))
    (hsize : (ManagedRequest.encode m).size < UInt64.size) :
    ManagedRequest.decode (ManagedRequest.encode m) = .ok m := by
  rw [henc] at hsize ⊢
  let vs : HValues managedRequestSchema :=
    (m.invocation, m.history, m.scope, m.claimant, m.kind, m.dispatch, m.boundary,
     m.occurrence, m.evidence, m.limit, m.request, m.generation, m.assignment,
     m.operation, m.authority, m.token, m.build, m.receiver, m.directory, PUnit.unit)
  unfold ManagedRequest.decode
  rw [decodeFields_encodeSchema managedRequestSchema vs (by decide) (fits64_all _ _ hsize)]
  have hp := projectSchema_rawFields managedRequestSchema vs (by decide)
  dsimp only [projectSchema, ScalarKind.lookupField, ScalarKind.default,
    managedRequestSchema, HValues, vs] at hp
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg (fun x => x.2.1) hp
  have h3 := congrArg (fun x => x.2.2.1) hp
  have h4 := congrArg (fun x => x.2.2.2.1) hp
  have h5 := congrArg (fun x => x.2.2.2.2.1) hp
  have h6 := congrArg (fun x => x.2.2.2.2.2.1) hp
  have h7 := congrArg (fun x => x.2.2.2.2.2.2.1) hp
  have h8 := congrArg (fun x => x.2.2.2.2.2.2.2.1) hp
  have h9 := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hp
  have h10 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hp
  have h11 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.1) hp
  have h12 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.1) hp
  have h13 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.1) hp
  have h14 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hp
  have h15 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hp
  have h16 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hp
  have h17 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hp
  have h18 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hp
  have h19 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hp
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  show (Except.ok ({
    invocation := (Proto.Wire.fieldBytes? (rawFields managedRequestSchema vs).toArray 1).getD ByteArray.empty
    history := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 2).getD ""
    scope := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 3).getD ""
    claimant := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 4).getD ""
    kind := (Proto.Wire.fieldUInt32? (rawFields managedRequestSchema vs).toArray 5).getD 0
    dispatch := (Proto.Wire.fieldBytes? (rawFields managedRequestSchema vs).toArray 6).getD ByteArray.empty
    boundary := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 7).getD ""
    occurrence := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 8).getD ""
    evidence := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 9).getD ""
    limit := (Proto.Wire.fieldUInt32? (rawFields managedRequestSchema vs).toArray 10).getD 0
    request := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 11).getD ""
    generation := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 12).getD ""
    assignment := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 13).getD ""
    operation := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 14).getD ""
    authority := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 15).getD ""
    token := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 16).getD ""
    build := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 17).getD ""
    receiver := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 18).getD ""
    directory := (Proto.Wire.fieldString? (rawFields managedRequestSchema vs).toArray 19).getD ""
  } : ManagedRequest)) = .ok m
  dsimp only [managedRequestSchema, vs]
  cases m; congr 1
  exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg ManagedRequest.mk h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19

private theorem managed_identityPart_ok {s : String}
    (hs : Hydra.Agent.NamedAuthority.Managed.validIdentity s = true) :
    Hydra.Agent.NamedAuthority.Managed.identityPart s = .ok s := by
  unfold Hydra.Agent.NamedAuthority.Managed.identityPart Hydra.Agent.Grpc.nonEmptyBounded
  unfold Hydra.Agent.NamedAuthority.Managed.validIdentity at hs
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

private theorem managed_read_roundtrip
    {nonce : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {d : Hydra.Agent.NamedAuthority.Managed.Dispatch}
    (hn : nonce.size = 32)
    (hhist : Hydra.Agent.ReservationScope.valid route.history = true)
    (hscope : Hydra.Agent.ReservationScope.valid route.scope = true)
    (hd : Hydra.Agent.NamedAuthority.Managed.validDispatch route d = true)
    (hsize : (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.read d)).size ≤
      Hydra.Agent.NamedAuthority.Managed.maxRequest) :
    Hydra.Agent.NamedAuthority.Managed.decodeRequest route
      (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.read d)) = .ok (.read d) := by
  have h1 := isEmpty_false_of_size32 hn
  have h2 := isEmpty_false_of_scope hhist
  have h3 := isEmpty_false_of_scope hscope
  have h4 := toString_uint64_isEmpty route.claimant
  have h6 : d.encode.isEmpty = false := encodeHandle_isEmpty _
  have hstrEmpty : "".isEmpty = true := rfl
  have hdec := managedRequest_decode_encode_of _ (by
    simp only [ManagedRequest.encode, Id.run, pure, h1, h2, h3, h4, h6, hstrEmpty,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte, bne_self_eq_false,
      managedRequestSchema, encodeSchema, encodeSchemaAux, encodeField, shouldEmit,
      ScalarKind.isDefault, ScalarKind.encodeOne, bne_iff_ne, ne_eq]; rfl)
    (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.NamedAuthority.Managed.decodeRequest
    Hydra.Agent.NamedAuthority.Managed.candidate
    Hydra.Agent.NamedAuthority.Managed.parseCommand
  simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
  simp [hsize, hhist, hscope, hdec, managed_decodeDispatch_ok hd, hn,
    bind, Except.bind, pure, Except.pure]

private theorem managed_claim_roundtrip
    {nonce : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {d : Hydra.Agent.NamedAuthority.Managed.Dispatch} {b o : String}
    (hn : nonce.size = 32)
    (hhist : Hydra.Agent.ReservationScope.valid route.history = true)
    (hscope : Hydra.Agent.ReservationScope.valid route.scope = true)
    (hd : Hydra.Agent.NamedAuthority.Managed.validDispatch route d = true)
    (hb : Hydra.Agent.NamedAuthority.Managed.validIdentity b = true)
    (ho : Hydra.Agent.NamedAuthority.Managed.validIdentity o = true)
    (hsize : (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.claim d b o)).size ≤
      Hydra.Agent.NamedAuthority.Managed.maxRequest) :
    Hydra.Agent.NamedAuthority.Managed.decodeRequest route
      (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.claim d b o)) = .ok (.claim d b o) := by
  have h1 := isEmpty_false_of_size32 hn
  have h2 := isEmpty_false_of_scope hhist
  have h3 := isEmpty_false_of_scope hscope
  have h4 := toString_uint64_isEmpty route.claimant
  have h6 : d.encode.isEmpty = false := encodeHandle_isEmpty _
  have h7 := isEmpty_false_of_validIdentity hb
  have h8 := isEmpty_false_of_validIdentity ho
  have hstrEmpty : "".isEmpty = true := rfl
  have h2beq : ((2 : UInt32) == 0) = false := by decide
  have h2bne : ((2 : UInt32) != 0) = true := by decide
  have hdec := managedRequest_decode_encode_of _ (by
    simp only [ManagedRequest.encode, Id.run, pure, h1, h2, h3, h4, h2bne, h2beq, h6, h7, h8, hstrEmpty,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte, bne_self_eq_false,
      beq_self_eq_true, managedRequestSchema, encodeSchema, encodeSchemaAux, encodeField, shouldEmit,
      ScalarKind.isDefault, ScalarKind.encodeOne])
    (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.NamedAuthority.Managed.decodeRequest
    Hydra.Agent.NamedAuthority.Managed.candidate
    Hydra.Agent.NamedAuthority.Managed.parseCommand
  simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
  simp [hsize, hhist, hscope, hdec, managed_decodeDispatch_ok hd,
    managed_identityPart_ok hb, managed_identityPart_ok ho, hn,
    bind, Except.bind, pure, Except.pure]

private theorem managed_quiet_roundtrip
    {nonce : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {d : Hydra.Agent.NamedAuthority.Managed.Dispatch} {b o e : String}
    (hn : nonce.size = 32)
    (hhist : Hydra.Agent.ReservationScope.valid route.history = true)
    (hscope : Hydra.Agent.ReservationScope.valid route.scope = true)
    (hd : Hydra.Agent.NamedAuthority.Managed.validDispatch route d = true)
    (hb : Hydra.Agent.NamedAuthority.Managed.validIdentity b = true)
    (ho : Hydra.Agent.NamedAuthority.Managed.validIdentity o = true)
    (he : Hydra.Agent.NamedAuthority.Managed.validIdentity e = true)
    (hsize : (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.quiet d b o e)).size ≤
      Hydra.Agent.NamedAuthority.Managed.maxRequest) :
    Hydra.Agent.NamedAuthority.Managed.decodeRequest route
      (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.quiet d b o e)) = .ok (.quiet d b o e) := by
  have h1 := isEmpty_false_of_size32 hn
  have h2 := isEmpty_false_of_scope hhist
  have h3 := isEmpty_false_of_scope hscope
  have h4 := toString_uint64_isEmpty route.claimant
  have h6 : d.encode.isEmpty = false := encodeHandle_isEmpty _
  have h7 := isEmpty_false_of_validIdentity hb
  have h8 := isEmpty_false_of_validIdentity ho
  have h9 := isEmpty_false_of_validIdentity he
  have hstrEmpty : "".isEmpty = true := rfl
  have h3beq : ((3 : UInt32) == 0) = false := by decide
  have h3bne : ((3 : UInt32) != 0) = true := by decide
  have hdec := managedRequest_decode_encode_of _ (by
    simp only [ManagedRequest.encode, Id.run, pure, h1, h2, h3, h4, h3bne, h3beq, h6, h7, h8, h9, hstrEmpty,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte, bne_self_eq_false,
      beq_self_eq_true, managedRequestSchema, encodeSchema, encodeSchemaAux, encodeField, shouldEmit,
      ScalarKind.isDefault, ScalarKind.encodeOne])
    (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.NamedAuthority.Managed.decodeRequest
    Hydra.Agent.NamedAuthority.Managed.candidate
    Hydra.Agent.NamedAuthority.Managed.parseCommand
  simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
  simp [hsize, hhist, hscope, hdec, managed_decodeDispatch_ok hd,
    managed_identityPart_ok hb, managed_identityPart_ok ho, managed_identityPart_ok he, hn,
    bind, Except.bind, pure, Except.pure]

private theorem managed_retire_roundtrip
    {nonce : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {d : Hydra.Agent.NamedAuthority.Managed.Dispatch} {b o : String}
    (hn : nonce.size = 32)
    (hhist : Hydra.Agent.ReservationScope.valid route.history = true)
    (hscope : Hydra.Agent.ReservationScope.valid route.scope = true)
    (hd : Hydra.Agent.NamedAuthority.Managed.validDispatch route d = true)
    (hb : Hydra.Agent.NamedAuthority.Managed.validIdentity b = true)
    (ho : Hydra.Agent.NamedAuthority.Managed.validIdentity o = true)
    (hsize : (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.retire d b o)).size ≤
      Hydra.Agent.NamedAuthority.Managed.maxRequest) :
    Hydra.Agent.NamedAuthority.Managed.decodeRequest route
      (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.retire d b o)) = .ok (.retire d b o) := by
  have h1 := isEmpty_false_of_size32 hn
  have h2 := isEmpty_false_of_scope hhist
  have h3 := isEmpty_false_of_scope hscope
  have h4 := toString_uint64_isEmpty route.claimant
  have h6 : d.encode.isEmpty = false := encodeHandle_isEmpty _
  have h7 := isEmpty_false_of_validIdentity hb
  have h8 := isEmpty_false_of_validIdentity ho
  have hstrEmpty : "".isEmpty = true := rfl
  have h4beq : ((4 : UInt32) == 0) = false := by decide
  have h4bne : ((4 : UInt32) != 0) = true := by decide
  have hdec := managedRequest_decode_encode_of _ (by
    simp only [ManagedRequest.encode, Id.run, pure, h1, h2, h3, h4, h4bne, h4beq, h6, h7, h8, hstrEmpty,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte, bne_self_eq_false,
      beq_self_eq_true, managedRequestSchema, encodeSchema, encodeSchemaAux, encodeField, shouldEmit,
      ScalarKind.isDefault, ScalarKind.encodeOne])
    (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.NamedAuthority.Managed.decodeRequest
    Hydra.Agent.NamedAuthority.Managed.candidate
    Hydra.Agent.NamedAuthority.Managed.parseCommand
  simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
  simp [hsize, hhist, hscope, hdec, managed_decodeDispatch_ok hd,
    managed_identityPart_ok hb, managed_identityPart_ok ho, hn,
    bind, Except.bind, pure, Except.pure]

private theorem managed_scan_roundtrip
    {nonce : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {b : String} {cursor : Option (UInt64 × UInt64 × Nat)} {limit : Nat}
    (hn : nonce.size = 32)
    (hhist : Hydra.Agent.ReservationScope.valid route.history = true)
    (hscope : Hydra.Agent.ReservationScope.valid route.scope = true)
    (hb : Hydra.Agent.NamedAuthority.Managed.validIdentity b = true)
    (hpos : 0 < limit) (hle : limit ≤ 32)
    (hsize : (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.scan b cursor limit)).size ≤
      Hydra.Agent.NamedAuthority.Managed.maxRequest) :
    Hydra.Agent.NamedAuthority.Managed.decodeRequest route
      (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.scan b cursor limit)) =
      .ok (.scan b cursor limit) := by
  have h1 := isEmpty_false_of_size32 hn
  have h2 := isEmpty_false_of_scope hhist
  have h3 := isEmpty_false_of_scope hscope
  have h4 := toString_uint64_isEmpty route.claimant
  have h7 := isEmpty_false_of_validIdentity hb
  have hbaEmpty : ByteArray.empty.isEmpty = true := rfl
  have hstrEmpty : "".isEmpty = true := rfl
  have hlimLt : limit < UInt32.size := Nat.lt_of_le_of_lt hle (by decide)
  have htoNat : limit.toUInt32.toNat = limit := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlimLt]
  have hpos32 : 0 < UInt32.ofNat limit := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlimLt]; exact hpos
  have hle32 : UInt32.ofNat limit ≤ 32 := by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlimLt]; exact hle
  have hlimNz : UInt32.ofNat limit ≠ 0 := by
    intro he; rw [he] at hpos32; exact (Nat.lt_irrefl 0) hpos32
  have hlimBne : (limit.toUInt32 != 0) = true := bne_iff_ne.mpr hlimNz
  have hlimBeq : (limit.toUInt32 == 0) = false := beq_eq_false_iff_ne.mpr hlimNz
  have h5beq : ((5 : UInt32) == 0) = false := by decide
  have h5bne : ((5 : UInt32) != 0) = true := by decide
  unfold Hydra.Agent.NamedAuthority.Managed.decodeRequest
    Hydra.Agent.NamedAuthority.Managed.candidate
    Hydra.Agent.NamedAuthority.Managed.parseCommand
  cases cursor with
  | none =>
    have hdec := managedRequest_decode_encode_of _ (by
      simp only [Option.elim, hle, ↓reduceIte, ManagedRequest.encode, Id.run, pure,
        h1, h2, h3, h4, h7, h5bne, h5beq, hlimBne, hlimBeq, hbaEmpty, hstrEmpty,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_or,
        managedRequestSchema, encodeSchema, encodeSchemaAux, encodeField, shouldEmit,
        ScalarKind.isDefault, ScalarKind.encodeOne])
      (Nat.lt_of_le_of_lt hsize (by decide))
    simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
    dsimp only [Option.elim] at hdec hsize ⊢
    simp only [hle, ↓reduceIte] at hdec hsize ⊢
    simp [hsize, hhist, hscope, hdec, managed_identityPart_ok hb, hpos32, hle32, htoNat, hn, hle,
      bind, Except.bind, pure, Except.pure]
  | some triple =>
    obtain ⟨r, g, a⟩ := triple
    have h11 := toString_uint64_isEmpty r
    have h12 := toString_uint64_isEmpty g
    have h13 := toString_nat_isEmpty a
    have hdec := managedRequest_decode_encode_of _ (by
      simp only [Option.elim, hle, ↓reduceIte, ManagedRequest.encode, Id.run, pure,
        h1, h2, h3, h4, h7, h5bne, h5beq, hlimBne, hlimBeq, h11, h12, h13, hbaEmpty, hstrEmpty,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_or,
        managedRequestSchema, encodeSchema, encodeSchemaAux, encodeField, shouldEmit,
        ScalarKind.isDefault, ScalarKind.encodeOne])
      (Nat.lt_of_le_of_lt hsize (by decide))
    have hcanR : Hydra.Agent.NamedAuthority.Managed.number (toString r) = .ok r :=
      canonicalUInt64_toString r _
    have hcanG : Hydra.Agent.NamedAuthority.Managed.number (toString g) = .ok g :=
      canonicalUInt64_toString g _
    have hcanA : Hydra.Agent.NamedAuthority.Managed.assignment (toString a) = .ok a :=
      canonicalNat_toString a _
    simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
    dsimp only [Option.elim] at hdec hsize ⊢
    simp only [hle, ↓reduceIte] at hdec hsize ⊢
    dsimp only [toString] at hdec hsize h11 hcanR hcanG hcanA ⊢
    simp [hsize, hhist, hscope, hdec, managed_identityPart_ok hb, hpos32, hle32, htoNat, h11,
      hcanR, hcanG, hcanA, hn, hle, bind, Except.bind, pure, Except.pure]

private theorem managed_winner_roundtrip
    {nonce : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {q : Hydra.Agent.NamedAuthority.Managed.Query}
    (hn : nonce.size = 32)
    (hhist : Hydra.Agent.ReservationScope.valid route.history = true)
    (hscope : Hydra.Agent.ReservationScope.valid route.scope = true)
    (hq : Hydra.Agent.NamedAuthority.Managed.validCommand route (.winner q) = true)
    (hsize : (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.winner q)).size ≤
      Hydra.Agent.NamedAuthority.Managed.maxRequest) :
    Hydra.Agent.NamedAuthority.Managed.decodeRequest route
      (Hydra.Agent.NamedAuthority.Managed.encodeRequest nonce route (.winner q)) = .ok (.winner q) := by
  have h1 := isEmpty_false_of_size32 hn
  have h2 := isEmpty_false_of_scope hhist
  have h3 := isEmpty_false_of_scope hscope
  have h4 := toString_uint64_isEmpty route.claimant
  have hbaEmpty : ByteArray.empty.isEmpty = true := rfl
  have hstrEmpty : "".isEmpty = true := rfl
  unfold Hydra.Agent.NamedAuthority.Managed.decodeRequest
    Hydra.Agent.NamedAuthority.Managed.candidate
    Hydra.Agent.NamedAuthority.Managed.parseCommand
  cases q with
  | dispatch r g =>
    have h11 := toString_uint64_isEmpty r
    have h12 := toString_uint64_isEmpty g
    have hdec := managedRequest_decode_encode_of _ (by
      simp only [ManagedRequest.encode, Id.run, pure, h1, h2, h3, h4, h11, h12, hbaEmpty, hstrEmpty,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte, bne_self_eq_false,
        managedRequestSchema, encodeSchema, encodeSchemaAux, encodeField, shouldEmit,
        ScalarKind.isDefault, ScalarKind.encodeOne, bne_iff_ne, ne_eq]; rfl)
      (Nat.lt_of_le_of_lt hsize (by decide))
    simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest] at hdec hsize ⊢
    simp [hsize, hhist, hscope, hdec, Hydra.Agent.NamedAuthority.Managed.number,
      canonicalUInt64_toString, hn, bind, Except.bind, pure, Except.pure]
  | retired gr =>
    simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Except.isOk] at hq
    cases ha : Hydra.Agent.NamedAuthority.Managed.assignment gr.assignment with
    | error _ => rw [ha] at hq; cases hq
    | ok n =>
      have hstr : toString n = gr.assignment := canonicalNat_ok_toString ha
      have h11 := toString_uint64_isEmpty gr.request
      have h12 := toString_uint64_isEmpty gr.generation
      have h13 := isEmpty_false_of_canonicalNat ha
      have h14 := toString_uint64_isEmpty gr.operation
      have hdec := managedRequest_decode_encode_of _ (by
        simp only [Hydra.Agent.NamedAuthority.Managed.grantFields,
          ManagedRequest.encode, Id.run, pure, h1, h2, h3, h4, h11, h12, h13, h14, hbaEmpty, hstrEmpty,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte, bne_self_eq_false,
          managedRequestSchema, encodeSchema, encodeSchemaAux, encodeField, shouldEmit,
          ScalarKind.isDefault, ScalarKind.encodeOne, bne_iff_ne, ne_eq]; rfl)
        (Nat.lt_of_le_of_lt hsize (by decide))
      simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest,
        Hydra.Agent.NamedAuthority.Managed.grantFields] at hdec hsize ⊢
      simp [Hydra.Agent.NamedAuthority.Managed.grant,
        Hydra.Agent.NamedAuthority.Managed.number,
        hsize, hhist, hscope, hdec, canonicalUInt64_toString, ha, hstr, hn,
        bind, Except.bind, pure, Except.pure]
  | approved gr a t b r d =>
    simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Bool.and_eq_true,
      List.all_eq_true, Bool.not_eq_true'] at hq
    obtain ⟨haOk, hall⟩ := hq
    cases ha : Hydra.Agent.NamedAuthority.Managed.assignment gr.assignment with
    | error _ => rw [ha] at haOk; cases haOk
    | ok n =>
      have hstr : toString n = gr.assignment := canonicalNat_ok_toString ha
      have h11 := toString_uint64_isEmpty gr.request
      have h12 := toString_uint64_isEmpty gr.generation
      have h13 := isEmpty_false_of_canonicalNat ha
      have h14 := toString_uint64_isEmpty gr.operation
      have h15 : a.isEmpty = false := hall a (by simp)
      have h16 : t.isEmpty = false := hall t (by simp)
      have h17 : b.isEmpty = false := hall b (by simp)
      have h18 : r.isEmpty = false := hall r (by simp)
      have h19 : d.isEmpty = false := hall d (by simp)
      have hall' : [a, t, b, r, d].all (!·.isEmpty) = true := by
        simp only [List.all_eq_true, Bool.not_eq_true']; exact hall
      have hdec := managedRequest_decode_encode_of _ (by
        simp only [Hydra.Agent.NamedAuthority.Managed.grantFields,
          ManagedRequest.encode, Id.run, pure, h1, h2, h3, h4, h11, h12, h13, h14,
          h15, h16, h17, h18, h19, hbaEmpty, hstrEmpty,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte, bne_self_eq_false,
          managedRequestSchema, encodeSchema, encodeSchemaAux, encodeField, shouldEmit,
          ScalarKind.isDefault, ScalarKind.encodeOne, bne_iff_ne, ne_eq]; rfl)
        (Nat.lt_of_le_of_lt hsize (by decide))
      simp only [Hydra.Agent.NamedAuthority.Managed.encodeRequest,
        Hydra.Agent.NamedAuthority.Managed.grantFields] at hdec hsize ⊢
      simp [Hydra.Agent.NamedAuthority.Managed.grant,
        Hydra.Agent.NamedAuthority.Managed.number,
        hsize, hhist, hscope, hdec, canonicalUInt64_toString, ha, hstr, hall', hn,
        bind, Except.bind, pure, Except.pure]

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
  cases cmd with
  | read d => exact managed_read_roundtrip hn hhist hscope hcmd hsize
  | claim d b o =>
    simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Bool.and_eq_true] at hcmd
    exact managed_claim_roundtrip hn hhist hscope hcmd.1.1 hcmd.1.2 hcmd.2 hsize
  | quiet d b o e =>
    simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Bool.and_eq_true] at hcmd
    exact managed_quiet_roundtrip hn hhist hscope hcmd.1.1.1 hcmd.1.1.2 hcmd.1.2 hcmd.2 hsize
  | retire d b o =>
    simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Bool.and_eq_true] at hcmd
    exact managed_retire_roundtrip hn hhist hscope hcmd.1.1 hcmd.1.2 hcmd.2 hsize
  | scan b cursor limit =>
    simp only [Hydra.Agent.NamedAuthority.Managed.validCommand, Bool.and_eq_true,
      decide_eq_true_eq] at hcmd
    exact managed_scan_roundtrip hn hhist hscope hcmd.1.1 hcmd.1.2 hcmd.2 hsize
  | winner q => exact managed_winner_roundtrip hn hhist hscope hcmd hsize

end Hydra.WorkerRpcLaws.Roundtrip
