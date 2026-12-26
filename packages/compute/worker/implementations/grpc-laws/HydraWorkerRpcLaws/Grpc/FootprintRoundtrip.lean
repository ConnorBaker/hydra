module

public import HydraWorkerRpcLaws.Grpc.Roundtrip
public import HydraWorkerRpc.Grpc.Footprint
public import HydraWorkerRpc.Grpc.Footprint.Group
import all HydraWorkerRpc.Grpc.Footprint
import all HydraWorkerRpc.Grpc.Footprint.Generated
import all HydraWorkerRpc.Grpc.Footprint.Group
import all Proto.Wire

/-! `ProtoSchema`-backed request round-trip laws for `FootprintRequest` and
repeated-field `GroupRequest` batches. -/

namespace Hydra.WorkerRpcLaws.Roundtrip

open Proto.Wire (Field WireType decodeFields decodeFieldsAux encodeBytes encodeString
  fieldBytesMany)
open Hydra.Transport.Proto.ProtoSchema
open Hydra.Transport.Proto.WireRoundtrip

open hydra_footprint_v1 (FootprintRequest GroupRequest)

private def footprintRequestSchema : ProtoSchema :=
  [⟨1, .bytes, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩, ⟨4, .text, false⟩,
   ⟨5, .text, false⟩, ⟨6, .text, false⟩, ⟨7, .text, false⟩, ⟨8, .text, false⟩]

private theorem footprintRequest_encode_eq (m : FootprintRequest) :
    FootprintRequest.encode m = encodeSchema footprintRequestSchema
      (m.invocation, m.store_scope, m.claimant, m.descriptor,
       m.request, m.generation, m.operation, m.expected, PUnit.unit) := by
  let f1 a := encodeField a ⟨1, .bytes, false⟩ m.invocation
  let f2 a := encodeField a ⟨2, .text, false⟩ m.store_scope
  let f3 a := encodeField a ⟨3, .text, false⟩ m.claimant
  let f4 a := encodeField a ⟨4, .text, false⟩ m.descriptor
  let f5 a := encodeField a ⟨5, .text, false⟩ m.request
  let f6 a := encodeField a ⟨6, .text, false⟩ m.generation
  let f7 a := encodeField a ⟨7, .text, false⟩ m.operation
  let f8 a := encodeField a ⟨8, .text, false⟩ m.expected
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.invocation.isEmpty then acc := encodeBytes acc 1 m.invocation
    if !m.store_scope.isEmpty then acc := encodeString acc 2 m.store_scope
    if !m.claimant.isEmpty then acc := encodeString acc 3 m.claimant
    if !m.descriptor.isEmpty then acc := encodeString acc 4 m.descriptor
    if !m.request.isEmpty then acc := encodeString acc 5 m.request
    if !m.generation.isEmpty then acc := encodeString acc 6 m.generation
    if !m.operation.isEmpty then acc := encodeString acc 7 m.operation
    if !m.expected.isEmpty then acc := encodeString acc 8 m.expected
    return acc) = f8 (f7 (f6 (f5 (f4 (f3 (f2 (f1 ByteArray.empty)))))))
  have s8 : ∀ a, (if (!m.expected.isEmpty) = true then encodeString a 8 m.expected else a) = f8 a :=
    fun a => encode_step_str a 8 m.expected
  have s7 : ∀ a, (if (!m.operation.isEmpty) = true then f8 (encodeString a 7 m.operation) else f8 a) = f8 (f7 a) :=
    fun a => by simp only [encode_if_seq]; exact congrArg f8 (encode_step_str a 7 m.operation)
  have s6 : ∀ a, (if (!m.generation.isEmpty) = true then f8 (f7 (encodeString a 6 m.generation)) else f8 (f7 a)) = f8 (f7 (f6 a)) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 x)) (encode_step_str a 6 m.generation)
  have s5 : ∀ a, (if (!m.request.isEmpty) = true then f8 (f7 (f6 (encodeString a 5 m.request))) else f8 (f7 (f6 a))) = f8 (f7 (f6 (f5 a))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 (f6 x))) (encode_step_str a 5 m.request)
  have s4 : ∀ a, (if (!m.descriptor.isEmpty) = true then f8 (f7 (f6 (f5 (encodeString a 4 m.descriptor)))) else f8 (f7 (f6 (f5 a)))) = f8 (f7 (f6 (f5 (f4 a)))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 (f6 (f5 x)))) (encode_step_str a 4 m.descriptor)
  have s3 : ∀ a, (if (!m.claimant.isEmpty) = true then f8 (f7 (f6 (f5 (f4 (encodeString a 3 m.claimant))))) else f8 (f7 (f6 (f5 (f4 a))))) = f8 (f7 (f6 (f5 (f4 (f3 a))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 (f6 (f5 (f4 x))))) (encode_step_str a 3 m.claimant)
  have s2 : ∀ a, (if (!m.store_scope.isEmpty) = true then f8 (f7 (f6 (f5 (f4 (f3 (encodeString a 2 m.store_scope)))))) else f8 (f7 (f6 (f5 (f4 (f3 a)))))) = f8 (f7 (f6 (f5 (f4 (f3 (f2 a)))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 (f6 (f5 (f4 (f3 x)))))) (encode_step_str a 2 m.store_scope)
  have s1 : ∀ a, (if (!m.invocation.isEmpty) = true then f8 (f7 (f6 (f5 (f4 (f3 (f2 (encodeBytes a 1 m.invocation))))))) else f8 (f7 (f6 (f5 (f4 (f3 (f2 a))))))) = f8 (f7 (f6 (f5 (f4 (f3 (f2 (f1 a))))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f8 (f7 (f6 (f5 (f4 (f3 (f2 x))))))) (encode_step_bytes a 1 m.invocation)
  dsimp only [Id.run, pure]
  simp only [s8, s7, s6, s5, s4, s3, s2, s1]

private theorem footprintRequest_decode_encode (m : FootprintRequest)
    (hsize : (FootprintRequest.encode m).size < UInt64.size) :
    FootprintRequest.decode (FootprintRequest.encode m) = .ok m := by
  rw [footprintRequest_encode_eq] at hsize ⊢
  let vs : HValues footprintRequestSchema :=
    (m.invocation, m.store_scope, m.claimant, m.descriptor,
     m.request, m.generation, m.operation, m.expected, PUnit.unit)
  unfold FootprintRequest.decode
  rw [decodeFields_encodeSchema footprintRequestSchema vs (by decide) (fits64_all _ _ hsize)]
  have hp := projectSchema_rawFields footprintRequestSchema vs (by decide)
  dsimp only [projectSchema, ScalarKind.lookupField, ScalarKind.default,
    footprintRequestSchema, HValues, vs] at hp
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
    invocation := (Proto.Wire.fieldBytes? (rawFields footprintRequestSchema vs).toArray 1).getD ByteArray.empty
    store_scope := (Proto.Wire.fieldString? (rawFields footprintRequestSchema vs).toArray 2).getD ""
    claimant := (Proto.Wire.fieldString? (rawFields footprintRequestSchema vs).toArray 3).getD ""
    descriptor := (Proto.Wire.fieldString? (rawFields footprintRequestSchema vs).toArray 4).getD ""
    request := (Proto.Wire.fieldString? (rawFields footprintRequestSchema vs).toArray 5).getD ""
    generation := (Proto.Wire.fieldString? (rawFields footprintRequestSchema vs).toArray 6).getD ""
    operation := (Proto.Wire.fieldString? (rawFields footprintRequestSchema vs).toArray 7).getD ""
    expected := (Proto.Wire.fieldString? (rawFields footprintRequestSchema vs).toArray 8).getD ""
  } : FootprintRequest)) = .ok m
  dsimp only [footprintRequestSchema, vs]
  cases m; congr 1
  exact congr (congr (congr (congr (congr (congr (congr (congrArg FootprintRequest.mk h1) h2) h3) h4) h5) h6) h7) h8

public theorem footprint_decodeRequest_encodeRequest
    {token : ByteArray} {claimant : UInt64} {scope : String}
    {call : Hydra.Agent.Grpc.Footprint.Call}
    (htok : token.size = 32)
    (hscope : Hydra.Agent.Grpc.Footprint.validScope scope = true)
    (hclaim : call.request.claimant = claimant)
    (hdescLen : call.request.descriptor.utf8ByteSize ≤ 16384)
    (hdescOk : (Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor).isOk = true)
    (hsize : (Hydra.Agent.Grpc.Footprint.encodeRequest token scope call).size ≤
      Hydra.Agent.Grpc.Footprint.maxRequest) :
    Hydra.Agent.Grpc.Footprint.decodeRequest claimant scope
      (Hydra.Agent.Grpc.Footprint.encodeRequest token scope call) = .ok call := by
  have hdec := footprintRequest_decode_encode _ (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.Grpc.Footprint.decodeRequest
  rcases call with ⟨⟨kr, kg⟩, op, ⟨cc, exp, desc⟩⟩
  simp only at hclaim hdescLen hdescOk hsize
  subst hclaim
  cases hdi : Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret desc with
  | error _ => rw [hdi] at hdescOk; cases hdescOk
  | ok parsed =>
    simp [Hydra.Agent.Grpc.Footprint.encodeRequest, hdec, htok, hscope, hdescLen, hdi,
      show (FootprintRequest.encode _).size ≤ _ from hsize,
      canonicalUInt64_toString, toNat?_option_elim,
      bind, Except.bind, pure, Except.pure, discard, Functor.mapConst, Except.map]

private def groupRequestSchema : ProtoSchema := [⟨1, .bytes, false⟩]

private theorem groupRequest_encode_eq (m : GroupRequest) :
    GroupRequest.encode m = encodeSchema groupRequestSchema (m.batch, PUnit.unit) := by
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.batch.isEmpty then acc := encodeBytes acc 1 m.batch
    return acc) = encodeField ByteArray.empty ⟨1, .bytes, false⟩ m.batch
  dsimp only [Id.run, pure]
  exact encode_step_bytes ByteArray.empty 1 m.batch

public theorem groupRequest_decode_encode (m : GroupRequest)
    (hsize : (GroupRequest.encode m).size < UInt64.size) :
    GroupRequest.decode (GroupRequest.encode m) = .ok m := by
  rw [groupRequest_encode_eq] at hsize ⊢
  unfold GroupRequest.decode
  rw [decodeFields_encodeSchema groupRequestSchema (m.batch, PUnit.unit) (by decide)
    (fits64_all _ _ hsize)]
  have hp := projectSchema_rawFields groupRequestSchema (m.batch, PUnit.unit) (by decide)
  dsimp only [projectSchema, ScalarKind.lookupField, ScalarKind.default, groupRequestSchema, HValues] at hp
  have h1 := congrArg Prod.fst hp
  dsimp only at h1
  show (Except.ok ({
    batch := (Proto.Wire.fieldBytes? (rawFields groupRequestSchema (m.batch, PUnit.unit)).toArray 1).getD ByteArray.empty
  } : GroupRequest)) = .ok m
  dsimp only [groupRequestSchema]
  cases m; congr 1
  exact congrArg GroupRequest.mk h1

private theorem decodeFieldsAux_repeatedBytes (items : List ByteArray)
    (hfits : ∀ b ∈ items, b.size < UInt64.size)
    (pre post : ByteArray) (out : Array Field) :
    let encoded := items.foldl (fun acc b => encodeBytes acc 1 b) ByteArray.empty
    decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ encoded ++ post)) pre.size out =
    decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ encoded ++ post)) (pre.size + encoded.size)
      (out ++ (items.map fun b => (⟨1, .lengthDelimited, b⟩ : Field)).toArray) := by
  induction items generalizing pre out with
  | nil => simp
  | cons b rest ih =>
    have hbFit : b.size < UInt64.size := hfits b (List.mem_cons_self ..)
    have hrestFit : ∀ x ∈ rest, x.size < UInt64.size := fun x hx =>
      hfits x (List.mem_cons_of_mem b hx)
    have hfold : ∀ (init : ByteArray) (xs : List ByteArray),
        xs.foldl (fun acc x => encodeBytes acc 1 x) init =
          init ++ xs.foldl (fun acc x => encodeBytes acc 1 x) ByteArray.empty := by
      intro init xs
      induction xs generalizing init with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.foldl_cons]
        rw [ihx (encodeBytes init 1 x), ihx (encodeBytes ByteArray.empty 1 x),
          encodeBytes_eq_append init 1 x, ByteArray.append_assoc]
    dsimp only
    rw [List.foldl_cons, hfold (encodeBytes ByteArray.empty 1 b) rest]
    let e1 := encodeBytes ByteArray.empty 1 b
    let e2 := rest.foldl (fun acc x => encodeBytes acc 1 x) ByteArray.empty
    have hstep := decodeFieldsAux_step_bytes 1 (by decide) b hbFit pre (e2 ++ post) out
    have hrec := ih hrestFit (pre ++ e1) (out.push ⟨1, .lengthDelimited, b⟩)
    dsimp only at hrec
    have heq1 : pre ++ (e1 ++ e2) ++ post = pre ++ e1 ++ (e2 ++ post) := by
      simp only [ByteArray.append_assoc]
    have heq2 : pre ++ (e1 ++ e2) ++ post = (pre ++ e1) ++ e2 ++ post := by
      simp only [ByteArray.append_assoc]
    change decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ (e1 ++ e2) ++ post)) pre.size out =
      decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ (e1 ++ e2) ++ post))
        (pre.size + (e1 ++ e2).size)
        (out ++ ((b :: rest).map fun x => (⟨1, .lengthDelimited, x⟩ : Field)).toArray)
    calc decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ (e1 ++ e2) ++ post)) pre.size out
      _ = decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ e1 ++ (e2 ++ post))) pre.size out := by
            rw [heq1]
      _ = decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ e1 ++ (e2 ++ post)))
            (pre.size + e1.size) (out.push ⟨1, .lengthDelimited, b⟩) := hstep
      _ = decodeFieldsAux (Bytes.Slice.ofByteArray ((pre ++ e1) ++ e2 ++ post))
            (pre ++ e1).size (out.push ⟨1, .lengthDelimited, b⟩) := by
            rw [← heq1, heq2, ByteArray.size_append]
      _ = decodeFieldsAux (Bytes.Slice.ofByteArray ((pre ++ e1) ++ e2 ++ post))
            ((pre ++ e1).size + e2.size)
            (out.push ⟨1, .lengthDelimited, b⟩ ++
              (rest.map fun x => (⟨1, .lengthDelimited, x⟩ : Field)).toArray) := hrec
      _ = decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ (e1 ++ e2) ++ post))
            (pre.size + (e1 ++ e2).size)
            (out ++ ((b :: rest).map fun x => (⟨1, .lengthDelimited, x⟩ : Field)).toArray) := by
            rw [← heq2, ByteArray.size_append, ByteArray.size_append, Nat.add_assoc]
            congr 1; apply Array.toList_inj.mp; simp [Array.toList_append]

private theorem fieldBytesMany_repeated_one (items : List ByteArray) :
    fieldBytesMany (items.map fun b => (⟨1, .lengthDelimited, b⟩ : Field)).toArray 1 =
      items.toArray := by
  unfold fieldBytesMany
  simp only [Id.run, pure, bind]
  rw [← Array.forIn_toList, List.toList_toArray]
  suffices ∀ (acc : Array ByteArray),
      forIn (m := Id) (items.map fun b => (⟨1, .lengthDelimited, b⟩ : Field)) acc
        (fun f s => if (f.number == 1 && f.wireType == WireType.lengthDelimited) = true
          then pure (ForInStep.yield (s.push f.payload))
          else pure (ForInStep.yield s)) = pure (acc ++ items.toArray) by
    simpa [Array.empty_append, pure] using this #[]
  intro acc
  induction items generalizing acc with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.forIn_cons, pure, bind, beq_self_eq_true]
    have hwt : (WireType.lengthDelimited == WireType.lengthDelimited) = true := by decide
    simp only [Bool.true_and, hwt, ↓reduceIte]
    have hstep := ih (acc.push b)
    simp only [pure] at hstep
    rw [hstep]
    apply Array.toList_inj.mp; simp [Array.toList_append]

public theorem decodeRepeatedBytes_encode (items : Array ByteArray)
    (hfits : ∀ b ∈ items, b.size < UInt64.size) :
    let encoded := items.foldl (fun acc b => encodeBytes acc 1 b) ByteArray.empty
    (do
      let fields ← decodeFields (Bytes.Slice.ofByteArray encoded)
      pure (fieldBytesMany fields 1)) = .ok items := by
  dsimp only
  unfold decodeFields
  have h := decodeFieldsAux_repeatedBytes items.toList
    (fun b hb => hfits b (Array.mem_def.mpr hb)) ByteArray.empty ByteArray.empty #[]
  simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.zero_add,
    Array.empty_append, Array.foldl_toList] at h
  rw [h, decodeFieldsAux_end]
  simp only [bind, Except.bind, pure, Except.pure, fieldBytesMany_repeated_one, Array.toArray_toList]

private theorem group_loop_roundtrip
    {token : ByteArray} {claimant : UInt64} {scope : String}
    (htok : token.size = 32)
    (hscope : Hydra.Agent.Grpc.Footprint.validScope scope = true)
    (items : List Hydra.Agent.Grpc.Footprint.Call)
    (hcalls : ∀ c ∈ items,
      c.request.claimant = claimant ∧
      c.request.descriptor.utf8ByteSize ≤ 16384 ∧
      (Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret c.request.descriptor).isOk = true ∧
      (Hydra.Agent.Grpc.Footprint.encodeRequest token scope c).size ≤
        Hydra.Agent.Grpc.Footprint.maxRequest)
    (hnodup : (items.map fun c => (c.key.request, c.key.generation)).Nodup)
    (seen : Std.HashSet (UInt64 × UInt64))
    (hdisj : ∀ c ∈ items, (c.key.request, c.key.generation) ∉ seen)
    (acc : Array Hydra.Agent.Grpc.Footprint.Call) :
    forIn (m := Except String)
      (items.map (Hydra.Agent.Grpc.Footprint.encodeRequest token scope))
      (seen, acc)
      (fun member r => do
        let call ← Hydra.Agent.Grpc.Footprint.decodeRequest claimant scope member
        let key := (call.key.request, call.key.generation)
        if r.1.contains key then throw "duplicate footprint group request"
        pure (ForInStep.yield (r.1.insert key, r.2.push call))) =
    .ok (items.foldl (fun s c => s.insert (c.key.request, c.key.generation)) seen,
      acc ++ items.toArray) := by
  induction items generalizing seen acc with
  | nil => simp [pure, Except.pure]
  | cons c rest ih =>
    obtain ⟨hcClaim, hcDescLen, hcDescOk, hcSize⟩ := hcalls c (List.mem_cons_self ..)
    obtain ⟨hfresh, hrestNodup⟩ := List.nodup_cons.mp hnodup
    have hnotseen : (c.key.request, c.key.generation) ∉ seen := hdisj c (List.mem_cons_self ..)
    have hdec := footprint_decodeRequest_encodeRequest htok hscope hcClaim hcDescLen hcDescOk hcSize
    have hcont : seen.contains (c.key.request, c.key.generation) = false := by
      rw [Bool.eq_false_iff]; intro hmem
      exact hnotseen (Std.HashSet.contains_iff_mem.mp hmem)
    simp only [List.map_cons, List.forIn_cons, hdec, hcont, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, List.foldl_cons]
    have hstep := ih
      (fun x hx => hcalls x (List.mem_cons_of_mem c hx))
      hrestNodup
      (seen.insert (c.key.request, c.key.generation))
      (fun x hx hmem => by
        rcases Std.HashSet.mem_insert.mp hmem with heq | hold
        · have heq' : (c.key.request, c.key.generation) = (x.key.request, x.key.generation) :=
            beq_iff_eq.mp heq
          exact hfresh (by simpa only [heq'] using List.mem_map_of_mem (f := fun c => (c.key.request, c.key.generation)) hx)
        · exact hdisj x (List.mem_cons_of_mem c hx) hold)
      (acc.push c)
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hstep ⊢
    rw [hstep]
    congr 2; apply Array.toList_inj.mp; simp [Array.toList_append]

/-- End-to-end round-trip law for `Footprint.Group.decodeRequest` over
`Footprint.Group.encodeRequest` for valid, duplicate-free groups within the
protocol size bounds. -/
public theorem group_decodeRequest_encodeRequest
    {token : ByteArray} {claimant : UInt64} {scope : String}
    {calls : Array Hydra.Agent.Grpc.Footprint.Call}
    (htok : token.size = 32)
    (hscope : Hydra.Agent.Grpc.Footprint.validScope scope = true)
    (hlo : 2 ≤ calls.size) (hhi : calls.size ≤ 256)
    (hcalls : ∀ c ∈ calls,
      c.request.claimant = claimant ∧
      c.request.descriptor.utf8ByteSize ≤ 16384 ∧
      (Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret c.request.descriptor).isOk = true ∧
      (Hydra.Agent.Grpc.Footprint.encodeRequest token scope c).size ≤
        Hydra.Agent.Grpc.Footprint.maxRequest)
    (hnodup : (calls.toList.map fun c => (c.key.request, c.key.generation)).Nodup)
    (hsize : (Hydra.Agent.Grpc.Footprint.Group.encodeRequest token scope calls).size ≤
      Hydra.Agent.Grpc.Footprint.maxRequest) :
    Hydra.Agent.Grpc.Footprint.Group.decodeRequest claimant scope
      (Hydra.Agent.Grpc.Footprint.Group.encodeRequest token scope calls) = .ok calls := by
  let members := calls.map (Hydra.Agent.Grpc.Footprint.encodeRequest token scope)
  have hfold : calls.foldl (init := ByteArray.empty)
      (fun acc call => Proto.Wire.encodeBytes acc 1
        (Hydra.Agent.Grpc.Footprint.encodeRequest token scope call)) =
      members.foldl (fun acc b => Proto.Wire.encodeBytes acc 1 b) ByteArray.empty := by
    simp only [members, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  have hgrp : GroupRequest.decode
      (Hydra.Agent.Grpc.Footprint.Group.encodeRequest token scope calls) =
      .ok ⟨members.foldl (fun acc b => Proto.Wire.encodeBytes acc 1 b) ByteArray.empty⟩ := by
    have h := groupRequest_decode_encode
      ⟨calls.foldl (init := ByteArray.empty) (fun acc call =>
        Proto.Wire.encodeBytes acc 1 (Hydra.Agent.Grpc.Footprint.encodeRequest token scope call))⟩
      (Nat.lt_of_le_of_lt hsize (by decide))
    simpa [Hydra.Agent.Grpc.Footprint.Group.encodeRequest, hfold] using h
  have hmemFits : ∀ b ∈ members, b.size < UInt64.size := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Array.mem_map.mp hb
    exact Nat.lt_of_le_of_lt (hcalls c hc).2.2.2 (by decide)
  have hrep := decodeRepeatedBytes_encode members hmemFits
  dsimp only at hrep
  cases hf : decodeFields (Bytes.Slice.ofByteArray (members.foldl (fun acc b => Proto.Wire.encodeBytes acc 1 b) ByteArray.empty)) with
  | error e => simp [hf, bind, Except.bind] at hrep
  | ok fields =>
    have hmembers : fieldBytesMany fields 1 = members := by
      simpa [hf, bind, Except.bind, pure, Except.pure] using hrep
    have hfirstPos : 0 < calls.size := by omega
    have hfirstMem : members[0]? =
        some (Hydra.Agent.Grpc.Footprint.encodeRequest token scope calls[0]) := by
      simp [members, hfirstPos]
    have hfirstFit : (FootprintRequest.encode
        ⟨token, scope, toString calls[0].request.claimant, calls[0].request.descriptor,
          toString calls[0].key.request, toString calls[0].key.generation,
          toString calls[0].operation, calls[0].request.expected.elim "" toString⟩).size < UInt64.size :=
      Nat.lt_of_le_of_lt (hcalls calls[0] (Array.getElem_mem hfirstPos)).2.2.2 (by decide)
    have hfirstDec : FootprintRequest.decode
        (Hydra.Agent.Grpc.Footprint.encodeRequest token scope calls[0]) =
        .ok ⟨token, scope, toString calls[0].request.claimant, calls[0].request.descriptor,
          toString calls[0].key.request, toString calls[0].key.generation,
          toString calls[0].operation, calls[0].request.expected.elim "" toString⟩ :=
      footprintRequest_decode_encode _ hfirstFit
    have hloop := group_loop_roundtrip htok hscope calls.toList
      (fun c hc => hcalls c (Array.mem_def.mpr hc)) hnodup {}
      (fun _ _ h => by simp at h) #[]
    unfold Hydra.Agent.Grpc.Footprint.Group.decodeRequest
    simp only [hsize, ↓reduceIte, hgrp, bind, Except.bind, hf, hmembers, pure, Except.pure,
      hfirstMem, hfirstDec]
    rw [show members = (calls.toList.map (Hydra.Agent.Grpc.Footprint.encodeRequest token scope)).toArray by
      apply Array.toList_inj.mp; simp [members], ← Array.forIn_toList, List.toList_toArray]
    simp only [Array.empty_append, Array.toArray_toList,
      bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hloop ⊢
    rw [hloop]
    simp [hlo, hhi]

end Hydra.WorkerRpcLaws.Roundtrip
