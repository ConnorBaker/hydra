module

public import HydraWorkerRpcLaws.Grpc.Roundtrip
public import HydraWorkerRpc.Grpc.Footprint
public import HydraWorkerRpc.Grpc.Footprint.Group
import all HydraWorkerRpc.Grpc.Footprint
import all HydraWorkerRpc.Grpc.Footprint.Generated
import all HydraWorkerRpc.Grpc.Footprint.Group
import all Proto.Wire

/-! `MessageIso`-backed request round-trip laws for `FootprintRequest` and
repeated-field `GroupRequest` batches. -/

namespace Hydra.WorkerRpcLaws.Roundtrip

open Proto.Wire (Field WireType decodeFields decodeFieldsAux encodeBytes fieldBytesMany)
open Hydra.Transport.Proto.ProtoSchema
open Hydra.Transport.Proto.WireRoundtrip

open hydra_footprint_v1 (FootprintRequest GroupRequest)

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
  have hdec : FootprintRequest.decode (FootprintRequest.encode _) = .ok _ :=
    FootprintRequest.iso.decode_encode _ (fun _ => rfl) ⟨by decide, by decide⟩
      (Nat.lt_of_le_of_lt hsize (by decide))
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

public theorem groupRequest_decode_encode (m : GroupRequest)
    (hsize : (GroupRequest.encode m).size < UInt64.size) :
    GroupRequest.decode (GroupRequest.encode m) = .ok m :=
  GroupRequest.iso.decode_encode m (fun _ => rfl) ⟨by decide, by decide⟩ hsize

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
      FootprintRequest.iso.decode_encode _ (fun _ => rfl) ⟨by decide, by decide⟩ hfirstFit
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
