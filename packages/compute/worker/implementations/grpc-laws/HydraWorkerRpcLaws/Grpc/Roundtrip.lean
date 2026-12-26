module

public import HydraWorkerRpc.Grpc
public import HydraWorkerRpc.Grpc.Activities
public import HydraWorkerRpc.Grpc.Footprint
public import HydraWorkerRpc.Grpc.Footprint.Group
public import HydraWorkerRpc.Grpc.Joint
public import HydraTransport.Proto.Strict
public import HydraTransportLaws.Proto.ProtoSchema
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

/-! `ProtoSchema`-backed request round-trip laws for `HeldDispatch`, `Evidence`,
`ControlRequest`, `JointRequest`, `ActivityQuery`, `FootprintRequest`, and
repeated-field `GroupRequest` batches. -/

namespace Hydra.WorkerRpcLaws.Roundtrip

open Proto.Wire (Field WireType decodeFields decodeFieldsAux encodeBool encodeBytes
  encodeKey encodeString encodeUInt32 encodeVarint fieldBytesMany)
open Hydra.Transport.Proto
open Hydra.Transport.Proto.ProtoSchema
open Hydra.Transport.Proto.WireRoundtrip

/-! ### Generic helpers -/

public theorem encode_if_seq {α β : Type} (c : Bool) (t e : α) (k : α → β) :
    (if c = true then k t else k e) = k (if c = true then t else e) := by
  cases c <;> rfl

public theorem encode_step_str (acc : ByteArray) (num : Nat) (s : String) :
    (if (!s.isEmpty) = true then encodeString acc num s else acc) =
      encodeField acc ⟨num, .text, false⟩ s := by
  cases hs : s.isEmpty <;>
    simp [encodeField, shouldEmit, ScalarKind.isDefault, ScalarKind.encodeOne, hs]

public theorem encode_step_bytes (acc : ByteArray) (num : Nat) (b : ByteArray) :
    (if (!b.isEmpty) = true then encodeBytes acc num b else acc) =
      encodeField acc ⟨num, .bytes, false⟩ b := by
  cases hb : b.isEmpty <;>
    simp [encodeField, shouldEmit, ScalarKind.isDefault, ScalarKind.encodeOne, hb]

public theorem encode_step_nonEmpty (acc : ByteArray) (num : Nat) (b : ByteArray) :
    (if (!b.isEmpty) = true then encodeBytes acc num b else acc) =
      encodeField acc ⟨num, .nonEmptyMessage, false⟩ b := by
  cases hb : b.isEmpty <;>
    simp [encodeField, shouldEmit, ScalarKind.isDefault, ScalarKind.encodeOne, hb]

public theorem encode_step_uint32 (acc : ByteArray) (num : Nat) (v : UInt32) :
    (if (v != 0) = true then encodeUInt32 acc num v else acc) =
      encodeField acc ⟨num, .uint32, false⟩ v := by
  cases hv : (v == 0) <;>
    simp [encodeField, shouldEmit, ScalarKind.isDefault, ScalarKind.encodeOne, bne, hv]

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
    · rename_i heq
      cases h
      exact eq_of_beq heq
    · cases h

public theorem toString_nat_isEmpty (n : Nat) : (toString n).isEmpty = false := by
  have hpos : 0 < n.repr.length := Nat.length_repr_pos
  rw [Bool.eq_false_iff]
  intro h
  have hempty : n.repr = "" := String.isEmpty_iff.mp h
  rw [hempty] at hpos
  simp at hpos

public theorem toNat?_option_elim (o : Option Nat) : (o.elim "" toString).toNat? = o := by
  cases o with
  | none =>
    exact String.toNat?_eq_none_iff.mpr (by
      rw [← String.isNat_toSlice, Bool.eq_false_iff]; intro h
      have := (String.Slice.isNat_iff.mp h).1; simp at this)
  | some n => exact Nat.toNat?_repr n

private theorem encodeBytes_payload_le (num : Nat) (b : ByteArray) :
    b.size ≤ (encodeBytes ByteArray.empty num b).size := by
  simp only [encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append]
  omega

private theorem encodeString_payload_le (num : Nat) (s : String) :
    s.toUTF8.size ≤ (encodeString ByteArray.empty num s).size :=
  encodeBytes_payload_le num s.toUTF8

private theorem encodeBytes_pos (num : Nat) (b : ByteArray) :
    0 < (encodeBytes ByteArray.empty num b).size := by
  have hg := varint_grows (encodeKey ByteArray.empty num .lengthDelimited) b.size.toUInt64
  simp only [encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append]
  omega

private theorem encodeField_size_le_of_emit (f : FieldSpec) (v : f.kind.TypeOf)
    (he : shouldEmit f v = true) :
    match f.kind, v with
    | .text, t => t.toUTF8.size ≤ (encodeField ByteArray.empty f v).size
    | .bytes, b => b.size ≤ (encodeField ByteArray.empty f v).size
    | .nonEmptyMessage, b => b.size ≤ (encodeField ByteArray.empty f v).size
    | .uint32, _ => True
    | .bool, _ => True := by
  rcases f with ⟨num, kind, emitDefault⟩
  unfold encodeField
  rw [ite_eq_left he]
  cases kind with
  | text => exact encodeString_payload_le num v
  | bytes => exact encodeBytes_payload_le num v
  | nonEmptyMessage => exact encodeBytes_payload_le num v
  | uint32 => trivial
  | bool => trivial

private theorem encodeField_default_size (f : FieldSpec) (v : f.kind.TypeOf)
    (he : shouldEmit f v = false) :
    match f.kind, v with
    | .text, t => t.toUTF8.size = 0
    | .bytes, b => b.size = 0
    | .nonEmptyMessage, b => b.size = 0
    | .uint32, _ => True
    | .bool, _ => True := by
  unfold shouldEmit at he
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at he
  rcases f with ⟨num, kind, _⟩
  cases kind with
  | text =>
    have : v = "" := String.isEmpty_iff.mp he.2
    subst this; rfl
  | bytes => simpa [ScalarKind.isDefault, ByteArray.isEmpty] using he.2
  | nonEmptyMessage => simpa [ScalarKind.isDefault, ByteArray.isEmpty] using he.2
  | uint32 => trivial
  | bool => trivial

private theorem encodeSchema_head_le (f : FieldSpec) (fs : ProtoSchema)
    (v : f.kind.TypeOf) (vs : HValues fs) :
    (encodeField ByteArray.empty f v).size ≤ (encodeSchema (f :: fs) (v, vs)).size := by
  rw [encodeSchema_cons, ByteArray.size_append]; omega

private theorem encodeSchema_tail_le (f : FieldSpec) (fs : ProtoSchema)
    (v : f.kind.TypeOf) (vs : HValues fs) :
    (encodeSchema fs vs).size ≤ (encodeSchema (f :: fs) (v, vs)).size := by
  rw [encodeSchema_cons, ByteArray.size_append]; omega

private theorem fitsStrictField_of_le (f : FieldSpec) (v : f.kind.TypeOf) (bound : Nat)
    (hbound : bound < UInt32.size)
    (hfield : (encodeField ByteArray.empty f v).size ≤ bound)
    (hne : match f.kind, v with
      | .nonEmptyMessage, b => shouldEmit f v = true → 0 < b.size
      | _, _ => True) :
    FitsStrictField f v := by
  cases he : shouldEmit f v with
  | false =>
    have hz := encodeField_default_size f v he
    rcases f with ⟨num, kind, ed⟩
    cases kind with
    | text => dsimp only [FitsStrictField]; omega
    | bytes => dsimp only [FitsStrictField]; omega
    | nonEmptyMessage =>
      exact ⟨fun h => absurd (he.symm.trans h) Bool.false_ne_true, by omega⟩
    | uint32 => trivial
    | bool => trivial
  | true =>
    have hle := encodeField_size_le_of_emit f v he
    rcases f with ⟨num, kind, ed⟩
    cases kind with
    | text => dsimp only [FitsStrictField]; omega
    | bytes => dsimp only [FitsStrictField]; omega
    | nonEmptyMessage => exact ⟨fun _ => hne he, by omega⟩
    | uint32 => trivial
    | bool => trivial

private theorem fitsStrict_cons_of_le {f : FieldSpec} {fs : ProtoSchema}
    {v : f.kind.TypeOf} {vs : HValues fs} {bound : Nat}
    (hb : bound < UInt32.size) (hsz : (encodeSchema (f :: fs) (v, vs)).size ≤ bound)
    (hne : match f.kind, v with
      | .nonEmptyMessage, b => shouldEmit f v = true → 0 < b.size
      | _, _ => True)
    (hrest : FitsStrictSchema fs vs) :
    FitsStrictSchema (f :: fs) (v, vs) :=
  ⟨fitsStrictField_of_le f v bound hb (Nat.le_trans (encodeSchema_head_le f fs v vs) hsz) hne, hrest⟩

private theorem fits64_cons_of_le {f : FieldSpec} {fs : ProtoSchema}
    {v : f.kind.TypeOf} {vs : HValues fs}
    (hsz : (encodeSchema (f :: fs) (v, vs)).size < UInt64.size)
    (hrest : Fits64Schema fs vs) :
    Fits64Schema (f :: fs) (v, vs) := by
  refine ⟨?_, hrest⟩
  have hle := encodeSchema_head_le f fs v vs
  cases he : shouldEmit f v with
  | false =>
    have hz := encodeField_default_size f v he
    rcases f with ⟨num, kind, ed⟩
    cases kind with
    | text => dsimp only [Fits64Field]; omega
    | bytes => dsimp only [Fits64Field]; omega
    | nonEmptyMessage => dsimp only [Fits64Field]; omega
    | uint32 => trivial
    | bool => trivial
  | true =>
    have hp := encodeField_size_le_of_emit f v he
    rcases f with ⟨num, kind, ed⟩
    cases kind with
    | text => dsimp only [Fits64Field]; omega
    | bytes => dsimp only [Fits64Field]; omega
    | nonEmptyMessage => dsimp only [Fits64Field]; omega
    | uint32 => trivial
    | bool => trivial

public theorem fits64_all (s : ProtoSchema) (vs : HValues s)
    (hsz : (encodeSchema s vs).size < UInt64.size) : Fits64Schema s vs := by
  induction s with
  | nil => trivial
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    exact fits64_cons_of_le hsz (ih vs (Nat.lt_of_le_of_lt (encodeSchema_tail_le f fs v vs) hsz))

private theorem shouldEmit_text {num : Nat} {s : String} (h : s.isEmpty = false) :
    shouldEmit ⟨num, .text, false⟩ s = true := by
  simp [shouldEmit, ScalarKind.isDefault, h]

private theorem shouldEmit_nonEmpty {num : Nat} {b : ByteArray} (h : b.isEmpty = false) :
    shouldEmit ⟨num, .nonEmptyMessage, false⟩ b = true := by
  simp [shouldEmit, ScalarKind.isDefault, h]

private theorem shouldEmit_uint32 {num : Nat} {v : UInt32} (h : v ≠ 0) :
    shouldEmit ⟨num, .uint32, false⟩ v = true := by
  simp [shouldEmit, ScalarKind.isDefault, h]

private theorem bytearray_isEmpty_false_of_pos {b : ByteArray} (h : 0 < b.size) :
    b.isEmpty = false := by
  rw [Bool.eq_false_iff]; intro he
  have : b.size = 0 := by simpa [ByteArray.isEmpty] using he
  omega

private theorem size_pos_of_isEmpty_false {b : ByteArray} (h : b.isEmpty = false) :
    0 < b.size := by
  by_contra h0
  have hz : b.size = 0 := by omega
  have : b.isEmpty = true := by simp [ByteArray.isEmpty, hz]
  rw [this] at h; cases h

/-! ### 1. `HeldDispatch`, `Evidence`, and `ControlRequest` -/

open Hydra.Agent.Control (DispatchHandle Evidence)
open hydra_worker_v1 (HeldDispatch ControlRequest)

private def heldDispatchSchema : ProtoSchema :=
  [⟨1, .text, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩,
   ⟨4, .text, false⟩, ⟨5, .text, false⟩, ⟨6, .text, false⟩]

private theorem heldDispatch_encode_eq (m : HeldDispatch) :
    HeldDispatch.encode m = encodeSchema heldDispatchSchema
      (m.request, m.generation, m.operation, m.claimant, m.assignment, m.profile, PUnit.unit) := by
  let f1 a := encodeField a ⟨1, .text, false⟩ m.request
  let f2 a := encodeField a ⟨2, .text, false⟩ m.generation
  let f3 a := encodeField a ⟨3, .text, false⟩ m.operation
  let f4 a := encodeField a ⟨4, .text, false⟩ m.claimant
  let f5 a := encodeField a ⟨5, .text, false⟩ m.assignment
  let f6 a := encodeField a ⟨6, .text, false⟩ m.profile
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.request.isEmpty then acc := encodeString acc 1 m.request
    if !m.generation.isEmpty then acc := encodeString acc 2 m.generation
    if !m.operation.isEmpty then acc := encodeString acc 3 m.operation
    if !m.claimant.isEmpty then acc := encodeString acc 4 m.claimant
    if !m.assignment.isEmpty then acc := encodeString acc 5 m.assignment
    if !m.profile.isEmpty then acc := encodeString acc 6 m.profile
    return acc) = f6 (f5 (f4 (f3 (f2 (f1 ByteArray.empty)))))
  have s6 : ∀ a, (if (!m.profile.isEmpty) = true then encodeString a 6 m.profile else a) = f6 a :=
    fun a => encode_step_str a 6 m.profile
  have s5 : ∀ a, (if (!m.assignment.isEmpty) = true then f6 (encodeString a 5 m.assignment) else f6 a) = f6 (f5 a) :=
    fun a => by simp only [encode_if_seq]; exact congrArg f6 (encode_step_str a 5 m.assignment)
  have s4 : ∀ a, (if (!m.claimant.isEmpty) = true then f6 (f5 (encodeString a 4 m.claimant)) else f6 (f5 a)) = f6 (f5 (f4 a)) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f6 (f5 x)) (encode_step_str a 4 m.claimant)
  have s3 : ∀ a, (if (!m.operation.isEmpty) = true then f6 (f5 (f4 (encodeString a 3 m.operation))) else f6 (f5 (f4 a))) = f6 (f5 (f4 (f3 a))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f6 (f5 (f4 x))) (encode_step_str a 3 m.operation)
  have s2 : ∀ a, (if (!m.generation.isEmpty) = true then f6 (f5 (f4 (f3 (encodeString a 2 m.generation)))) else f6 (f5 (f4 (f3 a)))) = f6 (f5 (f4 (f3 (f2 a)))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f6 (f5 (f4 (f3 x)))) (encode_step_str a 2 m.generation)
  have s1 : ∀ a, (if (!m.request.isEmpty) = true then f6 (f5 (f4 (f3 (f2 (encodeString a 1 m.request))))) else f6 (f5 (f4 (f3 (f2 a))))) = f6 (f5 (f4 (f3 (f2 (f1 a))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f6 (f5 (f4 (f3 (f2 x))))) (encode_step_str a 1 m.request)
  dsimp only [Id.run, pure]
  simp only [s6, s5, s4, s3, s2, s1]

private theorem heldDispatch_decode_encode (m : HeldDispatch)
    (hsize : (HeldDispatch.encode m).size < UInt64.size) :
    HeldDispatch.decode (HeldDispatch.encode m) = .ok m := by
  rw [heldDispatch_encode_eq] at hsize ⊢
  let vs : HValues heldDispatchSchema :=
    (m.request, m.generation, m.operation, m.claimant, m.assignment, m.profile, PUnit.unit)
  unfold HeldDispatch.decode
  rw [decodeFields_encodeSchema heldDispatchSchema vs (by decide) (fits64_all _ _ hsize)]
  have hp := projectSchema_rawFields heldDispatchSchema vs (by decide)
  dsimp only [projectSchema, ScalarKind.lookupField, ScalarKind.default, heldDispatchSchema, HValues, vs] at hp
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg (fun x => x.2.1) hp
  have h3 := congrArg (fun x => x.2.2.1) hp
  have h4 := congrArg (fun x => x.2.2.2.1) hp
  have h5 := congrArg (fun x => x.2.2.2.2.1) hp
  have h6 := congrArg (fun x => x.2.2.2.2.2.1) hp
  dsimp only at h1 h2 h3 h4 h5 h6
  show (Except.ok ({
    request := (Proto.Wire.fieldString? (rawFields heldDispatchSchema vs).toArray 1).getD ""
    generation := (Proto.Wire.fieldString? (rawFields heldDispatchSchema vs).toArray 2).getD ""
    operation := (Proto.Wire.fieldString? (rawFields heldDispatchSchema vs).toArray 3).getD ""
    claimant := (Proto.Wire.fieldString? (rawFields heldDispatchSchema vs).toArray 4).getD ""
    assignment := (Proto.Wire.fieldString? (rawFields heldDispatchSchema vs).toArray 5).getD ""
    profile := (Proto.Wire.fieldString? (rawFields heldDispatchSchema vs).toArray 6).getD ""
  } : HeldDispatch)) = .ok m
  dsimp only [heldDispatchSchema, vs]
  cases m; congr 1
  exact congr (congr (congr (congr (congr (congrArg HeldDispatch.mk h1) h2) h3) h4) h5) h6

public theorem encodeHandle_isEmpty (h : DispatchHandle) :
    (Hydra.Agent.Grpc.encodeHandle h).isEmpty = false := by
  unfold Hydra.Agent.Grpc.encodeHandle
  rw [heldDispatch_encode_eq]
  have h1 := shouldEmit_text (num := 1) (toString_uint64_isEmpty h.key.request)
  have hcons := encodeSchema_cons ⟨1, .text, false⟩
    [⟨2, .text, false⟩, ⟨3, .text, false⟩, ⟨4, .text, false⟩, ⟨5, .text, false⟩, ⟨6, .text, false⟩]
    (toString h.key.request)
    (toString h.key.generation, toString h.dispatch.operation,
     toString h.dispatch.claimant, toString h.dispatch.assignment, h.dispatch.descriptor, PUnit.unit)
  have hp : 0 < (encodeField ByteArray.empty ⟨1, .text, false⟩ (toString h.key.request)).size := by
    unfold encodeField; rw [ite_eq_left h1]
    exact encodeBytes_pos 1 (toString h.key.request).toUTF8
  have hsz : 0 < (encodeSchema heldDispatchSchema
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
  have hdef : Hydra.Agent.Grpc.encodeHandle h = HeldDispatch.encode m := rfl
  have hsz : (encodeSchema heldDispatchSchema
      (m.request, m.generation, m.operation, m.claimant, m.assignment, m.profile, PUnit.unit)).size ≤
      Hydra.Agent.Grpc.maxDispatchBytes := by
    rw [← heldDispatch_encode_eq]; exact hsize
  have hstrict : Strict.checkPrefixRequired (HeldDispatch.encode m) 6
      (Array.replicate 6 .text) (some Hydra.Agent.Grpc.maxDispatchBytes) "worker control" = .ok () := by
    rw [heldDispatch_encode_eq]
    unfold Strict.checkPrefixRequired
    have hfits : FitsStrictSchema heldDispatchSchema
        (m.request, m.generation, m.operation, m.claimant, m.assignment, m.profile, PUnit.unit) :=
      fitsStrict_cons_of_le (by decide) hsz trivial <|
      fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..) hsz) trivial <|
      fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..)
        (Nat.le_trans (encodeSchema_tail_le ..) hsz)) trivial <|
      fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..)
        (Nat.le_trans (encodeSchema_tail_le ..) (Nat.le_trans (encodeSchema_tail_le ..) hsz))) trivial <|
      fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..)
        (Nat.le_trans (encodeSchema_tail_le ..) (Nat.le_trans (encodeSchema_tail_le ..)
          (Nat.le_trans (encodeSchema_tail_le ..) hsz)))) trivial <|
      fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..)
        (Nat.le_trans (encodeSchema_tail_le ..) (Nat.le_trans (encodeSchema_tail_le ..)
          (Nat.le_trans (encodeSchema_tail_le ..) (Nat.le_trans (encodeSchema_tail_le ..) hsz))))) trivial trivial
    rw [decodeStrict_encodeSchema (Array.replicate 6 .text) (· ≤ 6)
      Hydra.Agent.Grpc.maxDispatchBytes "worker control" heldDispatchSchema _
      ⟨by decide, by decide⟩
      (by intro f hf; simp only [heldDispatchSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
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
          | 0 => exact ⟨⟨1, .text, false⟩, by simp [heldDispatchSchema], rfl⟩
          | 1 => exact ⟨⟨2, .text, false⟩, by simp [heldDispatchSchema], rfl⟩
          | 2 => exact ⟨⟨3, .text, false⟩, by simp [heldDispatchSchema], rfl⟩
          | 3 => exact ⟨⟨4, .text, false⟩, by simp [heldDispatchSchema], rfl⟩
          | 4 => exact ⟨⟨5, .text, false⟩, by simp [heldDispatchSchema], rfl⟩
          | 5 => exact ⟨⟨6, .text, false⟩, by simp [heldDispatchSchema], rfl⟩
          | _ + 6 => omega)
      hfits hsz]
    rfl
  unfold Hydra.Agent.Grpc.decodeHandle
  rw [hdef, hstrict, heldDispatch_decode_encode m (Nat.lt_of_le_of_lt hsize (by decide))]
  simp only [bind, Except.bind, pure, Except.pure, hdesc, ↓reduceIte,
    canonicalUInt64_toString, canonicalNat_toString, m]

private def evidenceSchema : ProtoSchema :=
  [⟨1, .text, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩]

private theorem evidence_encode_eq (m : hydra_worker_v1.Evidence) :
    hydra_worker_v1.Evidence.encode m = encodeSchema evidenceSchema
      (m.derivation_path, m.output_name, m.output_path, PUnit.unit) := by
  let f1 a := encodeField a ⟨1, .text, false⟩ m.derivation_path
  let f2 a := encodeField a ⟨2, .text, false⟩ m.output_name
  let f3 a := encodeField a ⟨3, .text, false⟩ m.output_path
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.derivation_path.isEmpty then acc := encodeString acc 1 m.derivation_path
    if !m.output_name.isEmpty then acc := encodeString acc 2 m.output_name
    if !m.output_path.isEmpty then acc := encodeString acc 3 m.output_path
    return acc) = f3 (f2 (f1 ByteArray.empty))
  have s3 : ∀ a, (if (!m.output_path.isEmpty) = true then encodeString a 3 m.output_path else a) = f3 a :=
    fun a => encode_step_str a 3 m.output_path
  have s2 : ∀ a, (if (!m.output_name.isEmpty) = true then f3 (encodeString a 2 m.output_name) else f3 a) = f3 (f2 a) :=
    fun a => by simp only [encode_if_seq]; exact congrArg f3 (encode_step_str a 2 m.output_name)
  have s1 : ∀ a, (if (!m.derivation_path.isEmpty) = true then f3 (f2 (encodeString a 1 m.derivation_path)) else f3 (f2 a)) = f3 (f2 (f1 a)) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f3 (f2 x)) (encode_step_str a 1 m.derivation_path)
  dsimp only [Id.run, pure]
  simp only [s3, s2, s1]

private theorem evidence_decode_encode (m : hydra_worker_v1.Evidence)
    (hsize : (hydra_worker_v1.Evidence.encode m).size < UInt64.size) :
    hydra_worker_v1.Evidence.decode (hydra_worker_v1.Evidence.encode m) = .ok m := by
  rw [evidence_encode_eq] at hsize ⊢
  let vs : HValues evidenceSchema := (m.derivation_path, m.output_name, m.output_path, PUnit.unit)
  unfold hydra_worker_v1.Evidence.decode
  rw [decodeFields_encodeSchema evidenceSchema vs (by decide) (fits64_all _ _ hsize)]
  have hp := projectSchema_rawFields evidenceSchema vs (by decide)
  dsimp only [projectSchema, ScalarKind.lookupField, ScalarKind.default, evidenceSchema, HValues, vs] at hp
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg (fun x => x.2.1) hp
  have h3 := congrArg (fun x => x.2.2.1) hp
  dsimp only at h1 h2 h3
  show (Except.ok ({
    derivation_path := (Proto.Wire.fieldString? (rawFields evidenceSchema vs).toArray 1).getD ""
    output_name := (Proto.Wire.fieldString? (rawFields evidenceSchema vs).toArray 2).getD ""
    output_path := (Proto.Wire.fieldString? (rawFields evidenceSchema vs).toArray 3).getD ""
  } : hydra_worker_v1.Evidence)) = .ok m
  dsimp only [evidenceSchema, vs]
  cases m; congr 1
  exact congr (congr (congrArg hydra_worker_v1.Evidence.mk h1) h2) h3

public theorem decodeEvidence_encodeEvidence {e : Evidence}
    (hv : Hydra.Agent.Grpc.validEvidence e = true) :
    Hydra.Agent.Grpc.decodeEvidence (Hydra.Agent.Grpc.encodeEvidence e) = .ok e := by
  unfold Hydra.Agent.Grpc.validEvidence at hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hsize⟩ := hv
  let m : hydra_worker_v1.Evidence := ⟨e.derivationPath, e.outputName, e.outputPath⟩
  have hsz : (encodeSchema evidenceSchema
      (m.derivation_path, m.output_name, m.output_path, PUnit.unit)).size ≤ 32768 := by
    rw [← evidence_encode_eq]; exact hsize
  have hstrict : Strict.checkPrefixRequired (hydra_worker_v1.Evidence.encode m) 3
      (Array.replicate 3 .text) (some 32768) "worker control" = .ok () := by
    rw [evidence_encode_eq]
    unfold Strict.checkPrefixRequired
    have hfits : FitsStrictSchema evidenceSchema
        (m.derivation_path, m.output_name, m.output_path, PUnit.unit) :=
      fitsStrict_cons_of_le (by decide) hsz trivial <|
      fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..) hsz) trivial <|
      fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..)
        (Nat.le_trans (encodeSchema_tail_le ..) hsz)) trivial trivial
    rw [decodeStrict_encodeSchema (Array.replicate 3 .text) (· ≤ 3) 32768 "worker control"
      evidenceSchema _ ⟨by decide, by decide⟩
      (by intro f hf; simp only [evidenceSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl <;> exact ⟨.text, rfl, rfl⟩)
      (by simp [evidenceSchema, AllRequiredEmitted, m,
            shouldEmit_text h1, shouldEmit_text h2, shouldEmit_text h3])
      (by intro idx hlt _; simp only [Array.size_replicate] at hlt
          match idx with
          | 0 => exact ⟨⟨1, .text, false⟩, by simp [evidenceSchema], rfl⟩
          | 1 => exact ⟨⟨2, .text, false⟩, by simp [evidenceSchema], rfl⟩
          | 2 => exact ⟨⟨3, .text, false⟩, by simp [evidenceSchema], rfl⟩
          | _ + 3 => omega)
      hfits hsz]
    rfl
  unfold Hydra.Agent.Grpc.decodeEvidence
  have hdec := evidence_decode_encode m (Nat.lt_of_le_of_lt hsize (by decide))
  have hne : (!(e.derivationPath.isEmpty) && !(e.outputName.isEmpty) && !(e.outputPath.isEmpty)) = true := by
    simp [h1, h2, h3]
  show (do
    Strict.checkPrefixRequired (hydra_worker_v1.Evidence.encode m) 3
      (Array.replicate 3 .text) (some 32768) "worker control"
    let wire ← hydra_worker_v1.Evidence.decode (hydra_worker_v1.Evidence.encode m)
    unless !wire.derivation_path.isEmpty && !wire.output_name.isEmpty && !wire.output_path.isEmpty do
      throw "worker evidence requires the derivation, output name, and output path"
    return (⟨wire.derivation_path, wire.output_name, wire.output_path⟩ : Evidence)) = .ok e
  rw [hstrict, hdec]
  simp only [bind, Except.bind, pure, Except.pure, m, hne, ↓reduceIte]

private def controlRequestSchema : ProtoSchema :=
  [⟨1, .nonEmptyMessage, false⟩, ⟨2, .uint32, false⟩,
   ⟨3, .nonEmptyMessage, false⟩, ⟨4, .text, false⟩]

private theorem controlRequest_encode_eq (m : ControlRequest) :
    ControlRequest.encode m = encodeSchema controlRequestSchema
      (m.dispatch, m.operation, m.evidence, m.reservation_scope, PUnit.unit) := by
  let f1 a := encodeField a ⟨1, .nonEmptyMessage, false⟩ m.dispatch
  let f2 a := encodeField a ⟨2, .uint32, false⟩ m.operation
  let f3 a := encodeField a ⟨3, .nonEmptyMessage, false⟩ m.evidence
  let f4 a := encodeField a ⟨4, .text, false⟩ m.reservation_scope
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.dispatch.isEmpty then acc := encodeBytes acc 1 m.dispatch
    if m.operation != 0 then acc := encodeUInt32 acc 2 m.operation
    if !m.evidence.isEmpty then acc := encodeBytes acc 3 m.evidence
    if !m.reservation_scope.isEmpty then acc := encodeString acc 4 m.reservation_scope
    return acc) = f4 (f3 (f2 (f1 ByteArray.empty)))
  have s4 : ∀ a, (if (!m.reservation_scope.isEmpty) = true then encodeString a 4 m.reservation_scope else a) = f4 a :=
    fun a => encode_step_str a 4 m.reservation_scope
  have s3 : ∀ a, (if (!m.evidence.isEmpty) = true then f4 (encodeBytes a 3 m.evidence) else f4 a) = f4 (f3 a) :=
    fun a => by simp only [encode_if_seq]; exact congrArg f4 (encode_step_nonEmpty a 3 m.evidence)
  have s2 : ∀ a, (if (m.operation != 0) = true then f4 (f3 (encodeUInt32 a 2 m.operation)) else f4 (f3 a)) = f4 (f3 (f2 a)) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f4 (f3 x)) (encode_step_uint32 a 2 m.operation)
  have s1 : ∀ a, (if (!m.dispatch.isEmpty) = true then f4 (f3 (f2 (encodeBytes a 1 m.dispatch))) else f4 (f3 (f2 a))) = f4 (f3 (f2 (f1 a))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f4 (f3 (f2 x))) (encode_step_nonEmpty a 1 m.dispatch)
  dsimp only [Id.run, pure]
  simp only [s4, s3, s2, s1]

private theorem controlRequest_decode_encode (m : ControlRequest)
    (hsize : (ControlRequest.encode m).size < UInt64.size) :
    ControlRequest.decode (ControlRequest.encode m) = .ok m := by
  rw [controlRequest_encode_eq] at hsize ⊢
  let vs : HValues controlRequestSchema :=
    (m.dispatch, m.operation, m.evidence, m.reservation_scope, PUnit.unit)
  unfold ControlRequest.decode
  rw [decodeFields_encodeSchema controlRequestSchema vs (by decide) (fits64_all _ _ hsize)]
  have hp := projectSchema_rawFields controlRequestSchema vs (by decide)
  dsimp only [projectSchema, ScalarKind.lookupField, ScalarKind.default, controlRequestSchema, HValues, vs] at hp
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg (fun x => x.2.1) hp
  have h3 := congrArg (fun x => x.2.2.1) hp
  have h4 := congrArg (fun x => x.2.2.2.1) hp
  dsimp only at h1 h2 h3 h4
  show (Except.ok ({
    dispatch := (Proto.Wire.fieldBytes? (rawFields controlRequestSchema vs).toArray 1).getD ByteArray.empty
    operation := (Proto.Wire.fieldUInt32? (rawFields controlRequestSchema vs).toArray 2).getD 0
    evidence := (Proto.Wire.fieldBytes? (rawFields controlRequestSchema vs).toArray 3).getD ByteArray.empty
    reservation_scope := (Proto.Wire.fieldString? (rawFields controlRequestSchema vs).toArray 4).getD ""
  } : ControlRequest)) = .ok m
  dsimp only [controlRequestSchema, vs]
  cases m; congr 1
  exact congr (congr (congr (congrArg ControlRequest.mk h1) h2) h3) h4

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
  have hsz : (encodeSchema controlRequestSchema
      (m.dispatch, m.operation, m.evidence, m.reservation_scope, PUnit.unit)).size ≤ 32768 := by
    rw [← controlRequest_encode_eq]; exact hsize
  have hstrict : Strict.checkPrefixRequired (ControlRequest.encode m) 2
      #[.nonEmptyMessage, .uint32, .nonEmptyMessage, .text] (some 32768) "worker control" = .ok () := by
    rw [controlRequest_encode_eq]
    unfold Strict.checkPrefixRequired
    have hfits : FitsStrictSchema controlRequestSchema
        (m.dispatch, m.operation, m.evidence, m.reservation_scope, PUnit.unit) :=
      fitsStrict_cons_of_le (by decide) hsz (fun _ => size_pos_of_isEmpty_false hdispNe) <|
      fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..) hsz) trivial <|
      fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..)
        (Nat.le_trans (encodeSchema_tail_le ..) hsz))
        (fun he => by
          have : m.evidence.isEmpty = false := by
            simp [shouldEmit, ScalarKind.isDefault] at he; exact he
          exact size_pos_of_isEmpty_false this) <|
      fitsStrict_cons_of_le (by decide) (Nat.le_trans (encodeSchema_tail_le ..)
        (Nat.le_trans (encodeSchema_tail_le ..) (Nat.le_trans (encodeSchema_tail_le ..) hsz))) trivial trivial
    rw [decodeStrict_encodeSchema #[.nonEmptyMessage, .uint32, .nonEmptyMessage, .text] (· ≤ 2)
      32768 "worker control" controlRequestSchema _ ⟨by decide, by decide⟩
      (by intro f hf; simp only [controlRequestSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl
          · exact ⟨.nonEmptyMessage, rfl, rfl⟩
          · exact ⟨.uint32, rfl, rfl⟩
          · exact ⟨.nonEmptyMessage, rfl, rfl⟩
          · exact ⟨.text, rfl, rfl⟩)
      (by simp [controlRequestSchema, AllRequiredEmitted, m,
            shouldEmit_nonEmpty hdispNe, shouldEmit_uint32 hopNe])
      (by intro idx hlt hreq
          match idx with
          | 0 => exact ⟨⟨1, .nonEmptyMessage, false⟩, by simp [controlRequestSchema], rfl⟩
          | 1 => exact ⟨⟨2, .uint32, false⟩, by simp [controlRequestSchema], rfl⟩
          | 2 => simp at hreq
          | 3 => simp at hreq
          | _ + 4 => change _ < 4 at hlt; omega)
      hfits hsz]
    rfl
  unfold Hydra.Agent.Grpc.decodeRequest
  have hdec := controlRequest_decode_encode m (Nat.lt_of_le_of_lt hsize (by decide))
  have hsc : (scope.isEmpty || Hydra.Agent.ReservationScope.valid scope) = true := by
    cases hscope with | inl h => simp [h] | inr h => simp [h]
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
    have hev := decodeEvidence_encodeEvidence hcmd
    simp [Hydra.Agent.Grpc.Command.code, Hydra.Agent.Grpc.Command.data, hev,
      Hydra.Agent.Grpc.encodeRequest]
  | bind | start | observe | revoke | confirmQuiescence | settle =>
    simp only [Hydra.Agent.Grpc.Command.code, Hydra.Agent.Grpc.Command.data]
    exact rfl

/-! ### 2. `JointRequest` -/

open hydra_joint_v2 (JointRequest)

private def jointRequestSchema : ProtoSchema :=
  [⟨1, .bytes, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩, ⟨4, .text, false⟩,
   ⟨5, .bytes, false⟩, ⟨6, .text, false⟩, ⟨7, .bytes, false⟩]

private theorem jointRequest_encode_eq (m : JointRequest) :
    JointRequest.encode m = encodeSchema jointRequestSchema
      (m.invocation, m.history, m.scope, m.boundary, m.dispatch, m.command, m.expected, PUnit.unit) := by
  let f1 a := encodeField a ⟨1, .bytes, false⟩ m.invocation
  let f2 a := encodeField a ⟨2, .text, false⟩ m.history
  let f3 a := encodeField a ⟨3, .text, false⟩ m.scope
  let f4 a := encodeField a ⟨4, .text, false⟩ m.boundary
  let f5 a := encodeField a ⟨5, .bytes, false⟩ m.dispatch
  let f6 a := encodeField a ⟨6, .text, false⟩ m.command
  let f7 a := encodeField a ⟨7, .bytes, false⟩ m.expected
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.invocation.isEmpty then acc := encodeBytes acc 1 m.invocation
    if !m.history.isEmpty then acc := encodeString acc 2 m.history
    if !m.scope.isEmpty then acc := encodeString acc 3 m.scope
    if !m.boundary.isEmpty then acc := encodeString acc 4 m.boundary
    if !m.dispatch.isEmpty then acc := encodeBytes acc 5 m.dispatch
    if !m.command.isEmpty then acc := encodeString acc 6 m.command
    if !m.expected.isEmpty then acc := encodeBytes acc 7 m.expected
    return acc) = f7 (f6 (f5 (f4 (f3 (f2 (f1 ByteArray.empty))))))
  have s7 : ∀ a, (if (!m.expected.isEmpty) = true then encodeBytes a 7 m.expected else a) = f7 a :=
    fun a => encode_step_bytes a 7 m.expected
  have s6 : ∀ a, (if (!m.command.isEmpty) = true then f7 (encodeString a 6 m.command) else f7 a) = f7 (f6 a) :=
    fun a => by simp only [encode_if_seq]; exact congrArg f7 (encode_step_str a 6 m.command)
  have s5 : ∀ a, (if (!m.dispatch.isEmpty) = true then f7 (f6 (encodeBytes a 5 m.dispatch)) else f7 (f6 a)) = f7 (f6 (f5 a)) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f7 (f6 x)) (encode_step_bytes a 5 m.dispatch)
  have s4 : ∀ a, (if (!m.boundary.isEmpty) = true then f7 (f6 (f5 (encodeString a 4 m.boundary))) else f7 (f6 (f5 a))) = f7 (f6 (f5 (f4 a))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f7 (f6 (f5 x))) (encode_step_str a 4 m.boundary)
  have s3 : ∀ a, (if (!m.scope.isEmpty) = true then f7 (f6 (f5 (f4 (encodeString a 3 m.scope)))) else f7 (f6 (f5 (f4 a)))) = f7 (f6 (f5 (f4 (f3 a)))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f7 (f6 (f5 (f4 x)))) (encode_step_str a 3 m.scope)
  have s2 : ∀ a, (if (!m.history.isEmpty) = true then f7 (f6 (f5 (f4 (f3 (encodeString a 2 m.history))))) else f7 (f6 (f5 (f4 (f3 a))))) = f7 (f6 (f5 (f4 (f3 (f2 a))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f7 (f6 (f5 (f4 (f3 x))))) (encode_step_str a 2 m.history)
  have s1 : ∀ a, (if (!m.invocation.isEmpty) = true then f7 (f6 (f5 (f4 (f3 (f2 (encodeBytes a 1 m.invocation)))))) else f7 (f6 (f5 (f4 (f3 (f2 a)))))) = f7 (f6 (f5 (f4 (f3 (f2 (f1 a)))))) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f7 (f6 (f5 (f4 (f3 (f2 x)))))) (encode_step_bytes a 1 m.invocation)
  dsimp only [Id.run, pure]
  simp only [s7, s6, s5, s4, s3, s2, s1]

private theorem jointRequest_decode_encode (m : JointRequest)
    (hsize : (JointRequest.encode m).size < UInt64.size) :
    JointRequest.decode (JointRequest.encode m) = .ok m := by
  rw [jointRequest_encode_eq] at hsize ⊢
  let vs : HValues jointRequestSchema :=
    (m.invocation, m.history, m.scope, m.boundary, m.dispatch, m.command, m.expected, PUnit.unit)
  unfold JointRequest.decode
  rw [decodeFields_encodeSchema jointRequestSchema vs (by decide) (fits64_all _ _ hsize)]
  have hp := projectSchema_rawFields jointRequestSchema vs (by decide)
  dsimp only [projectSchema, ScalarKind.lookupField, ScalarKind.default, jointRequestSchema, HValues, vs] at hp
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg (fun x => x.2.1) hp
  have h3 := congrArg (fun x => x.2.2.1) hp
  have h4 := congrArg (fun x => x.2.2.2.1) hp
  have h5 := congrArg (fun x => x.2.2.2.2.1) hp
  have h6 := congrArg (fun x => x.2.2.2.2.2.1) hp
  have h7 := congrArg (fun x => x.2.2.2.2.2.2.1) hp
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  show (Except.ok ({
    invocation := (Proto.Wire.fieldBytes? (rawFields jointRequestSchema vs).toArray 1).getD ByteArray.empty
    history := (Proto.Wire.fieldString? (rawFields jointRequestSchema vs).toArray 2).getD ""
    scope := (Proto.Wire.fieldString? (rawFields jointRequestSchema vs).toArray 3).getD ""
    boundary := (Proto.Wire.fieldString? (rawFields jointRequestSchema vs).toArray 4).getD ""
    dispatch := (Proto.Wire.fieldBytes? (rawFields jointRequestSchema vs).toArray 5).getD ByteArray.empty
    command := (Proto.Wire.fieldString? (rawFields jointRequestSchema vs).toArray 6).getD ""
    expected := (Proto.Wire.fieldBytes? (rawFields jointRequestSchema vs).toArray 7).getD ByteArray.empty
  } : JointRequest)) = .ok m
  dsimp only [jointRequestSchema, vs]
  cases m; congr 1
  exact congr (congr (congr (congr (congr (congr (congrArg JointRequest.mk h1) h2) h3) h4) h5) h6) h7

public theorem joint_decode_encode {token : ByteArray} {q : Hydra.Agent.Grpc.Joint.Request}
    (htok : token.size = 32)
    (hv : Hydra.Agent.Grpc.Joint.validRequest q = true)
    (hsize : (Hydra.Agent.Grpc.Joint.encode token q).size ≤ 1024 * 1024 + 65536) :
    Hydra.Agent.Grpc.Joint.decode (Hydra.Agent.Grpc.Joint.encode token q) = some q := by
  unfold Hydra.Agent.Grpc.Joint.validRequest at hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hhist, hscope⟩, hbne⟩, hblen⟩, hhandle⟩, hclaim⟩, hcmd⟩ := hv
  have hdec := jointRequest_decode_encode _ (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.Grpc.Joint.decode Hydra.Agent.Grpc.Joint.encode at *
  rcases q with ⟨⟨⟨rh, rs, rc⟩, rb⟩, rhdl, rcmd⟩
  simp only at hclaim hhist hscope hbne hblen hhandle hcmd hdec hsize ⊢
  subst hclaim
  have hcheck : (token.size == 32 && Hydra.Agent.ReservationScope.valid rh &&
      Hydra.Agent.ReservationScope.valid rs && !rb.isEmpty && rb.utf8ByteSize ≤ 128) = true := by
    simp [htok, hhist, hscope, hbne, hblen]
  have hhdl := decodeHandle_encodeHandle hhandle
  cases rcmd with
  | advance =>
    have hsz : (JointRequest.encode ⟨token, rh, rs, rb, Hydra.Agent.Grpc.encodeHandle rhdl, "advance", ByteArray.empty⟩).size ≤
        Hydra.Agent.Grpc.Joint.maxRequest := hsize
    simp only [bind, Option.bind, guard, pure, hsz, ↓reduceIte]
    rw [hdec]
    simp only [Except.toOption, hcheck, hhdl, ↓reduceIte, beq_self_eq_true]
  | read =>
    have hsz : (JointRequest.encode ⟨token, rh, rs, rb, Hydra.Agent.Grpc.encodeHandle rhdl, "read", ByteArray.empty⟩).size ≤
        Hydra.Agent.Grpc.Joint.maxRequest := hsize
    simp only [bind, Option.bind, guard, pure, hsz, ↓reduceIte]
    rw [hdec]
    simp only [Except.toOption, hcheck, hhdl, ↓reduceIte, beq_self_eq_true]
  | commit r =>
    have hsz : (JointRequest.encode ⟨token, rh, rs, rb, Hydra.Agent.Grpc.encodeHandle rhdl, "commit", r⟩).size ≤
        Hydra.Agent.Grpc.Joint.maxRequest := hsize
    have hf : Hydra.Agent.Grpc.Joint.fits r = true := hcmd
    simp only [bind, Option.bind, guard, pure, hsz, ↓reduceIte]
    rw [hdec]
    simp only [Except.toOption, hcheck, hhdl, ↓reduceIte, hf, SeqRight.seqRight,
      Option.bind_some, beq_self_eq_true]
  | retain r =>
    have hsz : (JointRequest.encode ⟨token, rh, rs, rb, Hydra.Agent.Grpc.encodeHandle rhdl, "retain", r⟩).size ≤
        Hydra.Agent.Grpc.Joint.maxRequest := hsize
    have hf : Hydra.Agent.Grpc.Joint.fits r = true := hcmd
    simp only [bind, Option.bind, guard, pure, hsz, ↓reduceIte]
    rw [hdec]
    simp only [Except.toOption, hcheck, hhdl, ↓reduceIte, hf, SeqRight.seqRight,
      Option.bind_some, beq_self_eq_true]
  | settle r =>
    have hsz : (JointRequest.encode ⟨token, rh, rs, rb, Hydra.Agent.Grpc.encodeHandle rhdl, "settle", r⟩).size ≤
        Hydra.Agent.Grpc.Joint.maxRequest := hsize
    have hf : Hydra.Agent.Grpc.Joint.fits r = true := hcmd
    simp only [bind, Option.bind, guard, pure, hsz, ↓reduceIte]
    rw [hdec]
    simp only [Except.toOption, hcheck, hhdl, ↓reduceIte, hf, SeqRight.seqRight,
      Option.bind_some, beq_self_eq_true]

/-! ### 3. `ActivityQuery` (`Activities` & `NamedObservation`) -/

open hydra_activities_v1 (ActivityQuery)

private def activityQuerySchema : ProtoSchema :=
  [⟨1, .text, false⟩, ⟨2, .bytes, false⟩, ⟨3, .bytes, false⟩]

private theorem activityQuery_encode_eq (m : ActivityQuery) :
    ActivityQuery.encode m = encodeSchema activityQuerySchema
      (m.scope, m.dispatch, m.evidence, PUnit.unit) := by
  let f1 a := encodeField a ⟨1, .text, false⟩ m.scope
  let f2 a := encodeField a ⟨2, .bytes, false⟩ m.dispatch
  let f3 a := encodeField a ⟨3, .bytes, false⟩ m.evidence
  show (Id.run do
    let mut acc := ByteArray.empty
    if !m.scope.isEmpty then acc := encodeString acc 1 m.scope
    if !m.dispatch.isEmpty then acc := encodeBytes acc 2 m.dispatch
    if !m.evidence.isEmpty then acc := encodeBytes acc 3 m.evidence
    return acc) = f3 (f2 (f1 ByteArray.empty))
  have s3 : ∀ a, (if (!m.evidence.isEmpty) = true then encodeBytes a 3 m.evidence else a) = f3 a :=
    fun a => encode_step_bytes a 3 m.evidence
  have s2 : ∀ a, (if (!m.dispatch.isEmpty) = true then f3 (encodeBytes a 2 m.dispatch) else f3 a) = f3 (f2 a) :=
    fun a => by simp only [encode_if_seq]; exact congrArg f3 (encode_step_bytes a 2 m.dispatch)
  have s1 : ∀ a, (if (!m.scope.isEmpty) = true then f3 (f2 (encodeString a 1 m.scope)) else f3 (f2 a)) = f3 (f2 (f1 a)) :=
    fun a => by simp only [encode_if_seq]; exact congrArg (fun x => f3 (f2 x)) (encode_step_str a 1 m.scope)
  dsimp only [Id.run, pure]
  simp only [s3, s2, s1]

private theorem activityQuery_decode_encode (m : ActivityQuery)
    (hsize : (ActivityQuery.encode m).size < UInt64.size) :
    ActivityQuery.decode (ActivityQuery.encode m) = .ok m := by
  rw [activityQuery_encode_eq] at hsize ⊢
  let vs : HValues activityQuerySchema := (m.scope, m.dispatch, m.evidence, PUnit.unit)
  unfold ActivityQuery.decode
  rw [decodeFields_encodeSchema activityQuerySchema vs (by decide) (fits64_all _ _ hsize)]
  have hp := projectSchema_rawFields activityQuerySchema vs (by decide)
  dsimp only [projectSchema, ScalarKind.lookupField, ScalarKind.default, activityQuerySchema, HValues, vs] at hp
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg (fun x => x.2.1) hp
  have h3 := congrArg (fun x => x.2.2.1) hp
  dsimp only at h1 h2 h3
  show (Except.ok ({
    scope := (Proto.Wire.fieldString? (rawFields activityQuerySchema vs).toArray 1).getD ""
    dispatch := (Proto.Wire.fieldBytes? (rawFields activityQuerySchema vs).toArray 2).getD ByteArray.empty
    evidence := (Proto.Wire.fieldBytes? (rawFields activityQuerySchema vs).toArray 3).getD ByteArray.empty
  } : ActivityQuery)) = .ok m
  dsimp only [activityQuerySchema, vs]
  cases m; congr 1
  exact congr (congr (congrArg ActivityQuery.mk h1) h2) h3

public theorem activities_decodeRequest_encodeRequest {q : Hydra.Agent.Grpc.Activities.Query}
    (hv : Hydra.Agent.Grpc.Activities.validQuery q = true) :
    Hydra.Agent.Grpc.Activities.decodeRequest (Hydra.Agent.Grpc.Activities.encodeRequest q) =
      some q := by
  unfold Hydra.Agent.Grpc.Activities.validQuery at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hscope, hhandle⟩, hev⟩, hsize⟩ := hv
  have hdec := activityQuery_decode_encode _ (Nat.lt_of_le_of_lt hsize (by decide))
  unfold Hydra.Agent.Grpc.Activities.decodeRequest Hydra.Agent.Grpc.Activities.encodeRequest at *
  simp [hdec, hscope, decodeHandle_encodeHandle hhandle, decodeEvidence_encodeEvidence hev,
    show (ActivityQuery.encode _).size ≤ 32768 from hsize,
    Except.toOption, bind, Option.bind, guard, pure]

end Hydra.WorkerRpcLaws.Roundtrip
