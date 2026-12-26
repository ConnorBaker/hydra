module

public import HydraTransportLaws.Proto.ProtoSchema
import all HydraTransportLaws.Proto.ProtoSchema
import all Init.Data.String.Basic

/-! Size bounds and universal `MessageIso` round-trip combinators for
`Hydra.Transport.Proto.ProtoSchema`. -/

namespace Hydra.Transport.Proto.ProtoSchema

open Proto.Wire (encodeBytes encodeKey encodeString encodeVarint)
open Hydra.Transport.Proto.WireRoundtrip

/-! ### Size bounds & universal `MessageIso` round-trip combinators -/

public theorem encodeBytes_payload_le (num : Nat) (b : ByteArray) :
    b.size ≤ (encodeBytes ByteArray.empty num b).size := by
  simp only [encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append]
  omega

public theorem encodeString_payload_le (num : Nat) (s : String) :
    s.toUTF8.size ≤ (encodeString ByteArray.empty num s).size :=
  encodeBytes_payload_le num s.toUTF8

public theorem encodeBytes_pos (num : Nat) (b : ByteArray) :
    0 < (encodeBytes ByteArray.empty num b).size := by
  have hg := varint_grows (encodeKey ByteArray.empty num .lengthDelimited) b.size.toUInt64
  simp only [encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append]
  omega

public theorem encodeField_size_le_of_emit (f : FieldSpec) (v : f.kind.TypeOf)
    (he : shouldEmit f v = true) :
    match f.kind, v with
    | .text, t => t.toUTF8.size ≤ (encodeField ByteArray.empty f v).size
    | .bytes, b => b.size ≤ (encodeField ByteArray.empty f v).size
    | .nonEmptyMessage, b => b.size ≤ (encodeField ByteArray.empty f v).size
    | .uint32, _ => True
    | .uint64, _ => True
    | .bool, _ => True := by
  rcases f with ⟨num, kind, emitDefault⟩
  unfold encodeField
  rw [ite_eq_left he]
  cases kind with
  | text => exact encodeString_payload_le num v
  | bytes => exact encodeBytes_payload_le num v
  | nonEmptyMessage => exact encodeBytes_payload_le num v
  | uint32 => trivial
  | uint64 => trivial
  | bool => trivial

public theorem encodeField_default_size (f : FieldSpec) (v : f.kind.TypeOf)
    (he : shouldEmit f v = false) :
    match f.kind, v with
    | .text, t => t.toUTF8.size = 0
    | .bytes, b => b.size = 0
    | .nonEmptyMessage, b => b.size = 0
    | .uint32, _ => True
    | .uint64, _ => True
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
  | uint64 => trivial
  | bool => trivial

public theorem encodeField_size_mono (acc : ByteArray) (f : FieldSpec) (v : f.kind.TypeOf) :
    acc.size ≤ (encodeField acc f v).size := by
  rw [encodeField_eq_append, ByteArray.size_append]; omega

public theorem encodeSchema_head_le (f : FieldSpec) (fs : ProtoSchema)
    (v : f.kind.TypeOf) (vs : HValues fs) :
    (encodeField ByteArray.empty f v).size ≤ (encodeSchema (f :: fs) (v, vs)).size := by
  rw [encodeSchema_cons, ByteArray.size_append]; omega

public theorem encodeSchema_tail_le (f : FieldSpec) (fs : ProtoSchema)
    (v : f.kind.TypeOf) (vs : HValues fs) :
    (encodeSchema fs vs).size ≤ (encodeSchema (f :: fs) (v, vs)).size := by
  rw [encodeSchema_cons, ByteArray.size_append]; omega

public theorem fits64_all (s : ProtoSchema) (vs : HValues s)
    (hsz : (encodeSchema s vs).size < UInt64.size) : Fits64Schema s vs := by
  induction s with
  | nil => trivial
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    refine ⟨?_, ih vs (Nat.lt_of_le_of_lt (encodeSchema_tail_le f fs v vs) hsz)⟩
    have hle := encodeSchema_head_le f fs v vs
    cases he : shouldEmit f v with
    | false =>
      have hz := encodeField_default_size f v he
      rcases f with ⟨num, kind, ed⟩
      cases kind with
      | text | bytes | nonEmptyMessage => dsimp only [Fits64Field]; omega
      | uint32 | uint64 | bool => trivial
    | true =>
      have hp := encodeField_size_le_of_emit f v he
      rcases f with ⟨num, kind, ed⟩
      cases kind with
      | text | bytes | nonEmptyMessage => dsimp only [Fits64Field]; omega
      | uint32 | uint64 | bool => trivial

public theorem fitsStrictField_of_le (f : FieldSpec) (v : f.kind.TypeOf) (bound : Nat)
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
    | text | bytes => dsimp only [FitsStrictField]; omega
    | nonEmptyMessage => exact ⟨fun h => absurd (he.symm.trans h) Bool.false_ne_true, by omega⟩
    | uint32 | uint64 | bool => trivial
  | true =>
    have hle := encodeField_size_le_of_emit f v he
    rcases f with ⟨num, kind, ed⟩
    cases kind with
    | text | bytes => dsimp only [FitsStrictField]; omega
    | nonEmptyMessage => exact ⟨fun _ => hne he, by omega⟩
    | uint32 | uint64 | bool => trivial

public theorem fitsStrict_cons_of_le {f : FieldSpec} {fs : ProtoSchema}
    {v : f.kind.TypeOf} {vs : HValues fs} {bound : Nat}
    (hb : bound < UInt32.size) (hsz : (encodeSchema (f :: fs) (v, vs)).size ≤ bound)
    (hne : match f.kind, v with
      | .nonEmptyMessage, b => shouldEmit f v = true → 0 < b.size
      | _, _ => True)
    (hrest : FitsStrictSchema fs vs) :
    FitsStrictSchema (f :: fs) (v, vs) :=
  ⟨fitsStrictField_of_le f v bound hb (Nat.le_trans (encodeSchema_head_le f fs v vs) hsz) hne, hrest⟩

/-- Every payload in a schema bounded by `bound < UInt32.size` fits `UInt32`
(for schemas without `nonEmptyMessage`, or when all emitted `nonEmptyMessage` fields
are non-empty). -/
public theorem fitsStrict_all_of_le (s : ProtoSchema) (vs : HValues s) (bound : Nat)
    (hb : bound < UInt32.size) (hsz : (encodeSchema s vs).size ≤ bound)
    (hne : ∀ f ∈ s, f.kind ≠ .nonEmptyMessage) :
    FitsStrictSchema s vs := by
  induction s with
  | nil => trivial
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    refine fitsStrict_cons_of_le hb hsz ?_
      (ih vs (Nat.le_trans (encodeSchema_tail_le f fs v vs) hsz)
        (fun g hg => hne g (List.mem_cons_of_mem f hg)))
    rcases f with ⟨num, kind, ed⟩
    cases kind with
    | nonEmptyMessage => exact absurd rfl (hne _ (List.mem_cons_self ..))
    | text | bytes | uint32 | uint64 | bool => trivial

public theorem shouldEmit_text {num : Nat} {s : String} (h : s.isEmpty = false) :
    shouldEmit ⟨num, .text, false⟩ s = true := by
  simp [shouldEmit, ScalarKind.isDefault, h]

public theorem shouldEmit_bytes {num : Nat} {b : ByteArray} (h : b.isEmpty = false) :
    shouldEmit ⟨num, .bytes, false⟩ b = true := by
  simp [shouldEmit, ScalarKind.isDefault, h]

public theorem shouldEmit_nonEmpty {num : Nat} {b : ByteArray} (h : b.isEmpty = false) :
    shouldEmit ⟨num, .nonEmptyMessage, false⟩ b = true := by
  simp [shouldEmit, ScalarKind.isDefault, h]

public theorem shouldEmit_uint32 {num : Nat} {v : UInt32} (h : v ≠ 0) :
    shouldEmit ⟨num, .uint32, false⟩ v = true := by
  simp [shouldEmit, ScalarKind.isDefault, h]

public theorem bytearray_isEmpty_false_of_pos {b : ByteArray} (h : 0 < b.size) :
    b.isEmpty = false := by
  rw [Bool.eq_false_iff]; intro he
  have : b.size = 0 := by simpa [ByteArray.isEmpty] using he
  omega

public theorem size_pos_of_isEmpty_false {b : ByteArray} (h : b.isEmpty = false) :
    0 < b.size := by
  cases hb : b.size with
  | zero => simp [ByteArray.isEmpty, hb] at h
  | succ n => omega

/-- Universal round-trip law for any `MessageIso` whose `ofValues` inverts `toValues`. -/
public theorem MessageIso.decode_encode {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (m : α)
    (hlaw : ∀ x, iso.ofValues (iso.toValues x) = x)
    (hv : ValidFieldNums s)
    (hsize : (iso.encode m).size < UInt64.size) :
    iso.decode (iso.encode m) = .ok m := by
  unfold MessageIso.encode at hsize ⊢
  unfold MessageIso.decode
  rw [decodeFields_encodeSchema s (iso.toValues m) hv.1 (fits64_all s (iso.toValues m) hsize)]
  simp only [bind, Except.bind, pure, Except.pure,
    projectSchema_rawFields s (iso.toValues m) hv.2, hlaw m]

/-- Universal strict validation law for any `MessageIso`. -/
public theorem MessageIso.decodeStrict_encode {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (m : α)
    (fieldsSpec : Array Strict.FieldKind) (required : Nat → Bool)
    (maxBytes : Nat) (label : String)
    (hv : ValidFieldNums s)
    (hspec : StrictSpecOk fieldsSpec s)
    (hreq : AllRequiredEmitted required s (iso.toValues m))
    (hreqCov : ∀ idx < fieldsSpec.size, required (idx + 1) = true → ∃ f ∈ s, f.num = idx + 1)
    (hfits : FitsStrictSchema s (iso.toValues m))
    (hsize : (iso.encode m).size ≤ maxBytes) :
    Strict.decodeStrict (iso.encode m) fieldsSpec required (some maxBytes) label =
      .ok (rawFields s (iso.toValues m)).toArray :=
  decodeStrict_encodeSchema fieldsSpec required maxBytes label s (iso.toValues m)
    hv hspec hreq hreqCov hfits hsize

/-- Universal round-trip law for any derived `ProtoMessage`. -/
public theorem ProtoMessage.decode_encode {α : Type} [ProtoMessage α] (m : α)
    (hv : ValidFieldNums (ProtoMessage.schema (α := α)))
    (hsize : (ProtoMessage.encode m).size < UInt64.size) :
    ProtoMessage.decode (ProtoMessage.encode m) = .ok m :=
  MessageIso.decode_encode (ProtoMessage.iso (α := α)) m
    (ProtoMessage.left_inv (α := α)) hv hsize

/-- Universal prefix-required check for any `MessageIso`. -/
public theorem MessageIso.checkPrefixRequired_encode {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (m : α) (requiredCount : Nat)
    (fieldsSpec : Array Strict.FieldKind) (maxBytes : Nat) (label : String)
    (hv : ValidFieldNums s)
    (hspec : StrictSpecOk fieldsSpec s)
    (hreq : AllRequiredEmitted (· ≤ requiredCount) s (iso.toValues m))
    (hreqCov : ∀ idx < fieldsSpec.size, decide (idx + 1 ≤ requiredCount) = true → ∃ f ∈ s, f.num = idx + 1)
    (hfits : FitsStrictSchema s (iso.toValues m))
    (hsize : (iso.encode m).size ≤ maxBytes) :
    Strict.checkPrefixRequired (iso.encode m) requiredCount fieldsSpec (some maxBytes) label = .ok () := by
  unfold Strict.checkPrefixRequired
  rw [iso.decodeStrict_encode m fieldsSpec (· ≤ requiredCount) maxBytes label hv hspec hreq hreqCov hfits hsize]
  rfl

end Hydra.Transport.Proto.ProtoSchema
