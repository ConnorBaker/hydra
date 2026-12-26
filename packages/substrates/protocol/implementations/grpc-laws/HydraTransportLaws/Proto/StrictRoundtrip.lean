module

public import HydraTransport.Proto.Strict
public import Proto.Wire
public import HydraTransportLaws.Proto.WireRoundtrip
public import HydraTransportLaws.Proto.ProtoSchema
public import HydraTransportLaws.Proto.ProtoSchema.MessageIso
import all HydraTransport.Proto.Strict
import all Proto.Wire
import Std.Data.String.ToNat
import all Init.Data.Nat.ToString
import all Init.Data.String.Basic

/-! Round-trip laws for `Hydra.Transport.Proto.Strict` canonical integer and
message-shape decoders over the total definitions in `Proto.Wire` and
`Hydra.Transport.Proto.ProtoSchema`. -/

namespace Hydra.Transport.Proto.WireRoundtrip

open Proto.Wire (encodeBytes encodeString encodeUInt32 encodeVarint)
open Hydra.Transport.Proto.ProtoSchema

/-! ### `Strict.canonicalUInt64` round-trip -/

/-- Any `UInt64` formatted with `toString` round-trips through `Strict.canonicalUInt64`. -/
public theorem canonicalUInt64_toString (n : UInt64) (label : String := "identifier") :
    Strict.canonicalUInt64 (toString n) label = .ok n := by
  have hstr : toString n = n.toNat.repr := rfl
  have hnat : n.toNat.repr.toNat? = some n.toNat := Nat.toNat?_repr n.toNat
  have hcanon : Strict.canonicalNat (toString n) label = .ok n.toNat := by
    unfold Strict.canonicalNat
    rw [hstr, hnat]
    simp only [toString, beq_self_eq_true, ↓reduceIte]
    rfl
  unfold Strict.canonicalUInt64
  rw [hcanon]
  simp only [bind, Except.bind, n.toNat_lt, ↓reduceDIte]
  rw [show UInt64.ofNatLT n.toNat n.toNat_lt = n from UInt64.toNat_inj.mp (UInt64.toNat_ofNatLT)]
  rfl

/-- Decimal rendering of any `UInt64` is non-empty. -/
public theorem toString_uint64_isEmpty (n : UInt64) : (toString n).isEmpty = false := by
  have hpos : 0 < n.toNat.repr.length := Nat.length_repr_pos
  rw [Bool.eq_false_iff]
  intro h
  have hempty : n.toNat.repr = "" := String.isEmpty_iff.mp h
  rw [hempty] at hpos
  simp at hpos

private theorem decimal_utf8ByteSize_eq_length (m : Nat) :
    m.repr.utf8ByteSize = m.repr.length := by
  have hdigit : ∀ k < 10, (Nat.digitChar k).utf8Size = 1 := by
    intro k hk; match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  by_cases hm : m < 10
  · rw [Nat.repr_of_lt hm]; simpa using hdigit m hm
  · rw [Nat.repr_of_ge (Nat.le_of_not_gt hm)]
    simp [hdigit _ (Nat.mod_lt m (by decide)), decimal_utf8ByteSize_eq_length (m / 10)]
termination_by m
decreasing_by
  have : 10 ≤ m := Nat.le_of_not_gt hm
  omega

/-- Decimal rendering of any `UInt64` occupies at most 20 UTF-8 bytes. -/
public theorem toString_uint64_utf8ByteSize_le (n : UInt64) :
    (toString n).toUTF8.size ≤ 20 := by
  have hle : n.toNat ≤ UInt64.size - 1 := Nat.le_sub_one_of_lt n.toNat_lt
  change n.toNat.repr.utf8ByteSize ≤ 20
  rw [decimal_utf8ByteSize_eq_length n.toNat]
  have hlen : n.toNat.repr.length ≤ (UInt64.size - 1).repr.length :=
    (Nat.length_repr_le_iff Nat.length_repr_pos).mpr
      (Nat.lt_of_le_of_lt hle ((Nat.length_repr_le_iff Nat.length_repr_pos).mp (Nat.le_refl _)))
  have hmax : (UInt64.size - 1).repr.length = 20 := by decide
  exact hmax ▸ hlen

/-! ### `Strict.decodeStrict` 5-field instantiations -/

private def req5Schema : ProtoSchema :=
  [⟨1, .text, true⟩, ⟨2, .text, true⟩, ⟨3, .text, true⟩, ⟨4, .bytes, true⟩, ⟨5, .bytes, true⟩]

private def reply5Schema : ProtoSchema :=
  [⟨1, .text, true⟩, ⟨2, .text, true⟩, ⟨3, .text, true⟩, ⟨4, .uint32, true⟩, ⟨5, .bytes, true⟩]

/-- `Strict.decodeStrict` round-trips a 5-field `#[.text, .text, .text, .bytes, .bytes]`
message when all five fields are present and within `maxBytes`. -/
public theorem decodeStrict_req5 (s1 s2 s3 : String) (b4 b5 : ByteArray)
    (maxBytes : Nat) (label : String)
    (hs1 : s1.toUTF8.size < UInt32.size) (hs2 : s2.toUTF8.size < UInt32.size)
    (hs3 : s3.toUTF8.size < UInt32.size) (hb4 : b4.size < UInt32.size)
    (hb5 : b5.size < UInt32.size)
    (hsize : (encodeString ByteArray.empty 1 s1 ++
      encodeString ByteArray.empty 2 s2 ++
      encodeString ByteArray.empty 3 s3 ++
      encodeBytes ByteArray.empty 4 b4 ++
      encodeBytes ByteArray.empty 5 b5).size ≤ maxBytes) :
    Strict.decodeStrict
      (encodeString ByteArray.empty 1 s1 ++
        encodeString ByteArray.empty 2 s2 ++
        encodeString ByteArray.empty 3 s3 ++
        encodeBytes ByteArray.empty 4 b4 ++
        encodeBytes ByteArray.empty 5 b5)
      #[.text, .text, .text, .bytes, .bytes] (· ≤ 3) (some maxBytes) label =
      .ok #[⟨1, .lengthDelimited, s1.toUTF8⟩,
            ⟨2, .lengthDelimited, s2.toUTF8⟩,
            ⟨3, .lengthDelimited, s3.toUTF8⟩,
            ⟨4, .lengthDelimited, b4⟩,
            ⟨5, .lengthDelimited, b5⟩] := by
  let vs : HValues req5Schema := (s1, s2, s3, b4, b5, PUnit.unit)
  have henc : encodeSchema req5Schema vs =
      encodeString ByteArray.empty 1 s1 ++ encodeString ByteArray.empty 2 s2 ++
      encodeString ByteArray.empty 3 s3 ++ encodeBytes ByteArray.empty 4 b4 ++
      encodeBytes ByteArray.empty 5 b5 := by
    simp only [encodeSchema, encodeSchemaAux, req5Schema, vs, encodeField, shouldEmit,
      Bool.true_or, ↓reduceIte, ScalarKind.encodeOne]
    rw [encodeBytes_eq_append _ 5, encodeBytes_eq_append _ 4,
      encodeString_eq_append _ 3, encodeString_eq_append _ 2]
  rw [← henc]
  simpa [req5Schema, vs, rawFields, shouldEmit, ScalarKind.wireType,
    ScalarKind.fieldPayload] using
    decodeStrict_encodeSchema #[.text, .text, .text, .bytes, .bytes] (· ≤ 3) maxBytes label
      req5Schema vs
      ⟨by decide, by decide⟩
      (by
        intro f hf
        simp only [req5Schema, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact ⟨.text, rfl, rfl⟩
        · exact ⟨.text, rfl, rfl⟩
        · exact ⟨.text, rfl, rfl⟩
        · exact ⟨.bytes, rfl, rfl⟩
        · exact ⟨.bytes, rfl, rfl⟩)
      (by simp [req5Schema, vs, AllRequiredEmitted, shouldEmit])
      (by intro idx _ hreq; match idx with
          | 0 => exact ⟨⟨1, .text, true⟩, by simp [req5Schema], rfl⟩
          | 1 => exact ⟨⟨2, .text, true⟩, by simp [req5Schema], rfl⟩
          | 2 => exact ⟨⟨3, .text, true⟩, by simp [req5Schema], rfl⟩
          | 3 => simp at hreq
          | 4 => simp at hreq
          | _ + 5 => simp at hreq)
      ⟨hs1, hs2, hs3, hb4, hb5, trivial⟩
      (by rwa [henc])

/-- `Strict.decodeStrict` round-trips a 5-field `#[.text, .text, .text, .uint32, .bytes]`
message when all five fields are present and within `maxBytes`. -/
public theorem decodeStrict_reply5 (s1 s2 s3 : String) (v4 : UInt32) (b5 : ByteArray)
    (maxBytes : Nat) (label : String)
    (hs1 : s1.toUTF8.size < UInt32.size) (hs2 : s2.toUTF8.size < UInt32.size)
    (hs3 : s3.toUTF8.size < UInt32.size) (hb5 : b5.size < UInt32.size)
    (hsize : (encodeString ByteArray.empty 1 s1 ++
      encodeString ByteArray.empty 2 s2 ++
      encodeString ByteArray.empty 3 s3 ++
      encodeUInt32 ByteArray.empty 4 v4 ++
      encodeBytes ByteArray.empty 5 b5).size ≤ maxBytes) :
    Strict.decodeStrict
      (encodeString ByteArray.empty 1 s1 ++
        encodeString ByteArray.empty 2 s2 ++
        encodeString ByteArray.empty 3 s3 ++
        encodeUInt32 ByteArray.empty 4 v4 ++
        encodeBytes ByteArray.empty 5 b5)
      #[.text, .text, .text, .uint32, .bytes] (· ≤ 4) (some maxBytes) label =
      .ok #[⟨1, .lengthDelimited, s1.toUTF8⟩,
            ⟨2, .lengthDelimited, s2.toUTF8⟩,
            ⟨3, .lengthDelimited, s3.toUTF8⟩,
            ⟨4, .varint, encodeVarint ByteArray.empty v4.toUInt64⟩,
            ⟨5, .lengthDelimited, b5⟩] := by
  let vs : HValues reply5Schema := (s1, s2, s3, v4, b5, PUnit.unit)
  have henc : encodeSchema reply5Schema vs =
      encodeString ByteArray.empty 1 s1 ++ encodeString ByteArray.empty 2 s2 ++
      encodeString ByteArray.empty 3 s3 ++ encodeUInt32 ByteArray.empty 4 v4 ++
      encodeBytes ByteArray.empty 5 b5 := by
    simp only [encodeSchema, encodeSchemaAux, reply5Schema, vs, encodeField, shouldEmit,
      Bool.true_or, ↓reduceIte, ScalarKind.encodeOne]
    rw [encodeBytes_eq_append _ 5, encodeUInt32_eq_append _ 4,
      encodeString_eq_append _ 3, encodeString_eq_append _ 2]
  rw [← henc]
  simpa [reply5Schema, vs, rawFields, shouldEmit, ScalarKind.wireType,
    ScalarKind.fieldPayload] using
    decodeStrict_encodeSchema #[.text, .text, .text, .uint32, .bytes] (· ≤ 4) maxBytes label
      reply5Schema vs
      ⟨by decide, by decide⟩
      (by
        intro f hf
        simp only [reply5Schema, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact ⟨.text, rfl, rfl⟩
        · exact ⟨.text, rfl, rfl⟩
        · exact ⟨.text, rfl, rfl⟩
        · exact ⟨.uint32, rfl, rfl⟩
        · exact ⟨.bytes, rfl, rfl⟩)
      (by simp [reply5Schema, vs, AllRequiredEmitted, shouldEmit])
      (by intro idx _ hreq; match idx with
          | 0 => exact ⟨⟨1, .text, true⟩, by simp [reply5Schema], rfl⟩
          | 1 => exact ⟨⟨2, .text, true⟩, by simp [reply5Schema], rfl⟩
          | 2 => exact ⟨⟨3, .text, true⟩, by simp [reply5Schema], rfl⟩
          | 3 => exact ⟨⟨4, .uint32, true⟩, by simp [reply5Schema], rfl⟩
          | 4 => simp at hreq
          | _ + 5 => simp at hreq)
      ⟨hs1, hs2, hs3, trivial, hb5, trivial⟩
      (by rwa [henc])

end Hydra.Transport.Proto.WireRoundtrip
