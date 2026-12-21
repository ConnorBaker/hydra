module

public import HydraTransport.Proto.Strict
public import HydraTransport.Proto.Canonical
public import Proto.Wire
public import HydraTransportLaws.Grpc.Gzip
import all HydraTransport.Proto.Strict
import all HydraTransport.Proto.Canonical
import all Proto.Wire
import all HydraTransport.Grpc.Varint
import all Init.Data.Nat.ToString

/-! Generic varint, field-encoding, decimal byte-size, and canonical inversion laws. -/

namespace Hydra.Transport.Proto.Size

open Proto.Wire (WireType encodeBytes encodeKey encodeString encodeUInt32 encodeVarint)

/-- Encoding a varint strictly increases the accumulator byte size. -/
public theorem varint_grows (acc : ByteArray) (n : UInt64) :
    acc.size < (encodeVarint acc n).size := by
  fun_induction encodeVarint <;> simp_all only [ByteArray.size_push] <;> omega

/-- `encodeVarint` is monotone in both the accumulator size and the numeric value. -/
public theorem varint_mono {a b : ByteArray} {x y : UInt64}
    (h : a.size ≤ b.size) (le : x.toNat ≤ y.toNat) :
    (encodeVarint a x).size ≤ (encodeVarint b y).size := by
  by_cases hx : x < 0x80
  · rw [encodeVarint, dite_eq_left hx, ByteArray.size_push]
    exact Nat.le_trans (Nat.add_le_add_right h 1) (varint_grows b y)
  · have hy : ¬ y < 0x80 := fun less =>
      hx (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt le (UInt64.lt_iff_toNat_lt.mp less)))
    have ha : encodeVarint a x = encodeVarint (a.push ((x.toUInt8 &&& 0x7f) ||| 0x80)) (x >>> 7) := by
      rw [encodeVarint, dite_eq_right hx]
    have hb : encodeVarint b y = encodeVarint (b.push ((y.toUInt8 &&& 0x7f) ||| 0x80)) (y >>> 7) := by
      rw [encodeVarint, dite_eq_right hy]
    rw [ha, hb]
    have h128 : 128 ≤ x.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hx)
    have hs : (x >>> 7).toNat < x.toNat := by
      simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide : 0 < 128) h128) (by decide)
    apply varint_mono (by simpa [ByteArray.size_push] using h)
    simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right le
termination_by x.toNat

/-- Appending a varint adds the standalone encoding size to the accumulator size. -/
public theorem encodeVarint_size (acc : ByteArray) (v : UInt64) :
    (encodeVarint acc v).size = acc.size + (encodeVarint ByteArray.empty v).size := by
  simpa [Hydra.Transport.Grpc.Varint.digits] using
    congrArg List.length (Hydra.Transport.Grpc.Varint.encoded acc v)

/-- Appending a protobuf field key adds its standalone key size. -/
public theorem encodeKey_size (acc : ByteArray) (field : Nat) (wt : WireType) :
    (encodeKey acc field wt).size = acc.size + (encodeKey ByteArray.empty field wt).size :=
  encodeVarint_size acc _

/-- Appending a length-delimited `ByteArray` field adds its key, varint length,
and payload size to the accumulator. -/
public theorem encodeBytes_size (acc : ByteArray) (field : Nat) (bytes : ByteArray) :
    (encodeBytes acc field bytes).size =
      acc.size + (encodeVarint (encodeKey ByteArray.empty field .lengthDelimited)
        bytes.size.toUInt64).size + bytes.size := by
  simp only [encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append,
    encodeVarint_size (encodeKey acc field .lengthDelimited),
    encodeKey_size acc field .lengthDelimited,
    encodeVarint_size (encodeKey ByteArray.empty field .lengthDelimited)]
  omega

/-- Appending a length-delimited `ByteArray` field adds the standalone field size. -/
public theorem encodeBytes_append_size (acc : ByteArray) (field : Nat) (bytes : ByteArray) :
    (encodeBytes acc field bytes).size = acc.size + (encodeBytes ByteArray.empty field bytes).size := by
  rw [encodeBytes_size acc field bytes, encodeBytes_size ByteArray.empty field bytes]
  simp [Nat.add_assoc]

/-- Appending a UTF-8 `String` field adds the standalone field size. -/
public theorem encodeString_size (acc : ByteArray) (field : Nat) (s : String) :
    (encodeString acc field s).size = acc.size + (encodeString ByteArray.empty field s).size := by
  simpa [encodeString, encodeBytes] using encodeBytes_append_size acc field s.toUTF8

/-- A single-byte `encodeUInt32` value (`n < 128`) appears as the final byte
of the encoded buffer. -/
public theorem encodeUInt32_back? (acc : ByteArray) (field : Nat) (n : UInt32)
    (small : n.toUInt64 < 128) :
    (encodeUInt32 acc field n).data.back? = some n.toUInt64.toUInt8 := by
  simp [encodeUInt32, encodeVarint, small]

private theorem digitChar_utf8Size (n : Nat) (h : n < 10) : n.digitChar.utf8Size = 1 := by
  match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | _ + 10 => omega

/-- Every ASCII digit in `Nat.repr` occupies one UTF-8 byte. -/
public theorem decimal_bytes (n : Nat) : n.repr.utf8ByteSize = n.repr.length := by
  by_cases small : n < 10
  · rw [Nat.repr_of_lt small]; simpa using digitChar_utf8Size n small
  · rw [Nat.repr_of_ge (Nat.le_of_not_gt small)]
    have one : (n % 10).digitChar.utf8Size = 1 := digitChar_utf8Size _ (Nat.mod_lt n (by decide))
    simp [one, decimal_bytes (n / 10)]
termination_by n
decreasing_by omega

/-- Decimal string UTF-8 byte size is monotone for natural numbers. -/
public theorem decimal_bytes_mono {x y : Nat} (le : x ≤ y) :
    x.repr.toUTF8.size ≤ y.repr.toUTF8.size := by
  change x.repr.utf8ByteSize ≤ y.repr.utf8ByteSize
  rw [decimal_bytes, decimal_bytes, Nat.length_repr_le_iff Nat.length_repr_pos]
  exact Nat.lt_of_le_of_lt le ((Nat.length_repr_le_iff Nat.length_repr_pos).mp (Nat.le_refl _))

end Hydra.Transport.Proto.Size

namespace Hydra.Transport.Proto.Strict

/-- `decodeCanonical` succeeds exactly when `decode` succeeds and canonical
re-encoding reproduces `bytes` byte-for-byte. -/
public theorem decodeCanonical_iff {α : Type}
    {decode : ByteArray → Except String α} {encode : α → ByteArray}
    {bytes : ByteArray} {message : String} {value : α} :
    decodeCanonical decode encode bytes message = .ok value ↔
      decode bytes = .ok value ∧ encode value = bytes := by
  unfold decodeCanonical
  cases decode bytes with
  | error => simp [bind, Except.bind]
  | ok wire =>
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, beq_iff_eq]
    split
    · rename_i heq; simp only [Except.ok.injEq]; exact ⟨by rintro rfl; exact ⟨rfl, heq⟩, by rintro ⟨rfl, _⟩; rfl⟩
    · rename_i hne; simp only [reduceCtorEq, false_iff, not_and]; intro hok; cases hok; exact hne

/-- A successful `decodeCanonical` yields the underlying `decode` result. -/
public theorem decodeCanonical_ok {α : Type}
    {decode : ByteArray → Except String α} {encode : α → ByteArray}
    {bytes : ByteArray} {message : String} {value : α}
    (h : decodeCanonical decode encode bytes message = .ok value) :
    decode bytes = .ok value :=
  (decodeCanonical_iff.mp h).1

/-- A successful `decodeCanonical` guarantees `encode value = bytes`. -/
public theorem decodeCanonical_exact {α : Type}
    {decode : ByteArray → Except String α} {encode : α → ByteArray}
    {bytes : ByteArray} {message : String} {value : α}
    (h : decodeCanonical decode encode bytes message = .ok value) :
    encode value = bytes :=
  (decodeCanonical_iff.mp h).2

/-- A successful `canonicalNat` parse preserves the decimal text as `toString value`. -/
public theorem canonicalNat_eq {text label : String} {value : Nat}
    (h : canonicalNat text label = .ok value) :
    toString value = text := by
  unfold canonicalNat at h
  cases hnat : text.toNat? with
  | none => simp [hnat] at h
  | some n =>
    rw [hnat] at h; dsimp only at h; split at h
    · cases h; exact beq_iff_eq.mp ‹_›
    · cases h

/-- Equal `Nat` values decoded via `canonicalNat` come from identical decimal strings. -/
public theorem canonicalNat_injective {text₁ text₂ label₁ label₂ : String} {value : Nat}
    (h₁ : canonicalNat text₁ label₁ = .ok value)
    (h₂ : canonicalNat text₂ label₂ = .ok value) :
    text₁ = text₂ :=
  (canonicalNat_eq h₁).symm.trans (canonicalNat_eq h₂)

/-- A successful `canonicalUInt64` parse preserves the decimal text as `toString value`. -/
public theorem canonicalUInt64_eq {text label : String} {value : UInt64}
    (h : canonicalUInt64 text label = .ok value) :
    toString value = text := by
  unfold canonicalUInt64 at h
  cases hnat : canonicalNat text label with
  | error => simp [hnat, bind, Except.bind] at h
  | ok n =>
    simp only [hnat, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h; rename_i fits; change toString (UInt64.ofNatLT n fits).toNat = text
      rw [UInt64.toNat_ofNatLT]; exact canonicalNat_eq hnat
    · cases h

/-- Equal `UInt64` values decoded via `canonicalUInt64` come from identical decimal strings. -/
public theorem canonicalUInt64_injective {text₁ text₂ label₁ label₂ : String} {value : UInt64}
    (h₁ : canonicalUInt64 text₁ label₁ = .ok value)
    (h₂ : canonicalUInt64 text₂ label₂ = .ok value) :
    text₁ = text₂ :=
  (canonicalUInt64_eq h₁).symm.trans (canonicalUInt64_eq h₂)

end Hydra.Transport.Proto.Strict

namespace Hydra.Transport.Proto

/-- `CanonicalCodec.decodeCanonical` succeeds exactly when `codec.decode` succeeds
and `codec.encode value = bytes`. -/
public theorem CanonicalCodec.decodeCanonical_iff {α : Type} {codec : CanonicalCodec α}
    {bytes : ByteArray} {value : α} :
    codec.decodeCanonical bytes = .ok value ↔
      codec.decode bytes = .ok value ∧ codec.encode value = bytes :=
  Strict.decodeCanonical_iff

/-- A successful `CanonicalCodec.decodeCanonical` yields the underlying `codec.decode` result. -/
public theorem CanonicalCodec.decodeCanonical_ok {α : Type} {codec : CanonicalCodec α}
    {bytes : ByteArray} {value : α}
    (h : codec.decodeCanonical bytes = .ok value) :
    codec.decode bytes = .ok value :=
  Strict.decodeCanonical_ok h

/-- A successful `CanonicalCodec.decodeCanonical` guarantees `codec.encode value = bytes`. -/
public theorem CanonicalCodec.decodeCanonical_exact {α : Type} {codec : CanonicalCodec α}
    {bytes : ByteArray} {value : α}
    (h : codec.decodeCanonical bytes = .ok value) :
    codec.encode value = bytes :=
  Strict.decodeCanonical_exact h

end Hydra.Transport.Proto
