module

public import Proto.Wire
public import HydraTransportLaws.Grpc.Varint
import all Proto.Wire
import all HydraTransport.Grpc.Varint
import all Init.Data.Nat.ToString

/-! Generic varint, field-encoding, and decimal byte-size monotonicity laws
over `Proto.Wire`. -/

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
  · have ha : (encodeVarint a x).size = a.size + 1 := by
      rw [encodeVarint, dite_eq_left hx, ByteArray.size_push]
    rw [ha]
    exact Nat.le_trans (Nat.add_le_add_right h 1) (varint_grows b y)
  · have hy : ¬ y < 0x80 := fun less =>
      hx (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt le (UInt64.lt_iff_toNat_lt.mp less)))
    have ha : encodeVarint a x = encodeVarint (a.push ((x.toUInt8 &&& 0x7f) ||| 0x80)) (x >>> 7) := by
      rw [encodeVarint, dite_eq_right hx]
    have hb : encodeVarint b y = encodeVarint (b.push ((y.toUInt8 &&& 0x7f) ||| 0x80)) (y >>> 7) := by
      rw [encodeVarint, dite_eq_right hy]
    rw [ha, hb]
    have hge : (0x80 : UInt64) ≤ x := UInt64.not_lt.mp hx
    have h128 : 128 ≤ x.toNat := UInt64.le_iff_toNat_le.mp hge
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
  have eq := congrArg List.length (Hydra.Transport.Grpc.Varint.encoded acc v)
  simpa [Hydra.Transport.Grpc.Varint.digits] using eq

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
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega

/-- Every ASCII digit in `Nat.repr` occupies one UTF-8 byte. -/
public theorem decimal_bytes (n : Nat) : n.repr.utf8ByteSize = n.repr.length := by
  by_cases small : n < 10
  · rw [Nat.repr_of_lt small]
    simpa using digitChar_utf8Size n small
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
