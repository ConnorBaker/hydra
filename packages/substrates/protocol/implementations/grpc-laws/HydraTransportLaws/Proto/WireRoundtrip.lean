module

public import HydraTransport.Proto.Strict
public import Proto.Wire
import all HydraTransport.Proto.Strict
import all Proto.Wire
import Std.Data.String.ToNat
import all Init.Data.Nat.ToString
import all Init.Data.String.Basic

/-! Round-trip laws for `Proto.Wire` and `Hydra.Transport.Proto.Strict` decoders
over the total recursive definitions in `Proto.Wire`. -/

namespace Hydra.Transport.Proto.WireRoundtrip

open Proto.Wire (Field WireType decodeFields decodeFieldsAux decodeVarint decodeVarintGo
  encodeBytes encodeKey encodeString encodeUInt32 encodeVarint fieldBytes? fieldString? fieldUInt32?)

/-! ### `ByteArray` and `Bytes.Slice` helpers -/

private theorem varint_grows (acc : ByteArray) (n : UInt64) :
    acc.size < (encodeVarint acc n).size := by
  fun_induction encodeVarint <;> simp_all only [ByteArray.size_push] <;> omega

private theorem encodeVarint_eq_append_aux (v : UInt64) :
    ∃ bs : List UInt8, ∀ acc : ByteArray, (encodeVarint acc v).data.toList = acc.data.toList ++ bs := by
  fun_induction encodeVarint ByteArray.empty v
  · rename_i _ n small
    exact ⟨[n.toUInt8], fun a => by rw [encodeVarint, dite_eq_left small]; simp⟩
  · rename_i _ n _ large ih
    obtain ⟨bs, eq⟩ := ih
    exact ⟨((n.toUInt8 &&& 0x7f) ||| 0x80) :: bs, fun a => by
      rw [encodeVarint, dite_eq_right large, eq]; simp⟩

/-- `encodeVarint` appends the standalone encoding of `v` to `acc`. -/
public theorem encodeVarint_eq_append (acc : ByteArray) (v : UInt64) :
    encodeVarint acc v = acc ++ encodeVarint ByteArray.empty v := by
  obtain ⟨bs, eq⟩ := encodeVarint_eq_append_aux v
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [eq acc, ByteArray.data_append, Array.toList_append, eq ByteArray.empty]
  simp

/-- Appending a varint increases size by the standalone encoding length. -/
public theorem encodeVarint_size (acc : ByteArray) (v : UInt64) :
    (encodeVarint acc v).size = acc.size + (encodeVarint ByteArray.empty v).size := by
  rw [encodeVarint_eq_append, ByteArray.size_append]

/-- Every `UInt64` varint fits in at most `n` bytes when `v.toNat < 128 ^ n` (`0 < n`). -/
public theorem encodeVarint_empty_size_le_of_lt (fuel : Nat) (v : UInt64)
    (fits : v.toNat < 128 ^ fuel) (pos : 0 < fuel) :
    (encodeVarint ByteArray.empty v).size ≤ fuel := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    by_cases small : v < 0x80
    · rw [encodeVarint, dite_eq_left small]
      simp
    · rw [encodeVarint, dite_eq_right small, encodeVarint_size]
      have hdiv : (v >>> 7).toNat = v.toNat / 128 := by
        simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hfits' : (v >>> 7).toNat < 128 ^ fuel := by
        rw [Nat.pow_succ] at fits
        exact hdiv ▸ (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr fits
      have hpos' : 0 < fuel := by
        cases fuel with
        | zero => simp at fits; exact absurd (UInt64.lt_iff_toNat_lt.mpr fits) small
        | succ => omega
      have hstep := ih (v >>> 7) hfits' hpos'
      simp only [ByteArray.size_push, ByteArray.size_empty]
      omega

/-- Every `UInt64` varint encodes to at most 10 bytes. -/
public theorem encodeVarint_empty_size_le (v : UInt64) :
    (encodeVarint ByteArray.empty v).size ≤ 10 :=
  encodeVarint_empty_size_le_of_lt 10 v (Nat.lt_trans v.toNat_lt (by decide)) (by decide)

/-- Every `UInt32` varint encodes to at most 5 bytes. -/
public theorem encodeVarint_uint32_size_le (v : Nat) (hv : v < UInt32.size) :
    (encodeVarint ByteArray.empty v.toUInt64).size ≤ 5 := by
  apply encodeVarint_empty_size_le_of_lt 5 v.toUInt64 _ (by decide)
  have hto : v.toUInt64.toNat = v := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))]
  rw [hto]
  exact Nat.lt_trans hv (by decide)

public theorem encodeKey_eq_append (acc : ByteArray) (field : Nat) (wt : WireType) :
    encodeKey acc field wt = acc ++ encodeKey ByteArray.empty field wt :=
  encodeVarint_eq_append acc _

public theorem encodeBytes_eq_append (acc : ByteArray) (field : Nat) (b : ByteArray) :
    encodeBytes acc field b = acc ++ encodeBytes ByteArray.empty field b := by
  let k := encodeKey ByteArray.empty field .lengthDelimited
  let l := encodeVarint ByteArray.empty b.size.toUInt64
  have hk : encodeKey acc field .lengthDelimited = acc ++ k := encodeKey_eq_append acc field .lengthDelimited
  calc
    encodeBytes acc field b
      = encodeVarint (encodeKey acc field .lengthDelimited) b.size.toUInt64 ++ b := rfl
    _ = (acc ++ k) ++ l ++ b := by rw [hk, encodeVarint_eq_append]
    _ = acc ++ (k ++ l ++ b) := by simp only [ByteArray.append_assoc]
    _ = acc ++ (encodeVarint k b.size.toUInt64 ++ b) := by rw [← encodeVarint_eq_append k b.size.toUInt64]
    _ = acc ++ encodeBytes ByteArray.empty field b := rfl

public theorem encodeString_eq_append (acc : ByteArray) (field : Nat) (s : String) :
    encodeString acc field s = acc ++ encodeString ByteArray.empty field s := by
  unfold encodeString
  exact encodeBytes_eq_append acc field s.toUTF8

public theorem encodeUInt32_eq_append (acc : ByteArray) (field : Nat) (v : UInt32) :
    encodeUInt32 acc field v = acc ++ encodeUInt32 ByteArray.empty field v := by
  let k := encodeKey ByteArray.empty field .varint
  let val := encodeVarint ByteArray.empty v.toUInt64
  have hk : encodeKey acc field .varint = acc ++ k := encodeKey_eq_append acc field .varint
  calc
    encodeUInt32 acc field v
      = encodeVarint (encodeKey acc field .varint) v.toUInt64 := rfl
    _ = (acc ++ k) ++ val := by rw [hk, encodeVarint_eq_append]
    _ = acc ++ (k ++ val) := by simp only [ByteArray.append_assoc]
    _ = acc ++ encodeVarint k v.toUInt64 := by rw [← encodeVarint_eq_append k v.toUInt64]
    _ = acc ++ encodeUInt32 ByteArray.empty field v := rfl

public theorem encodeBytes_size (acc : ByteArray) (field : Nat) (b : ByteArray) :
    (encodeBytes acc field b).size =
      acc.size + (encodeKey ByteArray.empty field .lengthDelimited).size +
      (encodeVarint ByteArray.empty b.size.toUInt64).size + b.size := by
  unfold encodeBytes Bytes.Pool.pushBytes
  rw [ByteArray.size_append, encodeVarint_size, encodeKey_eq_append, ByteArray.size_append]

public theorem encodeString_size (acc : ByteArray) (field : Nat) (s : String) :
    (encodeString acc field s).size =
      acc.size + (encodeKey ByteArray.empty field .lengthDelimited).size +
      (encodeVarint ByteArray.empty s.toUTF8.size.toUInt64).size + s.toUTF8.size :=
  encodeBytes_size acc field s.toUTF8

public theorem encodeUInt32_size (acc : ByteArray) (field : Nat) (v : UInt32) :
    (encodeUInt32 acc field v).size =
      acc.size + (encodeKey ByteArray.empty field .varint).size +
      (encodeVarint ByteArray.empty v.toUInt64).size := by
  unfold encodeUInt32
  rw [encodeVarint_size, encodeKey_eq_append, ByteArray.size_append]

private theorem slice_get?_mid (pre : ByteArray) (b : UInt8) (post : ByteArray) :
    (Bytes.Slice.ofByteArray (pre.push b ++ post)).get? pre.size = some b := by
  simp only [Bytes.Slice.get?, Bytes.Slice.ofByteArray, Bytes.Slice.size, Nat.sub_zero, Nat.zero_add]
  have hlt : pre.size < (pre.push b ++ post).size := by
    rw [ByteArray.size_append, ByteArray.size_push]; omega
  rw [dite_eq_left hlt]
  congr 1
  change (pre.push b ++ post).data[pre.size]! = b
  rw [getElem!_pos (pre.push b ++ post).data pre.size hlt]
  change (pre.push b ++ post)[pre.size] = b
  rw [ByteArray.getElem_append_left (by rw [ByteArray.size_push]; omega)]
  change (pre.data.push b)[pre.size] = b
  exact Array.getElem_push_eq (xs := pre.data) (x := b)

private theorem extract_mid (pre mid post : ByteArray) :
    (pre ++ mid ++ post).extract pre.size (pre.size + mid.size) = mid := by
  calc
    (pre ++ mid ++ post).extract pre.size (pre.size + mid.size)
      = (pre ++ (mid ++ post)).extract (pre.size + 0) (pre.size + mid.size) := by
          rw [ByteArray.append_assoc, Nat.add_zero]
    _ = (mid ++ post).extract 0 mid.size := ByteArray.extract_append_size_add
    _ = mid := ByteArray.extract_append_eq_left rfl

private theorem slice_sub_mid (pre mid post : ByteArray) :
    ((Bytes.Slice.ofByteArray (pre ++ mid ++ post)).sub pre.size mid.size).toByteArray = mid := by
  unfold Bytes.Slice.sub Bytes.Slice.ofByteArray Bytes.Slice.toByteArray
  dsimp only
  have hsz : (pre ++ mid ++ post).size = pre.size + mid.size + post.size := by
    simp [ByteArray.size_append]
  have hmin : min (pre ++ mid ++ post).size (pre.size + mid.size) = pre.size + mid.size := by
    omega
  simp only [Nat.zero_add, hmin]
  split
  · rename_i hge
    have h0 : mid.size = 0 := by omega
    have hme : mid = ByteArray.empty := ByteArray.ext (Array.eq_empty_of_size_eq_zero h0)
    subst hme
    change (pre ++ ByteArray.empty ++ post).extract _ _ = ByteArray.empty
    exact ByteArray.ext (Array.eq_empty_of_size_eq_zero (by simp))
  · have h := extract_mid pre mid post
    simpa [Nat.zero_add] using h

private theorem slice_size_ofByteArray (b : ByteArray) :
    (Bytes.Slice.ofByteArray b).size = b.size := by
  simp [Bytes.Slice.size, Bytes.Slice.ofByteArray]

/-! ### `decodeVarint` round-trip -/

private theorem bitvec64_getLsbD_shiftLeft (x s : BitVec 64) (i : Nat) (hi : i < 64) :
    (x <<< (s % 64#64)).getLsbD i =
      (!decide (i < s.toNat % 64) && x.getLsbD (i - s.toNat % 64)) := by
  rw [BitVec.getLsbD_shiftLeft', BitVec.toNat_umod]
  simp [hi]

private theorem shift_step_eq (v shift : UInt64) (hshift : shift.toNat + 7 < 64) :
    ((v &&& 0x7f) <<< shift) ||| ((v >>> 7) <<< (shift + 7)) = v <<< shift := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hsm : shift.toBitVec.toNat % 64 = shift.toNat := by
    change shift.toNat % 64 = shift.toNat
    exact Nat.mod_eq_of_lt (by omega)
  have hsm7 : (shift + 7).toBitVec.toNat % 64 = shift.toNat + 7 := by
    have hadd : (shift + 7).toNat = shift.toNat + 7 := by
      rw [UInt64.toNat_add]
      change (shift.toNat + 7) % 2 ^ 64 = shift.toNat + 7
      exact Nat.mod_eq_of_lt (by omega)
    change (shift + 7).toNat % 64 = shift.toNat + 7
    rw [hadd, Nat.mod_eq_of_lt hshift]
  have h7f : ∀ j, (0x7f : BitVec 64).getLsbD j = decide (j < 7) := by
    intro j
    rw [show (0x7f : BitVec 64) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl,
      BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < 7
    · simp [hj, show j < 64 by omega]
    · simp [hj]
  have hshiftL : ∀ (a b : UInt64),
      (a <<< b).toBitVec.getLsbD i =
        (!decide (i < b.toBitVec.toNat % 64) && a.toBitVec.getLsbD (i - b.toBitVec.toNat % 64)) := by
    intro a b
    rw [UInt64.toBitVec_shiftLeft]
    exact bitvec64_getLsbD_shiftLeft a.toBitVec b.toBitVec i hi
  rw [UInt64.toBitVec_or, BitVec.getLsbD_or,
    hshiftL (v &&& 0x7f) shift,
    hshiftL (v >>> 7) (shift + 7),
    hshiftL v shift,
    hsm, hsm7,
    UInt64.toBitVec_and, BitVec.getLsbD_and,
    UInt64.toBitVec_shiftRight,
    show (v.toBitVec >>> (UInt64.toBitVec 7 % 64)).getLsbD (i - (shift.toNat + 7)) =
      v.toBitVec.getLsbD (7 + (i - (shift.toNat + 7))) from by
        change (v.toBitVec >>> 7).getLsbD (i - (shift.toNat + 7)) = _
        rw [BitVec.getLsbD_ushiftRight],
    show (0x7f : UInt64).toBitVec = (0x7f : BitVec 64) from rfl, h7f]
  by_cases h1 : i < shift.toNat
  · simp [h1, show i < shift.toNat + 7 by omega]
  · by_cases h2 : i < shift.toNat + 7
    · simp [h1, h2, show i - shift.toNat < 7 by omega]
    · simp [h1, h2, show ¬(i - shift.toNat < 7) by omega,
        show 7 + (i - (shift.toNat + 7)) = i - shift.toNat by omega]

private theorem low7_toUInt64_small (v : UInt64) (hsmall : v < 0x80) :
    (v.toUInt8 &&& 0x80) = 0 ∧ (v.toUInt8.toUInt64 &&& 0x7f) = v := by
  have hlt : v.toNat < 128 := UInt64.lt_iff_toNat_lt.mp hsmall
  constructor
  · apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and, UInt64.toNat_toUInt8, UInt8.toNat_zero]
    change (v.toNat % 256) &&& 128 = 0
    rw [Nat.mod_eq_of_lt (by omega)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow]
    by_cases hi : 7 = i
    · subst hi; simp [Nat.testBit_lt_two_pow (show v.toNat < 2 ^ 7 from hlt)]
    · simp [hi]
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
    change ((v.toNat % 256) &&& (2 ^ 7 - 1)) = v.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show v.toNat < 256 by omega),
      Nat.mod_eq_of_lt (show v.toNat < 2 ^ 7 from hlt)]

private theorem cont_byte_toNat (v : UInt64) :
    ((v.toUInt8 &&& 0x7f) ||| 0x80).toNat = v.toNat % 128 + 128 := by
  rw [UInt8.toNat_or, UInt8.toNat_and, UInt64.toNat_toUInt8]
  change ((v.toNat % 256 &&& (2 ^ 7 - 1)) ||| 2 ^ 7) = v.toNat % 128 + 128
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have hm : v.toNat % 256 % 128 = v.toNat % 128 :=
    Nat.mod_mod_of_dvd v.toNat (by decide : 128 ∣ 256)
  change (v.toNat % 256 % 128 ||| 2 ^ 7) = v.toNat % 128 + 128
  rw [hm]
  exact Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by decide))

private theorem cont_byte_props (v : UInt64) :
    let b := (v.toUInt8 &&& 0x7f) ||| 0x80
    (b &&& 0x80) ≠ 0 ∧ (b.toUInt64 &&& 0x7f) = (v &&& 0x7f) := by
  intro b
  have hb : b.toNat = v.toNat % 128 + 128 := cont_byte_toNat v
  constructor
  · intro hz
    have h := congrArg UInt8.toNat hz
    rw [UInt8.toNat_and, UInt8.toNat_zero] at h
    have hbit : ((b.toNat &&& 128).testBit 7) = false := by
      change (b &&& 0x80).toNat.testBit 7 = false
      rw [UInt8.toNat_and, h]
      simp
    rw [Nat.testBit_and, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow] at hbit
    simp only [decide_true, Bool.and_true] at hbit
    have ht : (b.toNat.testBit 7) = true := by
      rw [hb, Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 7 : Nat) = 128 from rfl]
      have : (v.toNat % 128 + 128) / 128 = 1 := by omega
      simp [this]
    rw [ht] at hbit; cases hbit
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64, UInt64.toNat_and]
    change b.toNat &&& (2 ^ 7 - 1) = v.toNat &&& (2 ^ 7 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, hb]
    omega

private theorem decodeVarintGo_encodeVarint (fuel : Nat) (v : UInt64)
    (pre post : ByteArray) (shift acc : UInt64)
    (hshift : shift.toNat < 64)
    (hbound : v.toNat < 2 ^ (64 - shift.toNat))
    (hfits : v.toNat < 128 ^ fuel)
    (hpos : 0 < fuel) :
    decodeVarintGo fuel (Bytes.Slice.ofByteArray (encodeVarint pre v ++ post))
      pre.size shift acc =
      .ok (acc ||| (v <<< shift), (encodeVarint pre v).size) := by
  induction fuel generalizing v pre shift acc with
  | zero => omega
  | succ fuel ih =>
    unfold decodeVarintGo
    by_cases hsmall : v < 0x80
    · have henc : encodeVarint pre v = pre.push v.toUInt8 := by
        rw [encodeVarint, dite_eq_left hsmall]
      have hget : (Bytes.Slice.ofByteArray (encodeVarint pre v ++ post)).get? pre.size =
          some v.toUInt8 := by
        rw [henc]; exact slice_get?_mid pre v.toUInt8 post
      obtain ⟨hflag, hval⟩ := low7_toUInt64_small v hsmall
      rw [hget]
      dsimp only
      rw [hval, hflag]
      simp [henc, ByteArray.size_push]
    · let b := (v.toUInt8 &&& 0x7f) ||| 0x80
      have henc : encodeVarint pre v = encodeVarint (pre.push b) (v >>> 7) := by
        rw [encodeVarint, dite_eq_right hsmall]
      have hget : (Bytes.Slice.ofByteArray (encodeVarint pre v ++ post)).get? pre.size = some b := by
        rw [henc, encodeVarint_eq_append (pre.push b) (v >>> 7), ByteArray.append_assoc]
        exact slice_get?_mid pre b (encodeVarint ByteArray.empty (v >>> 7) ++ post)
      obtain ⟨hflag, hval⟩ := cont_byte_props v
      have hbeq : (b &&& 0x80 == 0) = false := by
        cases h : (b &&& 0x80 == 0) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp h) hflag
      have hge128 : 128 ≤ v.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hsmall)
      have hshift7 : shift.toNat + 7 < 64 :=
        Decidable.byContradiction fun h => by
          have hle : 64 - shift.toNat ≤ 7 := by omega
          have hpow : 2 ^ (64 - shift.toNat) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hle
          have hlt128 : v.toNat < 128 := Nat.lt_of_lt_of_le hbound hpow
          omega
      have hsh' : (shift + 7).toNat = shift.toNat + 7 := by
        rw [UInt64.toNat_add]
        change (shift.toNat + 7) % 2 ^ 64 = shift.toNat + 7
        exact Nat.mod_eq_of_lt (by omega)
      have hdiv : (v >>> 7).toNat = v.toNat / 128 := by
        simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hbound' : (v >>> 7).toNat < 2 ^ (64 - (shift + 7).toNat) := by
        rw [hdiv, hsh']
        have hmul : 2 ^ (64 - shift.toNat) = 2 ^ (64 - (shift.toNat + 7)) * 128 := by
          rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_add]
          congr 1; omega
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr (hmul ▸ hbound)
      have hfits' : (v >>> 7).toNat < 128 ^ fuel := by
        rw [hdiv]
        rw [Nat.pow_succ] at hfits
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr hfits
      have hpos' : 0 < fuel := by
        cases fuel with
        | zero => simp at hfits; exact absurd (UInt64.lt_iff_toNat_lt.mpr hfits) hsmall
        | succ => omega
      rw [hget]
      dsimp only
      rw [hval, hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [henc]
      have hsz : (pre.push b).size = pre.size + 1 := ByteArray.size_push
      rw [← hsz]
      have hrec := ih (v >>> 7) (pre.push b) (shift + 7)
        (acc ||| ((v &&& 0x7f) <<< shift)) (by rw [hsh']; omega) hbound' hfits' hpos'
      rw [hrec]
      congr 1; congr 1
      rw [UInt64.or_assoc, shift_step_eq v shift hshift7]

/-- Round-trip law for `Proto.Wire.decodeVarint` over `Proto.Wire.encodeVarint`
with arbitrary prefix and suffix bytes. -/
public theorem decodeVarint_encodeVarint (v : UInt64) (pre post : ByteArray) :
    decodeVarint (Bytes.Slice.ofByteArray (encodeVarint pre v ++ post)) pre.size =
      .ok (v, (encodeVarint pre v).size) := by
  unfold decodeVarint
  have h := decodeVarintGo_encodeVarint 10 v pre post 0 0 (by decide) v.toNat_lt
    (Nat.lt_trans v.toNat_lt (by decide)) (by decide)
  simpa [UInt64.shiftLeft_zero, UInt64.zero_or] using h

/-- Standalone `decodeVarint` round-trip at offset 0. -/
public theorem decodeVarint_encodeVarint_empty (v : UInt64) (post : ByteArray := ByteArray.empty) :
    decodeVarint (Bytes.Slice.ofByteArray (encodeVarint ByteArray.empty v ++ post)) 0 =
      .ok (v, (encodeVarint ByteArray.empty v).size) :=
  decodeVarint_encodeVarint v ByteArray.empty post

/-- Round-trip law for `decodeVarint` when the buffer is written explicitly as `pre ++ enc ++ post`. -/
public theorem decodeVarint_append (v : UInt64) (pre post : ByteArray) :
    decodeVarint (Bytes.Slice.ofByteArray (pre ++ encodeVarint ByteArray.empty v ++ post)) pre.size =
      .ok (v, pre.size + (encodeVarint ByteArray.empty v).size) := by
  have h := decodeVarint_encodeVarint v pre post
  rw [encodeVarint_eq_append pre v, ByteArray.size_append] at h
  exact h

/-- `Strict.readUInt32` round-trips any `Nat` below `UInt32.size`. -/
public theorem readUInt32_encodeVarint (v : Nat) (hv : v < UInt32.size)
    (pre post : ByteArray) (label : String := "protobuf") :
    Strict.readUInt32
      (Bytes.Slice.ofByteArray (pre ++ encodeVarint ByteArray.empty v.toUInt64 ++ post))
      pre.size label =
      .ok (v, pre.size + (encodeVarint ByteArray.empty v.toUInt64).size) := by
  unfold Strict.readUInt32
  rw [decodeVarint_append v.toUInt64 pre post]
  have hto : v.toUInt64.toNat = v := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))]
  have hle : (encodeVarint ByteArray.empty v.toUInt64).size ≤ 5 :=
    encodeVarint_uint32_size_le v hv
  have hlt10 : pre.size + (encodeVarint ByteArray.empty v.toUInt64).size - pre.size < 10 := by omega
  simp only [bind, Except.bind, pure, Except.pure, hto, hv, hlt10, decide_true, Bool.true_or,
    Bool.true_and, ↓reduceIte]

/-! ### Key decoding and `decodeFieldsAux` step lemmas -/

private theorem key_decode_parts (field : Nat) (hf : field < 2 ^ 29) (wt : WireType) :
    let key := ((field <<< 3) + wt.toNat).toUInt64
    (key >>> 3).toNat = field ∧ (key &&& 7).toNat = wt.toNat ∧ wt.toNat ≤ 5 := by
  have hwt : wt.toNat ≤ 5 := by cases wt <;> decide
  have hfit : (field <<< 3) + wt.toNat < UInt64.size := by
    rw [Nat.shiftLeft_eq]
    have : 2 ^ 29 * 2 ^ 3 + 5 < UInt64.size := by decide
    omega
  have hkey : (((field <<< 3) + wt.toNat).toUInt64).toNat = field * 8 + wt.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit, Nat.shiftLeft_eq]
  refine ⟨?_, ?_, hwt⟩
  · simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hkey]
    change (field * 8 + wt.toNat) / 8 = field
    omega
  · rw [UInt64.toNat_and, hkey]
    change (field * 8 + wt.toNat) &&& (2 ^ 3 - 1) = wt.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- `decodeFieldsAux` terminates immediately once `pos` reaches the buffer size. -/
public theorem decodeFieldsAux_end (buf : ByteArray) (out : Array Field) :
    decodeFieldsAux (Bytes.Slice.ofByteArray buf) buf.size out = .ok out := by
  unfold decodeFieldsAux
  simp [slice_size_ofByteArray]

/-- One `decodeFieldsAux` step across an `encodeUInt32` field. -/
public theorem decodeFieldsAux_step_uint32 (field : Nat) (hf : field < 2 ^ 29)
    (v : UInt32) (pre post : ByteArray) (out : Array Field) :
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeUInt32 ByteArray.empty field v ++ post))
      pre.size out =
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeUInt32 ByteArray.empty field v ++ post))
      (pre.size + (encodeUInt32 ByteArray.empty field v).size)
      (out.push ⟨field, .varint, encodeVarint ByteArray.empty v.toUInt64⟩) := by
  let key := ((field <<< 3) + WireType.varint.toNat).toUInt64
  let keyBytes := encodeKey ByteArray.empty field .varint
  let valBytes := encodeVarint ByteArray.empty v.toUInt64
  have henc : encodeUInt32 ByteArray.empty field v = keyBytes ++ valBytes := by
    change encodeVarint keyBytes v.toUInt64 = keyBytes ++ valBytes
    exact encodeVarint_eq_append keyBytes v.toUInt64
  have hkpos : 0 < keyBytes.size :=
    varint_grows ByteArray.empty _
  have hbuf1 : pre ++ encodeUInt32 ByteArray.empty field v ++ post =
      pre ++ keyBytes ++ (valBytes ++ post) := by
    rw [henc]; simp only [ByteArray.append_assoc]
  have hbuf2 : pre ++ encodeUInt32 ByteArray.empty field v ++ post =
      (pre ++ keyBytes) ++ valBytes ++ post := by
    rw [henc]; simp only [ByteArray.append_assoc]
  have hlt : pre.size < (Bytes.Slice.ofByteArray
      (pre ++ encodeUInt32 ByteArray.empty field v ++ post)).size := by
    rw [slice_size_ofByteArray, hbuf1]; simp only [ByteArray.size_append]; omega
  have hdec1 : decodeVarint (Bytes.Slice.ofByteArray
      (pre ++ encodeUInt32 ByteArray.empty field v ++ post)) pre.size =
      .ok (key, pre.size + keyBytes.size) := by
    rw [hbuf1]
    exact decodeVarint_append key pre (valBytes ++ post)
  have hdec2 : decodeVarint (Bytes.Slice.ofByteArray
      (pre ++ encodeUInt32 ByteArray.empty field v ++ post)) (pre.size + keyBytes.size) =
      .ok (v.toUInt64, pre.size + keyBytes.size + valBytes.size) := by
    rw [hbuf2]
    have h := decodeVarint_append v.toUInt64 (pre ++ keyBytes) post
    simp only [ByteArray.size_append] at h
    exact h
  obtain ⟨hfn, hwt, _⟩ := key_decode_parts field hf .varint
  have hwt0 : WireType.varint.toNat = 0 := rfl
  have hsz : pre.size + (encodeUInt32 ByteArray.empty field v).size =
      pre.size + keyBytes.size + valBytes.size := by
    rw [henc, ByteArray.size_append]; omega
  rw [decodeFieldsAux, dite_eq_left hlt]
  split
  · rename_i e hbad; rw [hdec1] at hbad; cases hbad
  · rename_i key' pos1 hok1
    rw [hdec1] at hok1; cases hok1
    dsimp only
    rw [hfn, hwt, hwt0]
    simp only [show ¬(0 > 5) by decide, ↓reduceIte]
    split
    · rename_i e hbad; rw [hdec2] at hbad; cases hbad
    · rename_i v' pos2 hok2
      rw [hdec2] at hok2; cases hok2
      rw [hsz]

/-- One `decodeFieldsAux` step across an `encodeBytes` field. -/
public theorem decodeFieldsAux_step_bytes (field : Nat) (hf : field < 2 ^ 29)
    (b : ByteArray) (hb : b.size < UInt64.size)
    (pre post : ByteArray) (out : Array Field) :
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeBytes ByteArray.empty field b ++ post))
      pre.size out =
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeBytes ByteArray.empty field b ++ post))
      (pre.size + (encodeBytes ByteArray.empty field b).size)
      (out.push ⟨field, .lengthDelimited, b⟩) := by
  let key := ((field <<< 3) + WireType.lengthDelimited.toNat).toUInt64
  let keyBytes := encodeKey ByteArray.empty field .lengthDelimited
  let lenBytes := encodeVarint ByteArray.empty b.size.toUInt64
  have henc : encodeBytes ByteArray.empty field b = keyBytes ++ lenBytes ++ b := by
    unfold encodeBytes Bytes.Pool.pushBytes
    dsimp only
    rw [encodeVarint_eq_append keyBytes b.size.toUInt64]
  have hkpos : 0 < keyBytes.size :=
    varint_grows ByteArray.empty _
  have hbuf1 : pre ++ encodeBytes ByteArray.empty field b ++ post =
      pre ++ keyBytes ++ (lenBytes ++ b ++ post) := by
    rw [henc]; simp only [ByteArray.append_assoc]
  have hbuf2 : pre ++ encodeBytes ByteArray.empty field b ++ post =
      (pre ++ keyBytes) ++ lenBytes ++ (b ++ post) := by
    rw [henc]; simp only [ByteArray.append_assoc]
  have hbuf3 : pre ++ encodeBytes ByteArray.empty field b ++ post =
      (pre ++ keyBytes ++ lenBytes) ++ b ++ post := by
    rw [henc]; simp only [ByteArray.append_assoc]
  have hlt : pre.size < (Bytes.Slice.ofByteArray
      (pre ++ encodeBytes ByteArray.empty field b ++ post)).size := by
    rw [slice_size_ofByteArray, hbuf1]; simp only [ByteArray.size_append]; omega
  have hdec1 : decodeVarint (Bytes.Slice.ofByteArray
      (pre ++ encodeBytes ByteArray.empty field b ++ post)) pre.size =
      .ok (key, pre.size + keyBytes.size) := by
    rw [hbuf1]
    exact decodeVarint_append key pre (lenBytes ++ b ++ post)
  have hdec2 : decodeVarint (Bytes.Slice.ofByteArray
      (pre ++ encodeBytes ByteArray.empty field b ++ post)) (pre.size + keyBytes.size) =
      .ok (b.size.toUInt64, pre.size + keyBytes.size + lenBytes.size) := by
    rw [hbuf2]
    have h := decodeVarint_append b.size.toUInt64 (pre ++ keyBytes) (b ++ post)
    simp only [ByteArray.size_append] at h
    exact h
  have hlen : b.size.toUInt64.toNat = b.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hb]
  have hfit : ¬(pre.size + keyBytes.size + lenBytes.size + b.size >
      (Bytes.Slice.ofByteArray (pre ++ encodeBytes ByteArray.empty field b ++ post)).size) := by
    rw [slice_size_ofByteArray, hbuf3]; simp only [ByteArray.size_append]; omega
  have hsub : ((Bytes.Slice.ofByteArray (pre ++ encodeBytes ByteArray.empty field b ++ post)).sub
      (pre.size + keyBytes.size + lenBytes.size) b.size).toByteArray = b := by
    rw [hbuf3]
    have h := slice_sub_mid (pre ++ keyBytes ++ lenBytes) b post
    simp only [ByteArray.size_append] at h
    exact h
  obtain ⟨hfn, hwt, _⟩ := key_decode_parts field hf .lengthDelimited
  have hwt2 : WireType.lengthDelimited.toNat = 2 := rfl
  have hsz : pre.size + (encodeBytes ByteArray.empty field b).size =
      pre.size + keyBytes.size + lenBytes.size + b.size := by
    rw [henc, ByteArray.size_append, ByteArray.size_append]; omega
  rw [decodeFieldsAux, dite_eq_left hlt]
  split
  · rename_i e hbad; rw [hdec1] at hbad; cases hbad
  · rename_i key' pos1 hok1
    rw [hdec1] at hok1; cases hok1
    dsimp only
    rw [hfn, hwt, hwt2]
    simp only [show ¬(2 > 5) by decide, ↓reduceIte]
    split
    · rename_i e hbad; rw [hdec2] at hbad; cases hbad
    · rename_i len' pos2 hok2
      rw [hdec2] at hok2; cases hok2
      rw [hlen]
      simp only [hfit, ↓reduceIte, hsub, hsz]

/-- One `decodeFieldsAux` step across an `encodeString` field. -/
public theorem decodeFieldsAux_step_string (field : Nat) (hf : field < 2 ^ 29)
    (s : String) (hs : s.toUTF8.size < UInt64.size)
    (pre post : ByteArray) (out : Array Field) :
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeString ByteArray.empty field s ++ post))
      pre.size out =
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeString ByteArray.empty field s ++ post))
      (pre.size + (encodeString ByteArray.empty field s).size)
      (out.push ⟨field, .lengthDelimited, s.toUTF8⟩) :=
  decodeFieldsAux_step_bytes field hf s.toUTF8 hs pre post out

/-! ### Field-lookup characterizations -/

private theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, String.fromUTF8, s.isValidUTF8]

public theorem fieldBytes?_cons_match (f : Field) (rest : List Field) (n : Nat)
    (hn : f.number = n) (hwt : f.wireType = .lengthDelimited) :
    fieldBytes? ⟨f :: rest⟩ n = some f.payload := by
  have hb : (f.number == n && f.wireType == WireType.lengthDelimited) = true := by
    rw [hn, hwt]; simp; decide
  unfold fieldBytes?
  rw [← Array.forIn_toList, List.forIn_cons]
  simp only [hb, ↓reduceIte, bind, pure, Id.run]

public theorem fieldBytes?_cons_skip (f : Field) (rest : List Field) (n : Nat)
    (hne : f.number ≠ n ∨ f.wireType ≠ .lengthDelimited) :
    fieldBytes? ⟨f :: rest⟩ n = fieldBytes? ⟨rest⟩ n := by
  have hb : (f.number == n && f.wireType == WireType.lengthDelimited) = false := by
    rcases hne with h | h
    · have : (f.number == n) = false := beq_false_of_ne h; simp [this]
    · have : (f.wireType == WireType.lengthDelimited) = false := by
        cases hwt : f.wireType
        · decide
        · decide
        · exact absurd hwt h
        · decide
        · decide
        · decide
      simp [this]
  unfold fieldBytes?
  rw [← Array.forIn_toList, ← Array.forIn_toList, List.forIn_cons]
  simp only [hb, Bool.false_eq_true, ↓reduceIte, bind, pure, Id.run]

public theorem fieldBytes?_nil (n : Nat) : fieldBytes? #[] n = none := by
  rfl

public theorem fieldString?_cons_match_utf8 (f : Field) (rest : List Field) (n : Nat) (s : String)
    (hn : f.number = n) (hwt : f.wireType = .lengthDelimited) (hp : f.payload = s.toUTF8) :
    fieldString? ⟨f :: rest⟩ n = some s := by
  have hb : (f.number == n && f.wireType == WireType.lengthDelimited) = true := by
    rw [hn, hwt]; simp; decide
  unfold fieldString?
  rw [← Array.forIn_toList, List.forIn_cons]
  simp only [hb, ↓reduceIte, hp, fromUTF8?_toUTF8, Option.getD_some, bind, pure, Id.run]

public theorem fieldString?_cons_skip (f : Field) (rest : List Field) (n : Nat)
    (hne : f.number ≠ n ∨ f.wireType ≠ .lengthDelimited) :
    fieldString? ⟨f :: rest⟩ n = fieldString? ⟨rest⟩ n := by
  have hb : (f.number == n && f.wireType == WireType.lengthDelimited) = false := by
    rcases hne with h | h
    · have : (f.number == n) = false := beq_false_of_ne h; simp [this]
    · have : (f.wireType == WireType.lengthDelimited) = false := by
        cases hwt : f.wireType
        · decide
        · decide
        · exact absurd hwt h
        · decide
        · decide
        · decide
      simp [this]
  unfold fieldString?
  rw [← Array.forIn_toList, ← Array.forIn_toList, List.forIn_cons]
  simp only [hb, Bool.false_eq_true, ↓reduceIte, bind, pure, Id.run]

public theorem fieldString?_nil (n : Nat) : fieldString? #[] n = none := by
  rfl

public theorem fieldUInt32?_cons_match_encoded (f : Field) (rest : List Field) (n : Nat) (v : UInt32)
    (hn : f.number = n) (hwt : f.wireType = .varint)
    (hp : f.payload = encodeVarint ByteArray.empty v.toUInt64) :
    fieldUInt32? ⟨f :: rest⟩ n = some v := by
  have hb : (f.number == n && f.wireType == WireType.varint) = true := by
    rw [hn, hwt]; simp; decide
  have hd : decodeVarint (Bytes.Slice.ofByteArray (encodeVarint ByteArray.empty v.toUInt64)) 0 =
      .ok (v.toUInt64, (encodeVarint ByteArray.empty v.toUInt64).size) := by
    simpa using decodeVarint_encodeVarint_empty v.toUInt64
  have hcast : v.toUInt64.toUInt32 = v := UInt32.toNat_inj.mp (by
    rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt v.toNat_lt])
  unfold fieldUInt32?
  rw [← Array.forIn_toList, List.forIn_cons]
  simp only [hb, ↓reduceIte, hp, hd, hcast, bind, pure, Id.run]

public theorem fieldUInt32?_cons_skip (f : Field) (rest : List Field) (n : Nat)
    (hne : f.number ≠ n ∨ f.wireType ≠ .varint) :
    fieldUInt32? ⟨f :: rest⟩ n = fieldUInt32? ⟨rest⟩ n := by
  have hb : (f.number == n && f.wireType == WireType.varint) = false := by
    rcases hne with h | h
    · have : (f.number == n) = false := beq_false_of_ne h; simp [this]
    · have : (f.wireType == WireType.varint) = false := by
        cases hwt : f.wireType
        · exact absurd hwt h
        · decide
        · decide
        · decide
        · decide
        · decide
      simp [this]
  unfold fieldUInt32?
  rw [← Array.forIn_toList, ← Array.forIn_toList, List.forIn_cons]
  simp only [hb, Bool.false_eq_true, ↓reduceIte, bind, pure, Id.run]

public theorem fieldUInt32?_nil (n : Nat) : fieldUInt32? #[] n = none := by
  rfl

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

/-! ### `Strict.decodeStrict` round-trip helpers -/

/-- Exact loop body of `Strict.decodeStrict` (with `allowUnknown = false`). -/
private def strictStep (bytes : ByteArray) (fieldsSpec : Array Strict.FieldKind)
    (label : String) (st : Array Bool × Array Field × Nat) :
    Except String (ForInStep (Array Bool × Array Field × Nat)) :=
  let (seen, out, pos) := st
  if (pos == bytes.size) = true then pure (.done st)
  else do
    let (key, start) ← Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) pos label
    if (key / 8 == 0) = true then
      throw s!"invalid {label} field number"
    else
      let index := key / 8 - 1
      match fieldsSpec[index]? with
      | none => throw s!"unknown {label} field"
      | some expected =>
        let wire := expected.wireType
        if (key % 8 == wire.toNat && !seen.getD index false) = true then
          let (value, next) ← Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label
          match wire with
          | .varint =>
            pure (.yield (seen.setIfInBounds index true,
              out.push ⟨index + 1, wire, encodeVarint ByteArray.empty value.toUInt64⟩, next))
          | .lengthDelimited =>
            let finish := next + value
            if finish ≤ bytes.size then
              let slice := bytes.extract next finish
              match expected with
              | .text =>
                if (String.fromUTF8? slice).isSome = true then
                  pure (.yield (seen.setIfInBounds index true, out.push ⟨index + 1, wire, slice⟩, finish))
                else throw s!"invalid {label} text"
              | .nonEmptyMessage =>
                if (value == 0) = true then throw s!"empty {label} submessage"
                else pure (.yield (seen.setIfInBounds index true, out.push ⟨index + 1, wire, slice⟩, finish))
              | .bytes | .uint32 =>
                pure (.yield (seen.setIfInBounds index true, out.push ⟨index + 1, wire, slice⟩, finish))
            else throw s!"truncated {label} field"
          | .fixed64 | .fixed32 | .startGroup | .endGroup =>
            throw s!"unsupported {label} wire type"
        else throw s!"wrong wire type or repeated {label} field"

private theorem key_nat_parts (field : Nat) (hf : field < 2 ^ 29) (wt : WireType) :
    let key := (field <<< 3) + wt.toNat
    key < UInt32.size ∧ key / 8 = field ∧ key % 8 = wt.toNat := by
  have hwt : wt.toNat < 8 := by cases wt <;> decide
  have hfit : (field <<< 3) + wt.toNat < UInt32.size := by
    rw [Nat.shiftLeft_eq]
    have : 2 ^ 29 * 2 ^ 3 = UInt32.size := by decide
    omega
  refine ⟨hfit, ?_, ?_⟩
  · rw [Nat.shiftLeft_eq]; omega
  · rw [Nat.shiftLeft_eq]; omega

private theorem strictStep_bytes (fieldsSpec : Array Strict.FieldKind) (index : Nat)
    (expected : Strict.FieldKind) (hspec : fieldsSpec[index]? = some expected)
    (b : ByteArray)
    (hkind : expected = .bytes ∨ (expected = .text ∧ (String.fromUTF8? b).isSome = true))
    (hidx : index + 1 < 2 ^ 29) (hb : b.size < UInt32.size)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD index false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ encodeBytes ByteArray.empty (index + 1) b ++ post) fieldsSpec label
      (seen, out, pre.size) =
      .ok (.yield (seen.setIfInBounds index true, out.push ⟨index + 1, .lengthDelimited, b⟩,
        pre.size + (encodeBytes ByteArray.empty (index + 1) b).size)) := by
  let field := index + 1
  let bytes := pre ++ encodeBytes ByteArray.empty field b ++ post
  let keyNat := (field <<< 3) + WireType.lengthDelimited.toNat
  let keyBytes := encodeKey ByteArray.empty field .lengthDelimited
  let lenBytes := encodeVarint ByteArray.empty b.size.toUInt64
  have henc : encodeBytes ByteArray.empty field b = keyBytes ++ lenBytes ++ b := by
    unfold encodeBytes Bytes.Pool.pushBytes
    dsimp only
    rw [encodeVarint_eq_append keyBytes b.size.toUInt64]
  have hkpos : 0 < keyBytes.size :=
    varint_grows ByteArray.empty _
  have hbytes1 : bytes = pre ++ keyBytes ++ (lenBytes ++ b ++ post) := by
    dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hbytes2 : bytes = (pre ++ keyBytes) ++ lenBytes ++ (b ++ post) := by
    dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hbytes3 : bytes = (pre ++ keyBytes ++ lenBytes) ++ b ++ post := by
    dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hne : (pre.size == bytes.size) = false := by
    have hlt : pre.size < bytes.size := by
      rw [hbytes1]; simp only [ByteArray.size_append]; omega
    simp [Nat.ne_of_lt hlt]
  obtain ⟨hkeyFit, hdiv, hmod⟩ := key_nat_parts field hidx .lengthDelimited
  have hread1 : Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) pre.size label =
      .ok (keyNat, pre.size + keyBytes.size) := by
    rw [hbytes1]
    exact readUInt32_encodeVarint keyNat hkeyFit pre (lenBytes ++ b ++ post) label
  have hread2 : Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) (pre.size + keyBytes.size) label =
      .ok (b.size, pre.size + keyBytes.size + lenBytes.size) := by
    rw [hbytes2]
    have h := readUInt32_encodeVarint b.size hb (pre ++ keyBytes) (b ++ post) label
    simp only [ByteArray.size_append] at h
    exact h
  have hwt : expected.wireType = .lengthDelimited := by
    rcases hkind with rfl | ⟨rfl, _⟩ <;> rfl
  have hfin : pre.size + keyBytes.size + lenBytes.size + b.size ≤ bytes.size := by
    rw [hbytes3]; simp only [ByteArray.size_append]; omega
  have hextract : bytes.extract (pre.size + keyBytes.size + lenBytes.size)
      (pre.size + keyBytes.size + lenBytes.size + b.size) = b := by
    rw [hbytes3]
    have h := extract_mid (pre ++ keyBytes ++ lenBytes) b post
    simp only [ByteArray.size_append] at h
    exact h
  have hsz : pre.size + (encodeBytes ByteArray.empty field b).size =
      pre.size + keyBytes.size + lenBytes.size + b.size := by
    rw [henc, ByteArray.size_append, ByteArray.size_append]; omega
  unfold strictStep
  change (if (pre.size == bytes.size) = true then _ else _) = _
  rw [hne]
  dsimp only [bind, Except.bind]
  rw [hread1]
  dsimp only
  rw [hdiv, show (field == 0) = false by simp [field]]
  have hwt_beq : (keyNat % 8 == expected.wireType.toNat) = true := by
    rw [hmod, hwt]; exact beq_self_eq_true _
  rw [show (field - 1) = index by omega]
  simp only [Bool.false_eq_true, ↓reduceIte, hspec, hwt_beq, hseen, Bool.not_false, Bool.and_self]
  rw [hread2]
  dsimp only
  rcases hkind with rfl | ⟨rfl, hutf8⟩
  · dsimp only [Strict.FieldKind.wireType]
    rw [ite_eq_left hfin, hextract, hsz]; rfl
  · dsimp only [Strict.FieldKind.wireType]
    rw [ite_eq_left hfin, hextract, ite_eq_left hutf8, hsz]; rfl

private theorem strictStep_string (fieldsSpec : Array Strict.FieldKind) (index : Nat)
    (hspec : fieldsSpec[index]? = some .text)
    (hidx : index + 1 < 2 ^ 29) (s : String) (hs : s.toUTF8.size < UInt32.size)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD index false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ encodeString ByteArray.empty (index + 1) s ++ post) fieldsSpec label
      (seen, out, pre.size) =
      .ok (.yield (seen.setIfInBounds index true, out.push ⟨index + 1, .lengthDelimited, s.toUTF8⟩,
        pre.size + (encodeString ByteArray.empty (index + 1) s).size)) :=
  strictStep_bytes fieldsSpec index .text hspec s.toUTF8
    (.inr ⟨rfl, by rw [fromUTF8?_toUTF8]; rfl⟩) hidx hs pre post seen hseen out label

private theorem strictStep_uint32 (fieldsSpec : Array Strict.FieldKind) (index : Nat)
    (hspec : fieldsSpec[index]? = some .uint32)
    (hidx : index + 1 < 2 ^ 29) (v : UInt32)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD index false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ encodeUInt32 ByteArray.empty (index + 1) v ++ post) fieldsSpec label
      (seen, out, pre.size) =
      .ok (.yield (seen.setIfInBounds index true,
        out.push ⟨index + 1, .varint, encodeVarint ByteArray.empty v.toUInt64⟩,
        pre.size + (encodeUInt32 ByteArray.empty (index + 1) v).size)) := by
  let field := index + 1
  let bytes := pre ++ encodeUInt32 ByteArray.empty field v ++ post
  let keyNat := (field <<< 3) + WireType.varint.toNat
  let keyBytes := encodeKey ByteArray.empty field .varint
  let valBytes := encodeVarint ByteArray.empty v.toUInt64
  have henc : encodeUInt32 ByteArray.empty field v = keyBytes ++ valBytes := by
    change encodeVarint keyBytes v.toUInt64 = keyBytes ++ valBytes
    exact encodeVarint_eq_append keyBytes v.toUInt64
  have hkpos : 0 < keyBytes.size :=
    varint_grows ByteArray.empty _
  have hbytes1 : bytes = pre ++ keyBytes ++ (valBytes ++ post) := by
    dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hbytes2 : bytes = (pre ++ keyBytes) ++ valBytes ++ post := by
    dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hne : (pre.size == bytes.size) = false := by
    have hlt : pre.size < bytes.size := by
      rw [hbytes1]; simp only [ByteArray.size_append]; omega
    simp [Nat.ne_of_lt hlt]
  obtain ⟨hkeyFit, hdiv, hmod⟩ := key_nat_parts field hidx .varint
  have hread1 : Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) pre.size label =
      .ok (keyNat, pre.size + keyBytes.size) := by
    rw [hbytes1]
    exact readUInt32_encodeVarint keyNat hkeyFit pre (valBytes ++ post) label
  have hto : v.toNat.toUInt64 = v.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', UInt32.toNat_toUInt64,
      Nat.mod_eq_of_lt (Nat.lt_trans v.toNat_lt (by decide))]
  have hread2 : Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) (pre.size + keyBytes.size) label =
      .ok (v.toNat, pre.size + keyBytes.size + valBytes.size) := by
    rw [hbytes2]
    have h := readUInt32_encodeVarint v.toNat v.toNat_lt (pre ++ keyBytes) post label
    simp only [ByteArray.size_append, hto] at h
    exact h
  have hsz : pre.size + (encodeUInt32 ByteArray.empty field v).size =
      pre.size + keyBytes.size + valBytes.size := by
    rw [henc, ByteArray.size_append]; omega
  unfold strictStep
  change (if (pre.size == bytes.size) = true then _ else _) = _
  rw [hne]
  dsimp only [bind, Except.bind]
  rw [hread1]
  dsimp only
  rw [hdiv, show (field == 0) = false by simp [field]]
  have hwt_beq : (keyNat % 8 == WireType.varint.toNat) = true := by
    rw [hmod]; exact beq_self_eq_true _
  rw [show (field - 1) = index by omega]
  simp only [Bool.false_eq_true, ↓reduceIte, hspec, Strict.FieldKind.wireType, hwt_beq,
    hseen, Bool.not_false, Bool.and_self]
  rw [hread2]
  dsimp only
  rw [hto, hsz]
  rfl

private theorem decodeStrict_false_eq (bytes : ByteArray) (fieldsSpec : Array Strict.FieldKind)
    (required : Nat → Bool) (limit : Nat) (label : String) (hsize : bytes.size ≤ limit) :
    Strict.decodeStrict bytes fieldsSpec required (some limit) label false = (do
      let (seen, out, pos) ← forIn (m := Except String) [:fieldsSpec.size]
        (Array.replicate fieldsSpec.size false, #[], 0)
        (fun _ st => strictStep bytes fieldsSpec label st)
      if (pos == bytes.size) = true then
        forIn (m := Except String) [:fieldsSpec.size] PUnit.unit fun index _ =>
          if required (index + 1) = true then
            if seen.getD index false = true then pure (.yield PUnit.unit)
            else throw s!"missing {label} field"
          else pure (.yield PUnit.unit)
        pure out
      else throw s!"extra {label} fields") := by
  unfold Strict.decodeStrict
  simp only [hsize, ↓reduceIte, Bool.false_eq_true]
  refine congrArg (fun g => Bind.bind (forIn (m := Except String) [:fieldsSpec.size]
    (Array.replicate fieldsSpec.size false, #[], 0) g) _) ?_
  funext _ st
  unfold strictStep
  by_cases hpos : (st.2.2 == bytes.size) = true
  · simp [hpos]
  · simp only [hpos]
    cases Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) st.2.2 label with
    | error e => rfl
    | ok p =>
      rcases p with ⟨key, start⟩
      cases hzero : (key / 8 == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hzero]
        cases fieldsSpec[key / 8 - 1]? with
        | none => rfl
        | some expected =>
          dsimp only
          cases hok : (key % 8 == expected.wireType.toNat && !st.1.getD (key / 8 - 1) false)
          · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [↓reduceIte]
            cases Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label with
            | error e => rfl
            | ok q =>
              rcases q with ⟨value, next⟩
              cases expected
              · rfl
              · dsimp only [Strict.FieldKind.wireType]
                by_cases hf : next + value ≤ bytes.size
                · simp only [hf, ↓reduceIte]
                  by_cases hu : (String.fromUTF8? (bytes.extract next (next + value))).isSome = true
                  · simp only [hu, ↓reduceIte]; rfl
                  · simp only [hu]; rfl
                · simp only [hf, ↓reduceIte]; rfl
              · dsimp only [Strict.FieldKind.wireType]
                by_cases hf : next + value ≤ bytes.size <;> simp only [hf, ↓reduceIte] <;> rfl
              · dsimp only [Strict.FieldKind.wireType]
                by_cases hf : next + value ≤ bytes.size
                · simp only [hf, ↓reduceIte]
                  by_cases hv : (value == 0) = true
                  · simp only [hv, ↓reduceIte]; rfl
                  · simp only [hv]; rfl
                · simp only [hf, ↓reduceIte]; rfl
      · simp only [↓reduceIte, hzero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

private theorem forIn_range5 {m : Type → Type} [Monad m] {β : Type} (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [:5] init f = forIn [0, 1, 2, 3, 4] init f := by
  exact Std.Legacy.Range.forIn_eq_forIn_range' (r := [:5]) (init := init) (f := f)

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
  let f1 := encodeString ByteArray.empty 1 s1
  let f2 := encodeString ByteArray.empty 2 s2
  let f3 := encodeString ByteArray.empty 3 s3
  let f4 := encodeBytes ByteArray.empty 4 b4
  let f5 := encodeBytes ByteArray.empty 5 b5
  let bytes := f1 ++ f2 ++ f3 ++ f4 ++ f5
  let spec : Array Strict.FieldKind := #[.text, .text, .text, .bytes, .bytes]
  have step1 := strictStep_string spec 0 rfl (by decide) s1 hs1
    ByteArray.empty (f2 ++ f3 ++ f4 ++ f5) (Array.replicate 5 false) rfl #[] label
  have step2 := strictStep_string spec 1 rfl (by decide) s2 hs2
    f1 (f3 ++ f4 ++ f5) #[true, false, false, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩] label
  have step3 := strictStep_string spec 2 rfl (by decide) s3 hs3
    (f1 ++ f2) (f4 ++ f5) #[true, true, false, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩] label
  have step4 := strictStep_bytes spec 3 .bytes rfl b4 (.inl rfl) (by decide) hb4
    (f1 ++ f2 ++ f3) f5 #[true, true, true, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
      ⟨3, .lengthDelimited, s3.toUTF8⟩] label
  have step5 := strictStep_bytes spec 4 .bytes rfl b5 (.inl rfl) (by decide) hb5
    (f1 ++ f2 ++ f3 ++ f4) ByteArray.empty #[true, true, true, true, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
      ⟨3, .lengthDelimited, s3.toUTF8⟩, ⟨4, .lengthDelimited, b4⟩] label
  have hb1 : bytes = ByteArray.empty ++ f1 ++ (f2 ++ f3 ++ f4 ++ f5) := by
    simp only [bytes, ByteArray.empty_append, ByteArray.append_assoc]
  have hb2 : bytes = f1 ++ f2 ++ (f3 ++ f4 ++ f5) := by
    simp only [bytes, ByteArray.append_assoc]
  have hb3 : bytes = (f1 ++ f2) ++ f3 ++ (f4 ++ f5) := by
    simp only [bytes, ByteArray.append_assoc]
  have hb4' : bytes = (f1 ++ f2 ++ f3) ++ f4 ++ f5 := by
    simp only [bytes, ByteArray.append_assoc]
  have hb5' : bytes = (f1 ++ f2 ++ f3 ++ f4) ++ f5 ++ ByteArray.empty := by
    simp only [bytes, ByteArray.append_empty, ByteArray.append_assoc]
  rw [← hb1] at step1; rw [show ByteArray.empty.size = 0 from rfl] at step1
  rw [← hb2] at step2; rw [← hb3] at step3
  rw [← hb4'] at step4; rw [← hb5'] at step5
  have hstep1' : strictStep bytes spec label (Array.replicate 5 false, #[], 0) =
      .ok (.yield (#[true, false, false, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩], f1.size)) := by
    rw [step1]; simp only [Nat.zero_add]; rfl
  have hstep2' : strictStep bytes spec label (#[true, false, false, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩], f1.size) =
      .ok (.yield (#[true, true, false, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩],
        (f1 ++ f2).size)) := by
    simpa [ByteArray.size_append] using step2
  have hstep3' : strictStep bytes spec label (#[true, true, false, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩],
      (f1 ++ f2).size) =
      .ok (.yield (#[true, true, true, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩],
        (f1 ++ f2 ++ f3).size)) := by
    simpa [ByteArray.size_append] using step3
  have hstep4' : strictStep bytes spec label (#[true, true, true, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
        ⟨3, .lengthDelimited, s3.toUTF8⟩],
      (f1 ++ f2 ++ f3).size) =
      .ok (.yield (#[true, true, true, true, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩, ⟨4, .lengthDelimited, b4⟩],
        (f1 ++ f2 ++ f3 ++ f4).size)) := by
    simpa [ByteArray.size_append] using step4
  have hstep5' : strictStep bytes spec label (#[true, true, true, true, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
        ⟨3, .lengthDelimited, s3.toUTF8⟩, ⟨4, .lengthDelimited, b4⟩],
      (f1 ++ f2 ++ f3 ++ f4).size) =
      .ok (.yield (#[true, true, true, true, true],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩, ⟨4, .lengthDelimited, b4⟩,
          ⟨5, .lengthDelimited, b5⟩],
        bytes.size)) := by
    simpa [bytes, ByteArray.size_append] using step5
  rw [decodeStrict_false_eq bytes spec (· ≤ 3) maxBytes label hsize]
  have hspecsz : spec.size = 5 := rfl
  rw [hspecsz]
  simp only [forIn_range5, List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure,
    hstep1', hstep2', hstep3', hstep4', hstep5', beq_self_eq_true, ↓reduceIte]
  rfl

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
  let f1 := encodeString ByteArray.empty 1 s1
  let f2 := encodeString ByteArray.empty 2 s2
  let f3 := encodeString ByteArray.empty 3 s3
  let f4 := encodeUInt32 ByteArray.empty 4 v4
  let f5 := encodeBytes ByteArray.empty 5 b5
  let bytes := f1 ++ f2 ++ f3 ++ f4 ++ f5
  let spec : Array Strict.FieldKind := #[.text, .text, .text, .uint32, .bytes]
  have step1 := strictStep_string spec 0 rfl (by decide) s1 hs1
    ByteArray.empty (f2 ++ f3 ++ f4 ++ f5) (Array.replicate 5 false) rfl #[] label
  have step2 := strictStep_string spec 1 rfl (by decide) s2 hs2
    f1 (f3 ++ f4 ++ f5) #[true, false, false, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩] label
  have step3 := strictStep_string spec 2 rfl (by decide) s3 hs3
    (f1 ++ f2) (f4 ++ f5) #[true, true, false, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩] label
  have step4 := strictStep_uint32 spec 3 rfl (by decide) v4
    (f1 ++ f2 ++ f3) f5 #[true, true, true, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
      ⟨3, .lengthDelimited, s3.toUTF8⟩] label
  have step5 := strictStep_bytes spec 4 .bytes rfl b5 (.inl rfl) (by decide) hb5
    (f1 ++ f2 ++ f3 ++ f4) ByteArray.empty #[true, true, true, true, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
      ⟨3, .lengthDelimited, s3.toUTF8⟩,
      ⟨4, .varint, encodeVarint ByteArray.empty v4.toUInt64⟩] label
  have hb1 : bytes = ByteArray.empty ++ f1 ++ (f2 ++ f3 ++ f4 ++ f5) := by
    simp only [bytes, ByteArray.empty_append, ByteArray.append_assoc]
  have hb2 : bytes = f1 ++ f2 ++ (f3 ++ f4 ++ f5) := by
    simp only [bytes, ByteArray.append_assoc]
  have hb3 : bytes = (f1 ++ f2) ++ f3 ++ (f4 ++ f5) := by
    simp only [bytes, ByteArray.append_assoc]
  have hb4' : bytes = (f1 ++ f2 ++ f3) ++ f4 ++ f5 := by
    simp only [bytes, ByteArray.append_assoc]
  have hb5' : bytes = (f1 ++ f2 ++ f3 ++ f4) ++ f5 ++ ByteArray.empty := by
    simp only [bytes, ByteArray.append_empty, ByteArray.append_assoc]
  rw [← hb1] at step1; rw [show ByteArray.empty.size = 0 from rfl] at step1
  rw [← hb2] at step2; rw [← hb3] at step3
  rw [← hb4'] at step4; rw [← hb5'] at step5
  have hstep1' : strictStep bytes spec label (Array.replicate 5 false, #[], 0) =
      .ok (.yield (#[true, false, false, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩], f1.size)) := by
    rw [step1]; simp only [Nat.zero_add]; rfl
  have hstep2' : strictStep bytes spec label (#[true, false, false, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩], f1.size) =
      .ok (.yield (#[true, true, false, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩],
        (f1 ++ f2).size)) := by
    simpa [ByteArray.size_append] using step2
  have hstep3' : strictStep bytes spec label (#[true, true, false, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩],
      (f1 ++ f2).size) =
      .ok (.yield (#[true, true, true, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩],
        (f1 ++ f2 ++ f3).size)) := by
    simpa [ByteArray.size_append] using step3
  have hstep4' : strictStep bytes spec label (#[true, true, true, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
        ⟨3, .lengthDelimited, s3.toUTF8⟩],
      (f1 ++ f2 ++ f3).size) =
      .ok (.yield (#[true, true, true, true, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩,
          ⟨4, .varint, encodeVarint ByteArray.empty v4.toUInt64⟩],
        (f1 ++ f2 ++ f3 ++ f4).size)) := by
    simpa [ByteArray.size_append] using step4
  have hstep5' : strictStep bytes spec label (#[true, true, true, true, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
        ⟨3, .lengthDelimited, s3.toUTF8⟩,
        ⟨4, .varint, encodeVarint ByteArray.empty v4.toUInt64⟩],
      (f1 ++ f2 ++ f3 ++ f4).size) =
      .ok (.yield (#[true, true, true, true, true],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩,
          ⟨4, .varint, encodeVarint ByteArray.empty v4.toUInt64⟩,
          ⟨5, .lengthDelimited, b5⟩],
        bytes.size)) := by
    simpa [bytes, ByteArray.size_append] using step5
  rw [decodeStrict_false_eq bytes spec (· ≤ 4) maxBytes label hsize]
  have hspecsz : spec.size = 5 := rfl
  rw [hspecsz]
  simp only [forIn_range5, List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure,
    hstep1', hstep2', hstep3', hstep4', hstep5', beq_self_eq_true, ↓reduceIte]
  rfl

end Hydra.Transport.Proto.WireRoundtrip
