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
  encodeBool encodeBytes encodeKey encodeString encodeUInt32 encodeVarint fieldBytes? fieldString? fieldUInt32?)

/-! ### `ByteArray` and `Bytes.Slice` helpers -/

public theorem varint_grows (acc : ByteArray) (n : UInt64) :
    acc.size < (encodeVarint acc n).size := by
  fun_induction encodeVarint <;> simp_all only [ByteArray.size_push] <;> omega

private theorem encodeVarint_append_acc (pre acc : ByteArray) (v : UInt64) :
    encodeVarint (pre ++ acc) v = pre ++ encodeVarint acc v := by
  have push (a : ByteArray) (b : UInt8) : (pre ++ a).push b = pre ++ a.push b := by
    ext1; simp only [ByteArray.data_push, ByteArray.data_append, Array.append_push]
  fun_induction encodeVarint acc v
  · rename_i _ n small
    rw [encodeVarint, dite_eq_left small, push]
  · rename_i _ n _ large ih
    rw [encodeVarint, dite_eq_right large, push, ih]

/-- `encodeVarint` appends the standalone encoding of `v` to `acc`. -/
public theorem encodeVarint_eq_append (acc : ByteArray) (v : UInt64) :
    encodeVarint acc v = acc ++ encodeVarint ByteArray.empty v := by
  simpa only [ByteArray.append_empty] using encodeVarint_append_acc acc ByteArray.empty v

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
  unfold encodeBytes Bytes.Pool.pushBytes; dsimp only
  rw [encodeVarint_eq_append, encodeKey_eq_append,
    encodeVarint_eq_append (encodeKey ByteArray.empty field .lengthDelimited)]
  simp only [ByteArray.append_assoc]

public theorem encodeString_eq_append (acc : ByteArray) (field : Nat) (s : String) :
    encodeString acc field s = acc ++ encodeString ByteArray.empty field s :=
  encodeBytes_eq_append acc field s.toUTF8

public theorem encodeUInt32_eq_append (acc : ByteArray) (field : Nat) (v : UInt32) :
    encodeUInt32 acc field v = acc ++ encodeUInt32 ByteArray.empty field v := by
  unfold encodeUInt32
  rw [encodeVarint_eq_append, encodeKey_eq_append,
    encodeVarint_eq_append (encodeKey ByteArray.empty field .varint)]
  simp only [ByteArray.append_assoc]

public theorem encodeBool_eq_append (acc : ByteArray) (field : Nat) (v : Bool) :
    encodeBool acc field v = acc ++ encodeBool ByteArray.empty field v :=
  encodeUInt32_eq_append acc field (if v then 1 else 0)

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

public theorem slice_get?_mid (pre : ByteArray) (b : UInt8) (post : ByteArray) :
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

public theorem extract_mid (pre mid post : ByteArray) :
    (pre ++ mid ++ post).extract pre.size (pre.size + mid.size) = mid := by
  calc
    (pre ++ mid ++ post).extract pre.size (pre.size + mid.size)
      = (pre ++ (mid ++ post)).extract (pre.size + 0) (pre.size + mid.size) := by
          rw [ByteArray.append_assoc, Nat.add_zero]
    _ = (mid ++ post).extract 0 mid.size := ByteArray.extract_append_size_add
    _ = mid := ByteArray.extract_append_eq_left rfl

/-- Under the cursor bound both parsers copy the same bytes, including at EOF. -/
public theorem slice_sub_extract {b : ByteArray} {i n : Nat} (fits : i + n ≤ b.size) :
    ((Bytes.Slice.ofByteArray b).sub i n).toByteArray = b.extract i (i + n) := by
  simp only [Bytes.Slice.sub, Bytes.Slice.toByteArray, Bytes.Slice.ofByteArray, Nat.zero_add,
    Nat.min_eq_right fits]
  split
  · rename_i h; rw [show i = b.size by omega, show b.size + n = b.size by omega]
  · rfl

private theorem slice_sub_mid (pre mid post : ByteArray) :
    ((Bytes.Slice.ofByteArray (pre ++ mid ++ post)).sub pre.size mid.size).toByteArray = mid := by
  rw [slice_sub_extract (by simp only [ByteArray.size_append]; omega), extract_mid]

public theorem slice_size_ofByteArray (b : ByteArray) :
    (Bytes.Slice.ofByteArray b).size = b.size := by
  simp [Bytes.Slice.size, Bytes.Slice.ofByteArray]

/-! ### `decodeVarint` round-trip -/

private theorem shift_step_eq (v shift : UInt64) (hshift : shift.toNat + 7 < 64) :
    ((v &&& 0x7f) <<< shift) ||| ((v >>> 7) <<< (shift + 7)) = v <<< shift := by
  have lt : (7 : UInt64).toNat + shift.toNat < 64 := Nat.add_comm _ _ ▸ hshift
  rw [UInt64.add_comm shift, UInt64.shiftLeft_add_of_toNat_lt lt, ← UInt64.shiftLeft_or, UInt64.or_comm]
  suffices (v >>> 7) <<< 7 ||| v &&& 0x7f = v by rw [this]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_and]
  change ((v.toNat >>> 7) <<< 7) % 2^64 ||| (v.toNat &&& (2^7 - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show (v.toNat >>> 7) <<< 7 < 2^64 by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; have := v.toNat_lt; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt v.toNat (Nat.two_pow_pos 7)), Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem low7_toUInt64_small (v : UInt64) (hsmall : v < 0x80) :
    (v.toUInt8 &&& 0x80) = 0 ∧ (v.toUInt8.toUInt64 &&& 0x7f) = v := by
  have hlt : v.toNat < 128 := UInt64.lt_iff_toNat_lt.mp hsmall
  have low : v.toUInt8 &&& 0x7f = v.toUInt8 := by
    apply UInt8.toNat_inj.mp; rw [UInt8.toNat_and, UInt64.toNat_toUInt8]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) (by omega)
  constructor
  · conv => lhs; lhs; rw [← low]
    rw [UInt8.and_assoc]; exact UInt8.and_zero
  · rw [show (0x7f : UInt64) = (0x7f : UInt8).toUInt64 from rfl, ← UInt8.toUInt64_and, low]
    apply UInt64.toNat_inj.mp; rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]; omega

private theorem cont_byte_props (v : UInt64) :
    let b := (v.toUInt8 &&& 0x7f) ||| 0x80
    (b &&& 0x80) ≠ 0 ∧ (b.toUInt64 &&& 0x7f) = (v &&& 0x7f) := by
  dsimp only
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    rw [UInt8.toNat_and, UInt8.toNat_or, Nat.and_or_distrib_right] at this
    exact absurd (Nat.or_eq_zero_iff.mp this).2 (by decide)
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64, UInt8.toNat_or, UInt8.toNat_and,
      UInt64.toNat_toUInt8, UInt64.toNat_and, Nat.and_or_distrib_right]
    change (v.toNat % 256 &&& (2^7 - 1)) &&& (2^7 - 1) ||| 0 = v.toNat &&& (2^7 - 1)
    simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.or_zero]; omega

/-- A ten-byte read consumes seven bits of shift per byte of fuel. On a
continuation there must be another byte, so the next shift is at most 63. -/
private theorem decodeVarintGo_encodeVarint (fuel : Nat) (v : UInt64)
    (pre post : ByteArray) (shift acc : UInt64)
    (budget : shift.toNat + 7 * fuel = 70)
    (fits : v.toNat < 128 ^ fuel) (pos : 0 < fuel) :
    decodeVarintGo fuel (Bytes.Slice.ofByteArray (encodeVarint pre v ++ post)) pre.size shift acc =
      .ok (acc ||| (v <<< shift), (encodeVarint pre v).size) := by
  induction fuel generalizing v pre shift acc with
  | zero => omega
  | succ fuel ih =>
    rw [encodeVarint]
    split
    · rename_i small
      obtain ⟨flag, value⟩ := low7_toUInt64_small v small
      rw [decodeVarintGo, slice_get?_mid]; dsimp only; rw [value, flag, ite_eq_left (by decide), ByteArray.size_push]
    · rename_i large
      let b := (v.toUInt8 &&& 0x7f) ||| 0x80
      have get : (Bytes.Slice.ofByteArray (encodeVarint (pre.push b) (v >>> 7) ++ post)).get? pre.size = some b := by
        rw [encodeVarint_eq_append, ByteArray.append_assoc, slice_get?_mid]
      obtain ⟨flag, value⟩ := cont_byte_props v
      have more : 0 < fuel := by
        cases fuel with
        | zero => exact absurd (UInt64.lt_iff_toNat_lt.mpr fits) large
        | succ => omega
      have lt : shift.toNat + 7 < 64 := by omega
      have next : (shift + 7).toNat = shift.toNat + 7 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change shift.toNat + 7 < 2^64; omega)
      have fits' : (v >>> 7).toNat < 128 ^ fuel := by
        rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        exact Nat.pow_succ 128 fuel ▸ fits
      rw [decodeVarintGo, get]; dsimp only
      rw [value, ite_eq_right (by exact fun h => flag (beq_iff_eq.mp h)), ← ByteArray.size_push (b := b),
        ih _ _ (shift + 7) _ (by rw [next]; omega) fits' more, UInt64.or_assoc, shift_step_eq v shift lt]

/-- Round-trip law for `Proto.Wire.decodeVarint` over `Proto.Wire.encodeVarint`
with arbitrary prefix and suffix bytes. -/
public theorem decodeVarint_encodeVarint (v : UInt64) (pre post : ByteArray) :
    decodeVarint (Bytes.Slice.ofByteArray (encodeVarint pre v ++ post)) pre.size =
      .ok (v, (encodeVarint pre v).size) := by
  unfold decodeVarint
  have h := decodeVarintGo_encodeVarint 10 v pre post 0 0 (by decide)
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

public theorem readUInt64_encodeVarint (v : UInt64)
    (pre post : ByteArray) (label : String := "protobuf") :
    Strict.readUInt64
      (Bytes.Slice.ofByteArray (pre ++ encodeVarint ByteArray.empty v ++ post))
      pre.size label =
      .ok (v, pre.size + (encodeVarint ByteArray.empty v).size) := by
  unfold Strict.readUInt64
  rw [decodeVarint_append v pre post]
  simp only [bind, Except.bind, Nat.add_sub_cancel_left, slice_sub_mid, beq_self_eq_true, ↓reduceIte]
  rfl

/-- `Strict.readBool` round-trips canonical single-byte boolean varints (`0` or `1`). -/
public theorem readBool_encodeVarint (v : Bool)
    (pre post : ByteArray) (label : String := "protobuf") :
    Strict.readBool
      (Bytes.Slice.ofByteArray
        (pre ++ encodeVarint ByteArray.empty (if v then (1 : UInt32) else 0).toUInt64 ++ post))
      pre.size label =
      .ok ((if v then (1 : UInt32) else 0).toUInt64,
        pre.size + (encodeVarint ByteArray.empty (if v then (1 : UInt32) else 0).toUInt64).size) := by
  unfold Strict.readBool
  rw [decodeVarint_append _ pre post]
  have hle : ((if v then (1 : UInt32) else 0).toUInt64).toNat ≤ 1 := by cases v <;> decide
  simp only [bind, Except.bind, Nat.add_sub_cancel_left, slice_sub_mid, hle, decide_true,
    Bool.true_and, beq_self_eq_true, ↓reduceIte]
  rfl

/-! ### Key decoding and `decodeFieldsAux` step lemmas -/

public theorem key_decode_parts (field : Nat) (hf : field < 2 ^ 29) (wt : WireType) :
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

/-! These equations use successes of the actual varint reads, not canonical
encodings. They apply both to round trips and to arbitrary strict input. -/

private theorem varint_start {s : Bytes.Slice} {pos start : Nat} {key : UInt64}
    (h : decodeVarint s pos = .ok (key, start)) : pos < s.size := by
  apply Decidable.byContradiction; intro hbad
  have hg : s.get? pos = none := by simp [Bytes.Slice.get?, hbad]
  change decodeVarintGo (9+1) _ _ _ _ = _ at h
  rw [decodeVarintGo, hg] at h; cases h

private theorem wire_key_parts (key : UInt64) :
    (key >>> 3).toNat = key.toNat / 8 ∧ (key &&& 7).toNat = key.toNat % 8 := by
  constructor
  · rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  · rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3

public theorem decodeFieldsAux_varint {s : Bytes.Slice} {pos start finish : Nat} {key v : UInt64}
    (h : decodeVarint s pos = .ok (key, start)) (wire : key.toNat % 8 = 0)
    (hv : decodeVarint s start = .ok (v, finish)) (out : Array Field) :
    decodeFieldsAux s pos out = decodeFieldsAux s finish
      (out.push ⟨key.toNat / 8, .varint, encodeVarint ByteArray.empty v⟩) := by
  obtain ⟨hn, hw⟩ := wire_key_parts key
  rw [decodeFieldsAux, dite_eq_left (varint_start h)]
  split
  · rename_i _ hbad; rw [h] at hbad; cases hbad
  · rename_i _ _ hkey; rw [h] at hkey; cases hkey
    simp only [hn, hw, wire, show ¬(0 > 5) by decide, ↓reduceIte]
    split
    · rename_i _ hbad; rw [hv] at hbad; cases hbad
    · rename_i _ _ hp; rw [hv] at hp; cases hp; rfl

public theorem decodeFieldsAux_lengthDelimited {s : Bytes.Slice} {pos start next : Nat} {key len : UInt64}
    (h : decodeVarint s pos = .ok (key, start)) (wire : key.toNat % 8 = 2)
    (hv : decodeVarint s start = .ok (len, next)) (bound : next + len.toNat ≤ s.size) (out : Array Field) :
    decodeFieldsAux s pos out = decodeFieldsAux s (next + len.toNat)
      (out.push ⟨key.toNat / 8, .lengthDelimited, (s.sub next len.toNat).toByteArray⟩) := by
  obtain ⟨hn, hw⟩ := wire_key_parts key
  rw [decodeFieldsAux, dite_eq_left (varint_start h)]
  split
  · rename_i _ hbad; rw [h] at hbad; cases hbad
  · rename_i _ _ hkey; rw [h] at hkey; cases hkey
    simp only [hn, hw, wire, show ¬(2 > 5) by decide, ↓reduceIte]
    split
    · rename_i _ hbad; rw [hv] at hbad; cases hbad
    · rename_i _ _ hp; rw [hv] at hp; cases hp; rw [ite_eq_right (Nat.not_lt_of_le bound)]

public theorem decodeFieldsAux_fixed {s : Bytes.Slice} {pos start width : Nat} {key : UInt64}
    (h : decodeVarint s pos = .ok (key, start))
    (wire : key.toNat % 8 = 1 ∧ width = 8 ∨ key.toNat % 8 = 5 ∧ width = 4)
    (bound : start + width ≤ s.size) (out : Array Field) :
    ∃ f : Field, f.number = key.toNat / 8 ∧
      decodeFieldsAux s pos out = decodeFieldsAux s (start + width) (out.push f) := by
  obtain ⟨hn, hw⟩ := wire_key_parts key
  rw [decodeFieldsAux, dite_eq_left (varint_start h)]
  split
  · rename_i _ hbad; rw [h] at hbad; cases hbad
  · rename_i _ _ hkey; rw [h] at hkey; cases hkey
    rcases wire with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
      simp only [hn, hw, w, show ¬(1 > 5) by decide, show ¬(5 > 5) by decide, ↓reduceIte, Nat.not_lt_of_le bound] <;>
      exact ⟨_, rfl, rfl⟩

private theorem readKey (field : Nat) (hf : field < 2 ^ 29) (wt : WireType)
    (pre tail : ByteArray) :
    let key := ((field <<< 3) + wt.toNat).toUInt64
    let bytes := encodeKey ByteArray.empty field wt
    decodeVarint (Bytes.Slice.ofByteArray (pre ++ bytes ++ tail)) pre.size =
      .ok (key, pre.size + bytes.size) ∧ key.toNat / 8 = field ∧ key.toNat % 8 = wt.toNat := by
  obtain ⟨hn, hw, _⟩ := key_decode_parts field hf wt
  obtain ⟨hn', hw'⟩ := wire_key_parts ((field <<< 3) + wt.toNat).toUInt64
  exact ⟨decodeVarint_append _ pre tail, hn'.symm.trans hn, hw'.symm.trans hw⟩

/-- One `decodeFieldsAux` step across an `encodeUInt64` field. -/
public theorem decodeFieldsAux_step_uint64 (field : Nat) (hf : field < 2 ^ 29)
    (v : UInt64) (pre post : ByteArray) (out : Array Field) :
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeVarint (encodeKey ByteArray.empty field .varint) v ++ post))
      pre.size out =
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeVarint (encodeKey ByteArray.empty field .varint) v ++ post))
      (pre.size + (encodeVarint (encodeKey ByteArray.empty field .varint) v).size)
      (out.push ⟨field, .varint, encodeVarint ByteArray.empty v⟩) := by
  let keyBytes := encodeKey ByteArray.empty field .varint
  let valBytes := encodeVarint ByteArray.empty v
  have henc : encodeVarint keyBytes v = keyBytes ++ valBytes := encodeVarint_eq_append keyBytes v
  have hdec2 : decodeVarint (Bytes.Slice.ofByteArray ((pre ++ keyBytes) ++ valBytes ++ post))
      (pre.size + keyBytes.size) = .ok (v, pre.size + keyBytes.size + valBytes.size) := by
    simpa only [ByteArray.size_append] using decodeVarint_append v (pre ++ keyBytes) post
  have hsz : pre.size + (encodeVarint keyBytes v).size = pre.size + keyBytes.size + valBytes.size := by
    rw [henc, ByteArray.size_append]; omega
  rw [show pre ++ encodeVarint keyBytes v ++ post = pre ++ keyBytes ++ (valBytes ++ post) by
    rw [henc]; simp only [ByteArray.append_assoc]]
  obtain ⟨hk, hn, hw⟩ := readKey field hf .varint pre (valBytes ++ post)
  rw [ByteArray.append_assoc] at hdec2
  rw [decodeFieldsAux_varint hk hw hdec2, hn, hsz]

/-- One `decodeFieldsAux` step across an `encodeUInt32` field. -/
public theorem decodeFieldsAux_step_uint32 (field : Nat) (hf : field < 2 ^ 29)
    (v : UInt32) (pre post : ByteArray) (out : Array Field) :
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeUInt32 ByteArray.empty field v ++ post))
      pre.size out =
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeUInt32 ByteArray.empty field v ++ post))
      (pre.size + (encodeUInt32 ByteArray.empty field v).size)
      (out.push ⟨field, .varint, encodeVarint ByteArray.empty v.toUInt64⟩) :=
  decodeFieldsAux_step_uint64 field hf v.toUInt64 pre post out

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
  let keyBytes := encodeKey ByteArray.empty field .lengthDelimited
  let lenBytes := encodeVarint ByteArray.empty b.size.toUInt64
  have henc : encodeBytes ByteArray.empty field b = keyBytes ++ lenBytes ++ b := by
    unfold encodeBytes Bytes.Pool.pushBytes; exact congrArg (· ++ b) (encodeVarint_eq_append keyBytes _)
  have hdec2 : decodeVarint (Bytes.Slice.ofByteArray ((pre ++ keyBytes) ++ lenBytes ++ (b ++ post)))
      (pre.size + keyBytes.size) =
      .ok (b.size.toUInt64, pre.size + keyBytes.size + lenBytes.size) := by
    simpa only [ByteArray.size_append] using decodeVarint_append b.size.toUInt64 (pre ++ keyBytes) (b ++ post)
  have hlen : b.size.toUInt64.toNat = b.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hb]
  have hfit : ¬(pre.size + keyBytes.size + lenBytes.size + b.size >
      (Bytes.Slice.ofByteArray ((pre ++ keyBytes ++ lenBytes) ++ b ++ post)).size) := by
    rw [slice_size_ofByteArray]; simp only [ByteArray.size_append]; omega
  have hsub : ((Bytes.Slice.ofByteArray ((pre ++ keyBytes ++ lenBytes) ++ b ++ post)).sub
      (pre.size + keyBytes.size + lenBytes.size) b.size).toByteArray = b := by
    simpa only [ByteArray.size_append] using slice_sub_mid (pre ++ keyBytes ++ lenBytes) b post
  have hsz : pre.size + (encodeBytes ByteArray.empty field b).size =
      pre.size + keyBytes.size + lenBytes.size + b.size := by
    rw [henc, ByteArray.size_append, ByteArray.size_append]; omega
  rw [show pre ++ encodeBytes ByteArray.empty field b ++ post = pre ++ keyBytes ++ (lenBytes ++ b ++ post) by
    rw [henc]; simp only [ByteArray.append_assoc]]
  obtain ⟨hk, hn, hw⟩ := readKey field hf .lengthDelimited pre (lenBytes ++ b ++ post)
  simp only [ByteArray.append_assoc] at hk hdec2 hfit hsub ⊢
  rw [decodeFieldsAux_lengthDelimited hk hw hdec2 (by rw [hlen]; exact Nat.le_of_not_lt hfit),
    hn, hlen, hsub, hsz]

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

/-- `encodeUInt64`-style varint field splits cleanly off an accumulator. -/
public theorem encodeUInt64_eq_append (acc : ByteArray) (field : Nat) (v : UInt64) :
    encodeVarint (encodeKey acc field .varint) v =
      acc ++ encodeVarint (encodeKey ByteArray.empty field .varint) v := by
  rw [encodeVarint_eq_append, encodeKey_eq_append,
    encodeVarint_eq_append (encodeKey ByteArray.empty field .varint), ByteArray.append_assoc]

/-- One `decodeFieldsAux` step across an `encodeBool` field. -/
public theorem decodeFieldsAux_step_bool (field : Nat) (hf : field < 2 ^ 29)
    (v : Bool) (pre post : ByteArray) (out : Array Field) :
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeBool ByteArray.empty field v ++ post))
      pre.size out =
    decodeFieldsAux
      (Bytes.Slice.ofByteArray (pre ++ encodeBool ByteArray.empty field v ++ post))
      (pre.size + (encodeBool ByteArray.empty field v).size)
      (out.push ⟨field, .varint, encodeVarint ByteArray.empty (if v then (1 : UInt32) else 0).toUInt64⟩) :=
  decodeFieldsAux_step_uint32 field hf (if v then 1 else 0) pre post out

/-! ### Field-lookup characterizations -/

public theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, String.fromUTF8, s.isValidUTF8]

private theorem field_match_false (f : Field) (n : Nat) (wt : WireType)
    (hne : f.number ≠ n ∨ f.wireType ≠ wt) :
    (f.number == n && f.wireType == wt) = false := by
  rcases hne with h | h
  · simp [beq_false_of_ne h]
  · have : (f.wireType == wt) = false := by
      cases h1 : f.wireType <;> cases h2 : wt <;> first | exact absurd (h1.trans h2.symm) h | decide
    simp [this]

public theorem fieldBytes?_cons_match (f : Field) (rest : List Field) (n : Nat)
    (hn : f.number = n) (hwt : f.wireType = .lengthDelimited) :
    fieldBytes? ⟨f :: rest⟩ n = some f.payload := by
  have heq : (WireType.lengthDelimited == WireType.lengthDelimited) = true := by decide
  unfold fieldBytes?; rw [← Array.forIn_toList, List.forIn_cons]
  simp [hn, hwt, heq, bind, pure, Id.run]

public theorem fieldBytes?_cons_skip (f : Field) (rest : List Field) (n : Nat)
    (hne : f.number ≠ n ∨ f.wireType ≠ .lengthDelimited) :
    fieldBytes? ⟨f :: rest⟩ n = fieldBytes? ⟨rest⟩ n := by
  unfold fieldBytes?; rw [← Array.forIn_toList, ← Array.forIn_toList, List.forIn_cons]
  simp [field_match_false f n .lengthDelimited hne, Id.run]

public theorem fieldBytes?_nil (n : Nat) : fieldBytes? #[] n = none := rfl

public theorem fieldString?_cons_match_utf8 (f : Field) (rest : List Field) (n : Nat) (s : String)
    (hn : f.number = n) (hwt : f.wireType = .lengthDelimited) (hp : f.payload = s.toUTF8) :
    fieldString? ⟨f :: rest⟩ n = some s := by
  have heq : (WireType.lengthDelimited == WireType.lengthDelimited) = true := by decide
  unfold fieldString?; rw [← Array.forIn_toList, List.forIn_cons]
  simp only [hn, hwt, hp, heq, beq_self_eq_true, Bool.and_self, fromUTF8?_toUTF8, Option.getD_some,
    ↓reduceIte, bind, pure, Id.run]

public theorem fieldString?_cons_skip (f : Field) (rest : List Field) (n : Nat)
    (hne : f.number ≠ n ∨ f.wireType ≠ .lengthDelimited) :
    fieldString? ⟨f :: rest⟩ n = fieldString? ⟨rest⟩ n := by
  unfold fieldString?; rw [← Array.forIn_toList, ← Array.forIn_toList, List.forIn_cons]
  simp [field_match_false f n .lengthDelimited hne, Id.run]

public theorem fieldString?_nil (n : Nat) : fieldString? #[] n = none := rfl

public theorem fieldUInt32?_cons_match_encoded (f : Field) (rest : List Field) (n : Nat) (v : UInt32)
    (hn : f.number = n) (hwt : f.wireType = .varint)
    (hp : f.payload = encodeVarint ByteArray.empty v.toUInt64) :
    fieldUInt32? ⟨f :: rest⟩ n = some v := by
  have heq : (WireType.varint == WireType.varint) = true := by decide
  have hd : decodeVarint (Bytes.Slice.ofByteArray (encodeVarint ByteArray.empty v.toUInt64)) 0 =
      .ok (v.toUInt64, (encodeVarint ByteArray.empty v.toUInt64).size) := by
    simpa using decodeVarint_encodeVarint_empty v.toUInt64
  have hcast : v.toUInt64.toUInt32 = v := UInt32.toNat_inj.mp (by
    rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt v.toNat_lt])
  unfold fieldUInt32?; rw [← Array.forIn_toList, List.forIn_cons]
  simp [hn, hwt, hp, heq, hd, hcast, bind, pure, Id.run]

public theorem fieldUInt32?_cons_skip (f : Field) (rest : List Field) (n : Nat)
    (hne : f.number ≠ n ∨ f.wireType ≠ .varint) :
    fieldUInt32? ⟨f :: rest⟩ n = fieldUInt32? ⟨rest⟩ n := by
  unfold fieldUInt32?; rw [← Array.forIn_toList, ← Array.forIn_toList, List.forIn_cons]
  simp [field_match_false f n .varint hne, Id.run]

public theorem fieldUInt32?_nil (n : Nat) : fieldUInt32? #[] n = none := rfl

end Hydra.Transport.Proto.WireRoundtrip

namespace Hydra.Transport.Grpc.Varint

open Proto.Wire (encodeVarint)
open Hydra.Transport.Proto.WireRoundtrip
open Hydra.Transport.Proto.Strict (readUInt64)

/-- The encoder appends exactly these digits, independent of its accumulator. -/
public theorem encoded (acc : ByteArray) (v : UInt64) :
    (encodeVarint acc v).data.toList = acc.data.toList ++ (encodeVarint ByteArray.empty v).data.toList := by
  rw [encodeVarint_eq_append, ByteArray.data_append, Array.toList_append]

/-- A fitting varint advances the production reader by at most the given
budget. Neither preceding bytes nor a following field affect the read. -/
public theorem bounded (fuel : Nat) (v : UInt64) (fits : v.toNat < 128^fuel)
    (pre post : ByteArray) (positive : 0 < fuel) (label : String := "protobuf") :
    readUInt64 (Bytes.Slice.ofByteArray (encodeVarint pre v ++ post)) pre.size label =
      .ok (v, (encodeVarint pre v).size) ∧ (encodeVarint pre v).size ≤ pre.size + fuel := by
  rw [encodeVarint_eq_append, ByteArray.size_append, readUInt64_encodeVarint _ _ _ label]
  exact ⟨rfl, Nat.add_le_add_left (encodeVarint_empty_size_le_of_lt fuel v fits positive) _⟩

/-- Recover every UInt64 at its original position, leaving the suffix untouched. -/
public theorem read_digits (v : UInt64) (pre post : ByteArray) (label : String := "protobuf") :
    readUInt64 (Bytes.Slice.ofByteArray (encodeVarint pre v ++ post)) pre.size label =
      .ok (v, (encodeVarint pre v).size) :=
  (bounded 10 v (Nat.lt_trans v.toNat_lt (by decide)) pre post (by decide) label).1

/-- The longest UInt64 takes ten bytes. -/
public theorem length_digits (v : UInt64) (pre : ByteArray) :
    (encodeVarint pre v).size ≤ pre.size + 10 :=
  (bounded 10 v (Nat.lt_trans v.toNat_lt (by decide)) pre ByteArray.empty (by decide)).2

end Hydra.Transport.Grpc.Varint
