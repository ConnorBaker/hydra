import Proto.Wire

/-! Consume one unsigned protobuf varint at a time from a bounded message.
The pinned encoder accepts a running accumulator. The inverse leaves the
following fields untouched. -/

namespace Hydra.Transport.Grpc.Varint

open Proto.Wire (encodeVarint)

private def take : Nat → List UInt8 → Option (UInt64 × List UInt8)
  | 0, _ | _, [] => none
  | fuel + 1, byte :: rest =>
    if byte < 128 then some (byte.toUInt64, rest)
    else do
      let (high, tail) ← take fuel rest
      guard (high ≠ 0 ∧ high < 2^57)
      return ((high.toNat * 128 + (byte.toNat - 128)).toUInt64, tail)

/-- Read at most ten bytes, rejecting truncation, overflow and redundant groups. -/
def read := take 10

/-- Bytes emitted by the pinned encoder without a preceding field. -/
def digits (v : UInt64) := (encodeVarint ByteArray.empty v).data.toList

theorem encoded (acc : ByteArray) (v : UInt64) :
    (encodeVarint acc v).data.toList = acc.data.toList ++ digits v := by
  suffices ∃ bytes, ∀ a, (encodeVarint a v).data.toList = a.data.toList ++ bytes by
    obtain ⟨bytes, eq⟩ := this
    simp [digits, eq]
  fun_induction encodeVarint acc v
  · rename_i _ n small
    refine ⟨[n.toUInt8], fun a => ?_⟩
    rw [encodeVarint, dite_eq_left small]
    simp
  · rename_i _ n _ large ih
    obtain ⟨bytes, eq⟩ := ih
    refine ⟨((n.toUInt8 &&& 0x7f) ||| 0x80) :: bytes, fun a => ?_⟩
    rw [encodeVarint, dite_eq_right large, eq]
    simp

private theorem bounded (fuel : Nat) (v : UInt64) (fits : v.toNat < 128^fuel)
    (rest : List UInt8) (positive : 0 < fuel) :
    take fuel (digits v ++ rest) = some (v, rest) ∧ (digits v).length ≤ fuel := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    by_cases small : v < 128
    · have one : digits v = [v.toUInt8] := by
        unfold digits
        rw [encodeVarint, dite_eq_left small]
        simp
      have short : v.toNat < 128 := UInt64.lt_iff_toNat_lt.mp small
      have low : v.toUInt8 < 128 := UInt8.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_toUInt8]
        change v.toNat % 256 < 128
        omega)
      have cast : v.toUInt8.toUInt64 = v := by
        apply UInt64.toNat_inj.mp
        rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
        omega
      simp [one, take, low, cast]
    · let byte := (v.toUInt8 &&& 0x7f) ||| 0x80
      have many : digits v = byte :: digits (v >>> 7) := by
        unfold digits
        rw [encodeVarint, dite_eq_right small, encoded]
        simp [byte, digits]
      have digit : byte.toNat = v.toNat % 128 + 128 := by
        unfold byte
        rw [UInt8.toNat_or, UInt8.toNat_and, UInt64.toNat_toUInt8]
        change ((v.toNat % 256 &&& 2^7 - 1) ||| 2^7) = _
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by decide))]
        omega
      have high : ¬byte < 128 := by
        intro low
        have : byte.toNat < 128 := UInt8.lt_iff_toNat_lt.mp low
        omega
      have shift : (v >>> 7).toNat = v.toNat / 128 := by
        simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have valid : (v >>> 7) ≠ 0 ∧ (v >>> 7) < 2^57 := by
        have ge : 128 ≤ v.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp small)
        have lt := v.toNat_lt
        rw [Ne, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, shift]
        change ¬ v.toNat / 128 = 0 ∧ v.toNat / 128 < 2^57
        omega
      have combined : ((v >>> 7).toNat * 128 + (byte.toNat - 128)).toUInt64 = v := by
        rw [show (v >>> 7).toNat * 128 + (byte.toNat - 128) = v.toNat by omega]
        exact UInt64.ofNat_toNat
      rw [Nat.pow_succ] at fits
      have less : (v >>> 7).toNat < 128^fuel := by
        simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr fits
      have pos : 0 < fuel := by
        cases fuel with
        | zero => simp at fits; exact False.elim (small (UInt64.lt_iff_toNat_lt.mpr fits))
        | succ => omega
      obtain ⟨decoded, length⟩ := ih _ less pos
      simp [many, take, high, decoded, guard, valid, length]
      simp [-UInt64.toNat_shiftRight] at combined
      exact combined

/-- Recover every UInt64 and the exact remaining fields. -/
theorem read_digits (v : UInt64) (rest : List UInt8) :
    read (digits v ++ rest) = some (v, rest) :=
  (bounded 10 v (Nat.lt_trans v.toNat_lt (by decide)) rest (by decide)).1

/-- The longest UInt64 takes ten bytes. -/
theorem length_digits (v : UInt64) : (digits v).length ≤ 10 :=
  (bounded 10 v (Nat.lt_trans v.toNat_lt (by decide)) [] (by decide)).2

end Hydra.Transport.Grpc.Varint
