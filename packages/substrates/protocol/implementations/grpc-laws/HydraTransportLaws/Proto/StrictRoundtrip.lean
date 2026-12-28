module

public import HydraTransport.Proto.Strict
import all HydraTransport.Proto.Strict
import Std.Data.String.ToNat
import all Init.Data.Nat.ToString
import all Init.Data.String.Basic

/-! Round-trip laws for `Hydra.Transport.Proto.Strict` canonical integer decoders. -/

namespace Hydra.Transport.Proto.WireRoundtrip

/-- Canonical decimal identifiers recover the exact natural number. -/
public theorem canonicalNat_toString (n : Nat) (label : String) :
    Strict.canonicalNat (toString n) label = .ok n := by
  simp only [Strict.canonicalNat, Nat.toString_eq_repr, Nat.toNat?_repr, beq_self_eq_true, ↓reduceIte]
  rfl

/-- Any `UInt64` formatted with `toString` round-trips through `Strict.canonicalUInt64`. -/
public theorem canonicalUInt64_toString (n : UInt64) (label : String := "identifier") :
    Strict.canonicalUInt64 (toString n) label = .ok n := by
  have hcanon : Strict.canonicalNat (toString n) label = .ok n.toNat :=
    canonicalNat_toString n.toNat label
  unfold Strict.canonicalUInt64
  rw [hcanon]
  simp only [bind, Except.bind, n.toNat_lt, ↓reduceDIte]
  rw [show UInt64.ofNatLT n.toNat n.toNat_lt = n from UInt64.toNat_inj.mp (UInt64.toNat_ofNatLT)]
  rfl

/-- Decimal naturals are never the omitted default for a text field. -/
public theorem toString_nat_isEmpty (n : Nat) : (toString n).isEmpty = false := by
  have hpos : 0 < n.repr.length := Nat.length_repr_pos
  exact Bool.eq_false_iff.mpr fun h => by rw [show n.repr = "" from String.isEmpty_iff.mp h] at hpos; simp at hpos

/-- Decimal rendering of any `UInt64` is non-empty. -/
public theorem toString_uint64_isEmpty (n : UInt64) : (toString n).isEmpty = false :=
  toString_nat_isEmpty n.toNat

public theorem decimal_utf8ByteSize_eq_length (m : Nat) :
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

end Hydra.Transport.Proto.WireRoundtrip
