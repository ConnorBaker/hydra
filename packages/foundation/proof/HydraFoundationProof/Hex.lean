module

public import HydraFoundation.Hex
import all HydraFoundation.Hex

/-! Canonical byte identities cannot alias under lowercase hex encoding. -/

public section

namespace Hydra.Hex

private def digit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))

private def push (s : String) (b : UInt8) : String :=
  (s.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))

private def chars : List UInt8 → List Char
  | [] => []
  | b :: bs => digit (b.toNat / 16) :: digit (b.toNat % 16) :: chars bs

private theorem pairs (bs : ByteArray) (fuel i : Nat) (s : String) (size : i + fuel = bs.size) :
    (ByteArray.foldlM.loop (m := Id) (fun t b => pure (push t b))
      bs bs.size (Nat.le_refl _) fuel i s).run.toList = s.toList ++ chars (bs.data.toList.drop i) := by
  induction fuel generalizing i s with
  | zero =>
    simp only [Nat.add_zero] at size
    subst i
    rw [ByteArray.foldlM.loop, dite_eq_right (by omega)]
    rw [List.drop_eq_nil_of_le (by simp)]
    simp [chars]
  | succ n ih =>
    have lt : i < bs.size := by omega
    rw [ByteArray.foldlM.loop, dite_eq_left lt, List.drop_eq_getElem_cons (by simpa using lt),
      Array.getElem_toList]
    change (ByteArray.foldlM.loop (m := Id) (fun t b => pure (push t b))
        bs bs.size (Nat.le_refl _) n (i+1) (push s bs[i])).run.toList = _
    rw [ih (i+1) _ (by omega)]
    simp [push, chars, String.toList_push]
    exact ⟨rfl, rfl⟩

private theorem digits {a b : Nat} (ha : a < 16) (hb : b < 16) (same : digit a = digit b) :
    a = b := by
  have distinct : ∀ i j : Fin 16, digit i.val = digit j.val → i.val = j.val := by decide
  exact distinct ⟨a, ha⟩ ⟨b, hb⟩ same

private theorem chars_inj {as bs : List UInt8} (same : chars as = chars bs) : as = bs := by
  fun_induction chars as generalizing bs with
  | case1 => cases bs <;> simp_all [chars]
  | case2 a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [chars, List.cons.injEq] at same
      have := a.toNat_lt
      have := b.toNat_lt
      have high := digits (a:=a.toNat / 16) (b:=b.toNat / 16) (by omega) (by omega) same.1
      have low := digits (a:=a.toNat % 16) (b:=b.toNat % 16) (by omega) (by omega) same.2.1
      have eq : a = b := UInt8.toNat_inj.mp (by omega)
      rw [eq, ih same.2.2]

/-- Equal hexadecimal encodings require equal inputs, regardless of byte length. -/
theorem encode_injective {a b : ByteArray}
    (same : encode a = encode b) : a = b := by
  have text (bs : ByteArray) :
      (encode bs).toList = chars bs.data.toList := by
    change (bs.foldl push "").toList = _
    unfold ByteArray.foldl ByteArray.foldlM
    rw [dite_eq_left (Nat.le_refl bs.size)]
    simpa using pairs bs bs.size 0 "" (by simp)
  apply ByteArray.ext
  apply Array.toList_inj.mp
  apply chars_inj
  rw [← text, ← text, same]

end Hydra.Hex
