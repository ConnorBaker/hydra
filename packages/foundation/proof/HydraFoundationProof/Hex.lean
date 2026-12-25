module

public import HydraFoundation.Hex
import all HydraFoundation.Hex

/-! Canonical byte identities cannot alias under lowercase hex encoding,
and `decode` is a left inverse to `encode`. -/

public section

namespace Hydra.Hex

private def push (s : String) (b : UInt8) : String :=
  (s.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))

private def chars : List UInt8 → List Char
  | [] => []
  | b :: bs => hexDigit (b.toNat / 16) :: hexDigit (b.toNat % 16) :: chars bs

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
        bs bs.size (Nat.le_refl _) n (i + 1) (push s bs[i])).run.toList = _
    rw [ih (i + 1) _ (by omega)]
    simp [push, chars, String.toList_push]
    exact ⟨rfl, rfl⟩

private theorem encode_toList (bs : ByteArray) :
    (encode bs).toList = chars bs.data.toList := by
  change (bs.foldl push "").toList = _
  unfold ByteArray.foldl ByteArray.foldlM
  rw [dite_eq_left (Nat.le_refl bs.size)]
  simpa using pairs bs bs.size 0 "" (by simp)

private theorem digits {a b : Nat} (ha : a < 16) (hb : b < 16) (same : hexDigit a = hexDigit b) :
    a = b := by
  have distinct : ∀ i j : Fin 16, hexDigit i.val = hexDigit j.val → i.val = j.val := by decide
  exact distinct ⟨a, ha⟩ ⟨b, hb⟩ same

private theorem readHexDigit_hexDigit {n : Nat} (hn : n < 16) :
    readHexDigit (hexDigit n) = some n := by
  have round : ∀ i : Fin 16, readHexDigit (hexDigit i.val) = some i.val := by decide
  exact round ⟨n, hn⟩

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
      have high := digits (a := a.toNat / 16) (b := b.toNat / 16) (by omega) (by omega) same.1
      have low := digits (a := a.toNat % 16) (b := b.toNat % 16) (by omega) (by omega) same.2.1
      have eq : a = b := UInt8.toNat_inj.mp (by omega)
      rw [eq, ih same.2.2]

private theorem decodeHex_chars (bs : List UInt8) (acc : ByteArray) :
    decodeHex (chars bs) acc = some (bs.foldl ByteArray.push acc) := by
  induction bs generalizing acc with
  | nil => simp [chars, decodeHex]
  | cons b bs ih =>
    have hb := b.toNat_lt
    have hi : readHexDigit (hexDigit (b.toNat / 16)) = some (b.toNat / 16) :=
      readHexDigit_hexDigit (by omega)
    have lo : readHexDigit (hexDigit (b.toNat % 16)) = some (b.toNat % 16) :=
      readHexDigit_hexDigit (by omega)
    have byteEq : UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) = b :=
      UInt8.toNat_inj.mp (by simp; omega)
    simp only [chars, decodeHex, Bind.bind, Option.bind, hi, lo, byteEq, List.foldl_cons]
    exact ih (acc.push b)

/-- Equal hexadecimal encodings require equal inputs, regardless of byte length. -/
theorem encode_injective {a b : ByteArray}
    (same : encode a = encode b) : a = b := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  apply chars_inj
  rw [← encode_toList, ← encode_toList, same]

/-- Decoding a canonical lowercase hexadecimal encoding recovers the original bytes. -/
theorem decode_encode (bytes : ByteArray) :
    decode (encode bytes) = some bytes := by
  have fold_push : ∀ (ls : List UInt8) (acc : Array UInt8),
      (ls.foldl ByteArray.push ⟨acc⟩).data = acc ++ ls.toArray := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      change (bs.foldl ByteArray.push ⟨acc.push b⟩).data = acc ++ (b :: bs).toArray
      rw [ih (acc.push b)]
      simp
  rw [decode, encode_toList, decodeHex_chars]
  congr 1
  apply ByteArray.ext
  have := fold_push bytes.data.toList #[]
  rw [show ByteArray.empty = ⟨#[]⟩ from rfl]
  simpa using this

end Hydra.Hex
