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

private theorem readHexDigit_isSome_iff (c : Char) :
    (readHexDigit c).isSome = isLowerHexDigit c := by
  unfold readHexDigit isLowerHexDigit
  by_cases hd : c.isDigit
  · simp [hd]
  · by_cases ha : 'a' ≤ c ∧ c ≤ 'f'
    · simp [hd, ha.1, ha.2]
    · by_cases h1 : 'a' ≤ c
      · have h2 : ¬ c ≤ 'f' := fun hf => ha ⟨h1, hf⟩
        simp [hd, h1, h2]
      · simp [hd, h1]

private theorem hexDigit_readHexDigit {c : Char} {n : Nat} (h : readHexDigit c = some n) :
    hexDigit n = c ∧ n < 16 := by
  unfold readHexDigit at h
  by_cases hd : c.isDigit
  · simp only [hd, ↓reduceIte, Option.some.injEq] at h
    subst n
    have hd' : c ≥ '0' ∧ c ≤ '9' := by
      unfold Char.isDigit at hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      exact hd
    have hlo : '0'.toNat ≤ c.toNat := hd'.1
    have hhi : c.toNat ≤ '9'.toNat := hd'.2
    have h0 : '0'.toNat = 48 := rfl
    have h9 : '9'.toNat = 57 := rfl
    refine ⟨?_, by omega⟩
    unfold hexDigit
    have hlt : c.toNat - '0'.toNat < 10 := by omega
    simp only [hlt, ↓reduceIte]
    have heq : '0'.toNat + (c.toNat - '0'.toNat) = c.toNat := by omega
    rw [heq, Char.ofNat_toNat]
  · have hdf : c.isDigit = false := Bool.eq_false_iff.mpr hd
    rw [ite_eq_right (by simp [hdf])] at h
    by_cases ha : 'a' ≤ c ∧ c ≤ 'f'
    · rw [ite_eq_left ha] at h
      simp only [Option.some.injEq] at h
      subst n
      have hlo : 'a'.toNat ≤ c.toNat := ha.1
      have hhi : c.toNat ≤ 'f'.toNat := ha.2
      have ha0 : 'a'.toNat = 97 := rfl
      have hf0 : 'f'.toNat = 102 := rfl
      refine ⟨?_, by omega⟩
      unfold hexDigit
      have hnlt : ¬ (10 + (c.toNat - 'a'.toNat) < 10) := by omega
      simp only [hnlt, ↓reduceIte]
      have heq : 'a'.toNat + (10 + (c.toNat - 'a'.toNat) - 10) = c.toNat := by omega
      rw [heq, Char.ofNat_toNat]
    · rw [ite_eq_right ha] at h
      cases h

private theorem decodeHex_sound (cs : List Char) (acc out : ByteArray)
    (h : decodeHex cs acc = some out) :
    cs.length = 2 * (out.size - acc.size) ∧
      cs.all isLowerHexDigit = true ∧
      out.data.toList = acc.data.toList ++ (out.data.toList.drop acc.size) ∧
      chars (out.data.toList.drop acc.size) = cs := by
  fun_induction decodeHex cs acc with
  | case1 acc =>
    simp only [Option.some.injEq] at h
    subst out
    refine ⟨by simp, rfl, ?_, ?_⟩
    · have : acc.data.toList.drop acc.size = [] :=
        List.drop_eq_nil_of_le (by simp)
      simp [this]
    · have : acc.data.toList.drop acc.size = [] :=
        List.drop_eq_nil_of_le (by simp)
      simp [this, chars]
  | case2 high low rest acc ih =>
    simp only [Bind.bind, Option.bind] at h
    cases hh : readHexDigit high with
    | none => simp [hh] at h
    | some hv =>
      cases hl : readHexDigit low with
      | none => simp [hh, hl] at h
      | some lv =>
        simp only [hh, hl] at h
        obtain ⟨hlen, hall, hpref, hchars⟩ := ih _ _ h
        obtain ⟨hhchar, hlt⟩ := hexDigit_readHexDigit hh
        obtain ⟨hlchar, llt⟩ := hexDigit_readHexDigit hl
        let b : UInt8 := UInt8.ofNat (16 * hv + lv)
        have hbv : b.toNat = 16 * hv + lv := by
          change (16 * hv + lv) % 256 = 16 * hv + lv
          omega
        have hsz : (acc.push b).size = acc.size + 1 := ByteArray.size_push
        have hpush : (acc.push b).data.toList = acc.data.toList ++ [b] := by
          simp [ByteArray.push]
        have hlen_acc : acc.data.toList.length = acc.size := Array.length_toList
        have hlen_out : out.data.toList.length = out.size := Array.length_toList
        have hout_lt : acc.size < out.size := by
          have hlen_le : (acc.push b).data.toList.length ≤ out.data.toList.length := by
            rw [hpref]; simp
          rw [hpush] at hlen_le
          simp only [List.length_append, List.length_singleton] at hlen_le
          omega
        have hdrop_eq : out.data.toList.drop acc.size =
            b :: out.data.toList.drop (acc.size + 1) := by
          have hout_lt_list : acc.size < out.data.toList.length := hlen_out.symm ▸ hout_lt
          have hget : out.data.toList[acc.size]? = some b := by
            rw [hpref, hpush, List.append_assoc]
            simp [hlen_acc]
          have hgi : out.data.toList[acc.size]'hout_lt_list = b := by
            rw [List.getElem?_eq_getElem hout_lt_list] at hget
            exact Option.some.inj hget
          rw [List.drop_eq_getElem_cons hout_lt_list, hgi]
        have hpref' : out.data.toList = acc.data.toList ++ out.data.toList.drop acc.size := by
          calc out.data.toList
              = (acc.push b).data.toList ++ out.data.toList.drop (acc.push b).size := hpref
            _ = (acc.data.toList ++ [b]) ++ out.data.toList.drop (acc.size + 1) := by
                rw [hpush, hsz]
            _ = acc.data.toList ++ (b :: out.data.toList.drop (acc.size + 1)) := by
                rw [List.append_assoc, List.singleton_append]
            _ = acc.data.toList ++ out.data.toList.drop acc.size := by
                rw [← hdrop_eq]
        have hhdigit : isLowerHexDigit high = true := by
          rw [← readHexDigit_isSome_iff, hh]; rfl
        have hldigit : isLowerHexDigit low = true := by
          rw [← readHexDigit_isSome_iff, hl]; rfl
        refine ⟨by rw [hsz] at hlen; simp; omega, by simp [hhdigit, hldigit, hall], hpref', ?_⟩
        rw [hdrop_eq, chars, hbv,
          show (16 * hv + lv) / 16 = hv by omega,
          show (16 * hv + lv) % 16 = lv by omega,
          hhchar, hlchar, show acc.size + 1 = (acc.push b).size from hsz.symm, hchars]
  | case3 _ _ => simp at h

private theorem decodeHex_of_isLowerHex_even (cs : List Char) (acc : ByteArray)
    (heven : cs.length % 2 = 0) (hall : cs.all isLowerHexDigit = true) :
    ∃ out, decodeHex cs acc = some out ∧ out.size = acc.size + cs.length / 2 := by
  fun_induction decodeHex cs acc with
  | case1 acc => exact ⟨acc, rfl, by simp⟩
  | case2 high low rest acc ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hhd, hld, hrest⟩ := hall
    have hhSome : (readHexDigit high).isSome = true := by
      rw [readHexDigit_isSome_iff]; exact hhd
    have hlSome : (readHexDigit low).isSome = true := by
      rw [readHexDigit_isSome_iff]; exact hld
    obtain ⟨hv, hh⟩ := Option.isSome_iff_exists.mp hhSome
    obtain ⟨lv, hl⟩ := Option.isSome_iff_exists.mp hlSome
    have heven' : rest.length % 2 = 0 := by simp at heven; omega
    obtain ⟨out, hout, hsz⟩ := ih _ _ heven' hrest
    refine ⟨out, ?_, ?_⟩
    · simp only [Bind.bind, Option.bind, hh, hl]; exact hout
    · have : (acc.push (UInt8.ofNat (16 * hv + lv))).size = acc.size + 1 :=
        ByteArray.size_push
      simp only [List.length_cons] at hsz ⊢
      omega
  | case3 _ _ => simp at heven

/-- Decoding canonical lowercase hex always re-encodes identically to the input. -/
theorem encode_of_decode {encoded : String} {bytes : ByteArray}
    (h : decode encoded = some bytes) : encode bytes = encoded := by
  obtain ⟨_, _, _, hchars⟩ := decodeHex_sound encoded.toList ByteArray.empty bytes h
  apply String.toList_inj.mp
  rw [encode_toList]
  have hzero : ByteArray.empty.size = 0 := rfl
  simpa [hzero] using hchars

/-- Exact equivalence between `isLowerHex (2 * bytes)` and `decodeExact _ (some bytes)`. -/
theorem isLowerHex_iff_decodeExact (bytes : Nat) (encoded : String) :
    isLowerHex (2 * bytes) encoded = true ↔ (decodeExact encoded (some bytes)).isSome = true := by
  constructor
  · intro h
    unfold isLowerHex at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hlen : encoded.toList.length = 2 * bytes := by
      simpa [String.length_toList] using h.1
    obtain ⟨out, hout, hsz⟩ := decodeHex_of_isLowerHex_even encoded.toList ByteArray.empty
      (by omega) h.2
    have houtSz : out.size = bytes := by
      have : ByteArray.empty.size = 0 := rfl
      omega
    simp [decodeExact, decode, hout, houtSz]
    rfl
  · intro h
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp h
    unfold decodeExact at hout
    simp only [Bind.bind, Option.bind] at hout
    cases hdec : decode encoded with
    | none => simp [hdec] at hout
    | some decoded =>
      simp only [hdec, guard, Option.all_some, beq_iff_eq] at hout
      by_cases hsz : decoded.size = bytes
      · simp only [hsz, ↓reduceIte, pure, Option.some.injEq] at hout
        subst out
        obtain ⟨hlen, hall, _, _⟩ := decodeHex_sound encoded.toList ByteArray.empty decoded hdec
        unfold isLowerHex
        simp only [Bool.and_eq_true, beq_iff_eq]
        have hzero : ByteArray.empty.size = 0 := rfl
        refine ⟨?_, hall⟩
        have : encoded.toList.length = 2 * bytes := by omega
        simpa [String.length_toList] using this
      · simp [hsz] at hout

/-- `decodeUtf8` parses the hex-decoded bytes as UTF-8. -/
public theorem decodeUtf8_eq (s : String) :
    Hydra.Hex.decodeUtf8 s = (Hydra.Hex.decode s).bind String.fromUTF8? := rfl

end Hydra.Hex
