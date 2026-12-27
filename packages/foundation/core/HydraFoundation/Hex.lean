module

/-! Canonical lowercase hexadecimal for opaque byte identities. -/

namespace Hydra.Hex

private def hexDigit (digit : Nat) : Char :=
  if digit < 10 then Char.ofNat ('0'.toNat + digit) else Char.ofNat ('a'.toNat + (digit - 10))

private def readHexDigit (digit : Char) : Option Nat :=
  if digit.isDigit then some (digit.toNat - '0'.toNat)
  else if 'a' ≤ digit ∧ digit ≤ 'f' then some (10 + (digit.toNat - 'a'.toNat))
  else none

/-- Whether a character is a canonical lowercase hexadecimal digit (`0-9`, `a-f`). -/
public def isLowerHexDigit (digit : Char) : Bool :=
  digit.isDigit || ('a' ≤ digit && digit ≤ 'f')

/-- Whether a character belongs to the Nix base-32 alphabet (excludes `e`, `o`, `u`, `t`). -/
@[expose] public def isNixBase32Char (c : Char) : Bool :=
  "0123456789abcdfghijklmnpqrsvwxyz".toList.contains c

/-- Whether a string consists of exactly `len` canonical lowercase hexadecimal digits. -/
public def isLowerHex (len : Nat) (encoded : String) : Bool :=
  encoded.length == len && encoded.toList.all isLowerHexDigit

/-- Refined canonical lowercase hexadecimal digest of exactly `bytes` raw bytes. -/
public abbrev HexDigest (bytes : Nat) :=
  { value : String // isLowerHex (2 * bytes) value = true }

private def decodeHex : List Char → ByteArray → Option ByteArray
  | [], bytes => some bytes
  | high :: low :: rest, bytes => do
    let high ← readHexDigit high
    let low ← readHexDigit low
    decodeHex rest (bytes.push (UInt8.ofNat (16 * high + low)))
  | [_], _ => none

/-- Recover bytes from a lowercase hexadecimal representation. -/
public def decode (encoded : String) : Option ByteArray :=
  decodeHex encoded.toList ByteArray.empty

/-- Encode bytes as lowercase hexadecimal text. -/
public def encode (bytes : ByteArray) : String :=
  bytes.foldl (init := "") fun text byte =>
    (text.push (hexDigit (byte.toNat / 16))).push (hexDigit (byte.toNat % 16))

/-- Length extracted from a validated `isLowerHex` proof. -/
public theorem isLowerHex_length {len : Nat} {encoded : String}
    (h : isLowerHex len encoded = true) : encoded.length = len := by
  unfold isLowerHex at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- Digit predicate extracted from a validated `isLowerHex` proof. -/
public theorem isLowerHex_all {len : Nat} {encoded : String}
    (h : isLowerHex len encoded = true) : encoded.toList.all isLowerHexDigit = true := by
  unfold isLowerHex at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private theorem hexDigit_isLowerHexDigit {n : Nat} (hn : n < 16) :
    isLowerHexDigit (hexDigit n) = true := by
  have ok : ∀ i : Fin 16, isLowerHexDigit (hexDigit i.val) = true := by decide
  exact ok ⟨n, hn⟩

private theorem encodeLoop_props (bs : ByteArray) (fuel i : Nat) (s : String)
    (size : i + fuel = bs.size) :
    let out := (ByteArray.foldlM.loop (m := Id)
      (fun text byte => pure ((text.push (hexDigit (byte.toNat / 16))).push (hexDigit (byte.toNat % 16))))
      bs bs.size (Nat.le_refl _) fuel i s).run
    out.length = s.length + 2 * fuel ∧
    (s.toList.all isLowerHexDigit = true → out.toList.all isLowerHexDigit = true) := by
  induction fuel generalizing i s with
  | zero =>
    simp only [Nat.add_zero] at size
    subst i
    rw [ByteArray.foldlM.loop, dite_eq_right (by omega)]
    exact ⟨by simp, id⟩
  | succ n ih =>
    have lt : i < bs.size := by omega
    rw [ByteArray.foldlM.loop, dite_eq_left lt]
    let b := bs[i]
    let s' := (s.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))
    have ⟨hlen, hall⟩ := ih (i + 1) s' (by omega)
    have hb := b.toNat_lt
    have hhi : isLowerHexDigit (hexDigit (b.toNat / 16)) = true := hexDigit_isLowerHexDigit (by omega)
    have hlo : isLowerHexDigit (hexDigit (b.toNat % 16)) = true := hexDigit_isLowerHexDigit (by omega)
    refine ⟨?_, ?_⟩
    · change (ByteArray.foldlM.loop (m := Id) _ bs bs.size (Nat.le_refl _) n (i + 1) s').run.length = _
      have hs'len : s'.length = s.length + 2 := by
        simp [s', String.length_push]
      omega
    · intro hs
      apply hall
      simp [s', String.toList_push, List.all_append, hs, hhi, hlo]

/-- Lowercase hexadecimal encoding always produces an even-length string. -/
public theorem encode_length_even (bytes : ByteArray) :
    (encode bytes).length % 2 = 0 := by
  have h := (encodeLoop_props bytes bytes.size 0 "" (by simp)).1
  simp only [String.length_empty, Nat.zero_add] at h
  unfold encode ByteArray.foldl ByteArray.foldlM
  rw [dite_eq_left (Nat.le_refl bytes.size)]
  change (ByteArray.foldlM.loop (m := Id)
      (fun text byte => pure ((text.push (hexDigit (byte.toNat / 16))).push (hexDigit (byte.toNat % 16))))
      bytes bytes.size (Nat.le_refl _) bytes.size 0 "").run.length % 2 = 0
  rw [h]
  omega

/-- Every character produced by lowercase hexadecimal encoding satisfies `isLowerHexDigit`. -/
public theorem encode_all_isLowerHexDigit (bytes : ByteArray) :
    (encode bytes).toList.all isLowerHexDigit = true := by
  have h := (encodeLoop_props bytes bytes.size 0 "" (by simp)).2 rfl
  unfold encode ByteArray.foldl ByteArray.foldlM
  rw [dite_eq_left (Nat.le_refl bytes.size)]
  exact h

/-- Sample `n` random bytes and encode them as lowercase hexadecimal text. -/
public def randomHex (n : Nat := 16) : IO String :=
  return encode (← IO.getRandomBytes n.toUSize)

/-- Recover bytes from a canonical lowercase hexadecimal representation, optionally
requiring an exact byte length. -/
public def decodeExact (encoded : String) (size? : Option Nat := none) : Option ByteArray := do
  let bytes ← decode encoded
  guard (size?.all (bytes.size == ·))
  return bytes

/-- Recover UTF-8 text from a lowercase hexadecimal representation. -/
@[expose] public def decodeUtf8 (encoded : String) : Option String := do
  let bytes ← decode encoded
  String.fromUTF8? bytes

/-- Decode a big-endian byte sequence into a natural number. -/
@[expose] public def bytesToNat (bytes : ByteArray) : Nat :=
  bytes.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Parse a non-empty hexadecimal string of at most 8 digits (case-insensitive)
as an unsigned 32-bit natural number. -/
public def parseUInt32Hex? (text : String) : Option Nat :=
  if text.isEmpty || text.length > 8 then none
  else
    text.toLower.toList.foldlM (fun result digit => do
      let value ← readHexDigit digit
      return 16 * result + value) 0

/-- Byte sequence represented externally as canonical lowercase hexadecimal text.
JSON instances live in `HydraFoundation.Config` to keep this module JSON-free. -/
public structure HexBytes where
  /-- Underlying raw byte sequence. -/
  bytes : ByteArray
  deriving DecidableEq, BEq, Inhabited

public instance : Hashable HexBytes where
  hash value := hash value.bytes.data

namespace HexBytes

/-- Encode raw bytes as canonical lowercase hexadecimal text. -/
public def toHex (value : HexBytes) : String :=
  encode value.bytes

/-- Parse canonical lowercase hexadecimal text, optionally checking exact byte length. -/
public def ofHex? (encoded : String) (size? : Option Nat := none) : Option HexBytes :=
  HexBytes.mk <$> decodeExact encoded size?

end HexBytes

end Hydra.Hex
