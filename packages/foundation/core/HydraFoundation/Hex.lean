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

/-- Byte sequence represented externally as canonical lowercase hexadecimal text.
JSON instances live in `HydraFoundation.Config` to keep this module JSON-free. -/
public structure HexBytes where
  /-- Underlying raw byte sequence. -/
  bytes : ByteArray
  deriving DecidableEq, BEq, Inhabited

namespace HexBytes

/-- Encode raw bytes as canonical lowercase hexadecimal text. -/
public def toHex (value : HexBytes) : String :=
  encode value.bytes

/-- Parse canonical lowercase hexadecimal text, optionally checking exact byte length. -/
public def ofHex? (encoded : String) (size? : Option Nat := none) : Option HexBytes :=
  HexBytes.mk <$> decodeExact encoded size?

end HexBytes

end Hydra.Hex
