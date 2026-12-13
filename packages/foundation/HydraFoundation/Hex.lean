module

/-! Canonical lowercase hexadecimal for opaque byte identities. -/

namespace Hydra.Hex

private def hexDigit (digit : Nat) : Char :=
  if digit < 10 then Char.ofNat ('0'.toNat + digit) else Char.ofNat ('a'.toNat + (digit - 10))

private def readHexDigit (digit : Char) : Option Nat :=
  if digit.isDigit then some (digit.toNat - '0'.toNat)
  else if 'a' ≤ digit ∧ digit ≤ 'f' then some (10 + (digit.toNat - 'a'.toNat))
  else none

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

end Hydra.Hex
