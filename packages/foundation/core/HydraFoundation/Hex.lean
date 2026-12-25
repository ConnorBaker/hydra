module

public import Lean.Data.Json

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

/-- Recover bytes from a canonical lowercase hexadecimal representation, optionally
requiring an exact byte length. -/
public def decodeExact (encoded : String) (size? : Option Nat := none) : Option ByteArray := do
  let bytes ← decode encoded
  guard (size?.all (bytes.size == ·) && encode bytes == encoded)
  return bytes

/-- Recover UTF-8 text from a lowercase hexadecimal representation. -/
public def decodeUtf8 (encoded : String) : Option String := do
  let bytes ← decode encoded
  String.fromUTF8? bytes

/-- Byte sequence serialized as canonical lowercase hexadecimal JSON strings. -/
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

public instance : Lean.ToJson HexBytes where
  toJson value := .str value.toHex

public instance : Lean.FromJson HexBytes where
  fromJson? json := do
    let text ← json.getStr?
    match ofHex? text with
    | some value => .ok value
    | none => .error "expected canonical lowercase hexadecimal string"

end HexBytes

end Hydra.Hex
