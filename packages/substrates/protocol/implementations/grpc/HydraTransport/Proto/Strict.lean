module

public import Proto.Wire

/-! Strict protobuf wire-shape helpers. Rejects trailing unconsumed bytes,
field zero, unknown fields, mismatched wire types, repeated singular fields,
overflowing 32-bit varints/lengths, invalid UTF-8 in text fields, empty
required submessages, and missing required fields before generated projections. -/

@[expose] public section

namespace Hydra.Transport.Proto.Strict

open Proto.Wire (Field WireType)

/-- Expected singular protobuf field shape at 1-based field index `i + 1`. -/
inductive FieldKind where
  /-- Unsigned 32-bit varint field. -/
  | uint32
  /-- Unsigned 64-bit varint field. -/
  | uint64
  /-- Boolean encoded as a canonical single-byte varint (`0` or `1`). -/
  | bool
  /-- Valid UTF-8 length-delimited string field. -/
  | text
  /-- Arbitrary length-delimited bytes field. -/
  | bytes
  /-- Non-empty length-delimited nested message field. -/
  | nonEmptyMessage
  deriving BEq, DecidableEq, Inhabited

def FieldKind.wireType : FieldKind → WireType
  | .uint32 | .uint64 | .bool => .varint
  | .text | .bytes | .nonEmptyMessage => .lengthDelimited

/-- Decode one base-128 varint and verify it fits in `UInt32` without
non-zero overflow bits in a tenth byte. -/
def readUInt32 (source : Bytes.Slice) (start : Nat) (label : String := "protobuf") :
    Except String (Nat × Nat) := do
  let (value, next) ← Proto.Wire.decodeVarint source start
  unless value.toNat < UInt32.size && (next - start < 10 || source.get? (start + 9) == some 0) do
    throw s!"{label} field exceeds uint32"
  return (value.toNat, next)

/-- Decode one base-128 varint and verify it fits in `UInt64` without overflow
bits in a tenth byte or non-canonical overlong encoding. -/
def readUInt64 (source : Bytes.Slice) (start : Nat) (label : String := "protobuf") :
    Except String (UInt64 × Nat) := do
  let (value, next) ← Proto.Wire.decodeVarint source start
  unless (source.sub start (next - start)).toByteArray == Proto.Wire.encodeVarint ByteArray.empty value do
    throw s!"invalid or non-canonical {label} uint64 varint"
  return (value, next)

/-- Decode one canonical single-byte boolean varint (`0` or `1`). -/
def readBool (source : Bytes.Slice) (start : Nat) (label : String := "protobuf") :
    Except String (UInt64 × Nat) := do
  let (value, next) ← Proto.Wire.decodeVarint source start
  unless value.toNat ≤ 1 &&
      (source.sub start (next - start)).toByteArray == Proto.Wire.encodeVarint ByteArray.empty value do
    throw s!"invalid or non-canonical {label} bool varint"
  return (value, next)

/-- Decode a length with the same width policy for known and skipped fields. -/
@[inline] def readLength (source : Bytes.Slice) (start : Nat) (label : String) (maxLen64 : Bool) :
    Except String (Nat × Nat) := do
  if maxLen64 then
    let (value, next) ← readUInt64 source start label
    return (value.toNat, next)
  else readUInt32 source start label

def skipField (source : Bytes.Slice) (wireNat : Nat) (start : Nat)
    (label : String) (maxLen64 : Bool := false) : Except String Nat := do
  match wireNat with
  | 0 =>
    let (_, next) ← Proto.Wire.decodeVarint source start
    return next
  | 1 =>
    let finish := start + 8
    unless finish ≤ source.size do throw s!"truncated {label} field"
    return finish
  | 2 =>
    let (len, next) ← readLength source start label maxLen64
    let finish := next + len
    unless finish ≤ source.size do throw s!"truncated {label} field"
    return finish
  | 5 =>
    let finish := start + 4
    unless finish ≤ source.size do throw s!"truncated {label} field"
    return finish
  | _ => throw s!"unsupported {label} wire type"

/-- Decode the payload and the next cursor for a known field. The field kind
fixes its wire type, so there are no inconsistent kind/wire pairs to handle. -/
@[inline] def readPayload (bytes : ByteArray) (start : Nat) (label : String) (maxLen64 : Bool)
    (kind : FieldKind) : Except String (ByteArray × Nat) := do
  let source := Bytes.Slice.ofByteArray bytes
  match kind with
  | .uint32 =>
    let (value, next) ← readUInt32 source start label
    return (Proto.Wire.encodeVarint ByteArray.empty value.toUInt64, next)
  | .uint64 =>
    let (value, next) ← readUInt64 source start label
    return (Proto.Wire.encodeVarint ByteArray.empty value, next)
  | .bool =>
    let (value, next) ← readBool source start label
    return (Proto.Wire.encodeVarint ByteArray.empty value, next)
  | .bytes | .text | .nonEmptyMessage =>
    let (len, next) ← readLength source start label maxLen64
    let finish := next + len
    unless finish ≤ bytes.size do throw s!"truncated {label} field"
    let payload := bytes.extract next finish
    if kind == .text then
      unless (String.fromUTF8? payload).isSome do throw s!"invalid {label} text"
    if kind == .nonEmptyMessage && len == 0 then throw s!"empty {label} submessage"
    return (payload, finish)

/-- One bounded iteration: stop at EOF, skip a permitted unknown field, or
consume a known field and mark its number as seen. -/
@[inline] def decodeStep (allowUnknown : Bool) (bytes : ByteArray) (fieldsSpec : Array FieldKind)
    (label : String) (maxLen64 : Bool) (st : Array Bool × Array Field × Nat) :
    Except String (ForInStep (Array Bool × Array Field × Nat)) := do
  let (seen, out, pos) := st
  if pos == bytes.size then return .done st
  let source := Bytes.Slice.ofByteArray bytes
  let (key, start) ← readUInt32 source pos label
  if key / 8 == 0 then throw s!"invalid {label} field number"
  let index := key / 8 - 1
  match fieldsSpec[index]? with
  | none =>
    unless allowUnknown do throw s!"unknown {label} field"
    return .yield (seen, out, ← skipField source (key % 8) start label maxLen64)
  | some expected =>
    let wire := expected.wireType
    unless key % 8 == wire.toNat && !(seen.getD index false) do
      throw s!"wrong wire type or repeated {label} field"
    let (payload, next) ← readPayload bytes start label maxLen64 expected
    return .yield (seen.setIfInBounds index true, out.push ⟨index + 1, wire, payload⟩, next)

/-- Decode a singular-field protobuf message strictly within `maxBytes`.
Rejects trailing unconsumed bytes, field zero, unknown fields (unless
`allowUnknown := true`, in which case unknown fields are wire-validated and
skipped), wrong wire types, repeated singular fields, oversized or non-canonical
varints/lengths, invalid UTF-8 in `text` fields, empty `nonEmptyMessage`
payloads, and missing `required` fields. When `maxLen64 := true`, length-delimited
field lengths are validated as canonical `UInt64` varints instead of `UInt32`. -/
def decodeStrict (bytes : ByteArray) (fieldsSpec : Array FieldKind)
    (required : Nat → Bool) (maxBytes : Option Nat := none)
    (label : String := "protobuf") (allowUnknown : Bool := false)
    (maxLen64 : Bool := false) :
    Except String (Array Field) := do
  if let some limit := maxBytes then
    unless bytes.size ≤ limit do throw s!"{label} message exceeds its size limit"
  let maxSteps := if allowUnknown then bytes.size else fieldsSpec.size
  let (seen, out, pos) ← forIn [:maxSteps] (Array.replicate fieldsSpec.size false, #[], 0)
    fun _ => decodeStep allowUnknown bytes fieldsSpec label maxLen64
  unless pos == bytes.size do throw s!"extra {label} fields"
  unless fieldsSpec.size.allLTTR (fun i _ => !required (i + 1) || seen.getD i false) do
    throw s!"missing {label} field"
  return out

/-- Validate a protobuf message shape where fields `1..requiredCount` are mandatory. -/
def checkPrefixRequired (bytes : ByteArray) (requiredCount : Nat) (fieldsSpec : Array FieldKind)
    (maxBytes : Option Nat := none) (label : String := "protobuf")
    (allowUnknown : Bool := false) : Except String Unit :=
  discard <| decodeStrict bytes fieldsSpec (· ≤ requiredCount) maxBytes label allowUnknown

/-- Append a repeated length-delimited `ByteArray` field to `acc`. -/
def encodeRepeatedBytes (acc : ByteArray) (field : Nat) (items : Array ByteArray) : ByteArray :=
  items.foldl (fun buf item => Proto.Wire.encodeBytes buf field item) acc

/-- Extract all length-delimited payloads matching `field` in wire order.
Rejects any occurrence of `field` carrying a non-length-delimited wire type. -/
def decodeRepeatedBytes (fields : Array Field) (field : Nat) (label : String := "protobuf") :
    Except String (Array ByteArray) := do
  let mut out : Array ByteArray := #[]
  for f in fields do
    if f.number == field then
      unless f.wireType == .lengthDelimited do
        throw s!"wrong wire type for repeated {label} field"
      out := out.push f.payload
  return out

/-- Decode a protobuf message and require its canonical re-encoding to equal `bytes`. -/
def decodeCanonical {α : Type} (decode : ByteArray → Except String α) (encode : α → ByteArray)
    (bytes : ByteArray) (message : String := "noncanonical protobuf message") : Except String α := do
  let wire ← decode bytes
  unless encode wire == bytes do throw message
  return wire

/-- Parse a canonical unsigned decimal natural number (no leading zeros). -/
def canonicalNat (text : String) (label : String := "identifier") : Except String Nat := do
  let some value := text.toNat? | throw s!"{label} must be an unsigned decimal integer"
  unless toString value == text do throw s!"{label} must use canonical decimal notation"
  return value

/-- Parse a canonical unsigned decimal `UInt64`. -/
def canonicalUInt64 (text : String) (label : String := "identifier") : Except String UInt64 := do
  let value ← canonicalNat text label
  if fits : value < UInt64.size then return UInt64.ofNatLT value fits
  throw s!"{label} exceeds uint64"

end Hydra.Transport.Proto.Strict
