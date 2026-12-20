module

public import HydraTransport.Proto.Strict

/-! Canonical protobuf codec wrapper and strict singular-field helpers over
`Hydra.Transport.Proto.Strict`. -/

@[expose] public section

namespace Hydra.Transport.Proto

/-- Bidirectional protobuf codec with canonical-encoding validation. -/
structure CanonicalCodec (α : Type) where
  /-- Serialize a value to its canonical protobuf wire representation. -/
  encode : α → ByteArray
  /-- Parse a value from protobuf wire bytes. -/
  decode : ByteArray → Except String α
  /-- Human-readable message label used in canonical-check diagnostics. -/
  label : String := "protobuf"

/-- Decode a protobuf message and require its canonical re-encoding to equal `bytes`. -/
def CanonicalCodec.decodeCanonical {α : Type} (codec : CanonicalCodec α) (bytes : ByteArray) :
    Except String α :=
  Strict.decodeCanonical codec.decode codec.encode bytes s!"noncanonical {codec.label} message"

/-- Encode one length-delimited protobuf field with field number `number` and payload `bytes`. -/
def fieldBytes (number : Nat) (bytes : ByteArray) : ByteArray :=
  Proto.Wire.encodeBytes ByteArray.empty number bytes

/-- Decode a strict singular-field protobuf message with optional field-presence predicate
`required` and optional size bound `maxBytes`. -/
def singularFields (bytes : ByteArray) (fieldsSpec : Array Strict.FieldKind)
    (required : Nat → Bool := fun _ => false)
    (maxBytes : Option Nat := none) (label : String := "protobuf") :
    Except String (Array Proto.Wire.Field) :=
  Strict.decodeStrict bytes fieldsSpec required maxBytes label

/-- Validate a singular-field protobuf message where fields `1..requiredCount` are mandatory. -/
def checkFields (bytes : ByteArray) (fieldsSpec : Array Strict.FieldKind)
    (requiredCount : Nat := 0) (maxBytes : Option Nat := none)
    (label : String := "protobuf") : Except String Unit :=
  Strict.checkPrefixRequired bytes requiredCount fieldsSpec maxBytes label

end Hydra.Transport.Proto
