module

public import HydraTransport.Proto.Strict
public import Proto.Wire

/-! Executable dependent `ProtoSchema` / `HValues` / `MessageIso` runtime codec
interpreter over `Proto.Wire` and `Hydra.Transport.Proto.Strict`.
Zero Mathlib, zero JSON. -/

namespace Hydra.Transport.Proto.ProtoSchema

open Proto.Wire (Field WireType decodeFields encodeBool encodeBytes encodeString
  encodeUInt32 encodeVarint fieldBytes? fieldString? fieldUInt32?)

/-- Supported singular protobuf scalar/payload kinds. -/
public inductive ScalarKind where
  /-- Unsigned 32-bit varint. -/
  | uint32
  /-- Boolean encoded as varint `0` or `1`. -/
  | bool
  /-- Valid UTF-8 length-delimited string. -/
  | text
  /-- Arbitrary length-delimited byte string. -/
  | bytes
  /-- Non-empty length-delimited nested message payload. -/
  | nonEmptyMessage
  deriving BEq, DecidableEq, Inhabited

/-- Lean representation type for a `ScalarKind`. -/
public abbrev ScalarKind.TypeOf : ScalarKind → Type
  | .uint32 => UInt32
  | .bool => Bool
  | .text => String
  | .bytes => ByteArray
  | .nonEmptyMessage => ByteArray

/-- Corresponding `Strict.FieldKind` shape validator. -/
@[expose] public def ScalarKind.toStrict? : ScalarKind → Option Strict.FieldKind
  | .uint32 | .bool => some .uint32
  | .text => some .text
  | .bytes => some .bytes
  | .nonEmptyMessage => some .nonEmptyMessage

/-- Protobuf wire type used by a `ScalarKind`. -/
@[expose] public def ScalarKind.wireType : ScalarKind → WireType
  | .uint32 | .bool => .varint
  | .text | .bytes | .nonEmptyMessage => .lengthDelimited

/-- Proto3 default value for a `ScalarKind`. -/
@[expose] public def ScalarKind.default : (k : ScalarKind) → k.TypeOf
  | .uint32 => 0
  | .bool => false
  | .text => ""
  | .bytes => ByteArray.empty
  | .nonEmptyMessage => ByteArray.empty

/-- Whether a value equals its proto3 default and is omitted when `emitDefault = false`. -/
@[expose] public def ScalarKind.isDefault : (k : ScalarKind) → k.TypeOf → Bool
  | .uint32, v => v == 0
  | .bool, v => !v
  | .text, v => v.isEmpty
  | .bytes, v => v.isEmpty
  | .nonEmptyMessage, v => v.isEmpty

/-- Encode a single field occurrence onto `acc`. -/
@[expose] public def ScalarKind.encodeOne (acc : ByteArray) (num : Nat) :
    (k : ScalarKind) → k.TypeOf → ByteArray
  | .uint32, v => encodeUInt32 acc num v
  | .bool, v => encodeBool acc num v
  | .text, v => encodeString acc num v
  | .bytes, v => encodeBytes acc num v
  | .nonEmptyMessage, v => encodeBytes acc num v

/-- Expected `Field.payload` produced by `decodeFields` and `Strict.decodeStrict`. -/
@[expose] public def ScalarKind.fieldPayload : (k : ScalarKind) → k.TypeOf → ByteArray
  | .uint32, v => encodeVarint ByteArray.empty v.toUInt64
  | .bool, v => encodeVarint ByteArray.empty (if v then (1 : UInt32) else 0).toUInt64
  | .text, v => v.toUTF8
  | .bytes, v => v
  | .nonEmptyMessage, v => v

/-- Look up a singular field value in a decoded field array. -/
@[expose] public def ScalarKind.lookupField (fields : Array Field) (num : Nat) :
    (k : ScalarKind) → Option k.TypeOf
  | .uint32 => fieldUInt32? fields num
  | .bool => (fieldUInt32? fields num).map (· != 0)
  | .text => fieldString? fields num
  | .bytes => fieldBytes? fields num
  | .nonEmptyMessage => fieldBytes? fields num

/-- Specification of one singular field in wire order. -/
public structure FieldSpec where
  /-- 1-based protobuf field number. -/
  num : Nat
  /-- Scalar or payload kind. -/
  kind : ScalarKind
  /-- Whether to emit the field even when holding its proto3 default value. -/
  emitDefault : Bool := false
  deriving BEq, Inhabited

/-- Ordered list of singular protobuf fields. -/
public abbrev ProtoSchema := List FieldSpec

/-- Heterogeneous tuple of field values indexed by a `ProtoSchema`. -/
@[expose] public def HValues : ProtoSchema → Type
  | [] => PUnit
  | f :: fs => f.kind.TypeOf × HValues fs

/-- Whether `f` emits bytes on the wire for value `v`. -/
@[expose] public def shouldEmit (f : FieldSpec) (v : f.kind.TypeOf) : Bool :=
  f.emitDefault || !f.kind.isDefault v

/-- Encode one schema field into `acc`, omitting proto3 defaults unless `emitDefault = true`. -/
@[expose] public def encodeField (acc : ByteArray) (f : FieldSpec) (v : f.kind.TypeOf) : ByteArray :=
  if shouldEmit f v then f.kind.encodeOne acc f.num v else acc

/-- Accumulator-style schema encoder. -/
@[expose] public def encodeSchemaAux (acc : ByteArray) : (s : ProtoSchema) → HValues s → ByteArray
  | [], _ => acc
  | f :: fs, (v, vs) => encodeSchemaAux (encodeField acc f v) fs vs

/-- Encode a heterogeneous value tuple according to `s`. -/
@[expose] public def encodeSchema (s : ProtoSchema) (vs : HValues s) : ByteArray :=
  encodeSchemaAux ByteArray.empty s vs

/-- Project a decoded `Array Field` back to `HValues s`, substituting proto3 defaults. -/
@[expose] public def projectSchema (fields : Array Field) : (s : ProtoSchema) → HValues s
  | [] => PUnit.unit
  | f :: fs => ((f.kind.lookupField fields f.num).getD f.kind.default, projectSchema fields fs)

/-- Bijective projection between a Lean message type `α` and a `ProtoSchema`'s
heterogeneous value tuple `HValues s`. -/
public structure MessageIso (s : ProtoSchema) (α : Type) where
  /-- Extract wire-ordered field values from a message. -/
  toValues : α → HValues s
  /-- Reconstruct a message from wire-ordered field values. -/
  ofValues : HValues s → α

/-- Derive a canonical protobuf encoder from a `MessageIso`. -/
@[expose] public def MessageIso.encode {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (m : α) : ByteArray :=
  encodeSchema s (iso.toValues m)

/-- Derive a protobuf decoder from a `MessageIso`. -/
@[expose] public def MessageIso.decode {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (b : ByteArray) : Except String α := do
  let fields ← decodeFields (Bytes.Slice.ofByteArray b)
  return iso.ofValues (projectSchema fields s)

end Hydra.Transport.Proto.ProtoSchema
