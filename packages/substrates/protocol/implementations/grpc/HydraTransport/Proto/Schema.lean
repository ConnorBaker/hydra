module

public import HydraTransport.Proto.Strict
public import Proto.Wire
public meta import Lean.Elab.Deriving.Basic

/-! Executable dependent `ProtoSchema` / `HValues` / `MessageIso` runtime codec
interpreter over `Proto.Wire` and `Hydra.Transport.Proto.Strict`, plus the
`ProtoMessage` typeclass and `deriving ProtoMessage` handler for sequential
scalar/bytes structures (preserving proto3 implicit-zero decoding).
Zero Mathlib, zero JSON. -/

namespace Hydra.Transport.Proto.ProtoSchema

open Proto.Wire (Field decodeVarint encodeKey encodeVarint)

/-- Encode a single unsigned 64-bit varint field onto `acc`. -/
@[expose] public def encodeUInt64 (acc : ByteArray) (num : Nat) (v : UInt64) : ByteArray :=
  encodeVarint (encodeKey acc num .varint) v

/-- Look up the first varint `UInt64` value matching `num` in a decoded field array. -/
@[expose] public def fieldUInt64? (fields : Array Field) (num : Nat) : Option UInt64 := Id.run do
  for f in fields do
    if f.number == num && f.wireType == .varint then
      match decodeVarint (Bytes.Slice.ofByteArray f.payload) 0 with
      | .ok (v, _) => return some v
      | .error _ => return none
  return none

end Hydra.Transport.Proto.ProtoSchema

namespace Hydra.Transport.Proto.Strict

open Hydra.Transport.Proto.ProtoSchema
open Proto.Wire (Field encodeBool encodeBytes encodeString encodeUInt32 encodeVarint fieldBytes? fieldUInt32?)

/-- Lean representation type for a `FieldKind`. -/
public abbrev FieldKind.TypeOf : FieldKind → Type
  | .uint32 => UInt32
  | .uint64 => UInt64
  | .bool => Bool
  | .text => String
  | .bytes => ByteArray
  | .nonEmptyMessage => ByteArray

/-- Proto3 default value for a `FieldKind`. -/
@[expose] public def FieldKind.default : (k : FieldKind) → k.TypeOf
  | .uint32 => 0
  | .uint64 => 0
  | .bool => false
  | .text => ""
  | .bytes => ByteArray.empty
  | .nonEmptyMessage => ByteArray.empty

/-- Whether a value equals its proto3 default and is omitted when `emitDefault = false`. -/
@[expose] public def FieldKind.isDefault : (k : FieldKind) → k.TypeOf → Bool
  | .uint32, v => v == 0
  | .uint64, v => v == 0
  | .bool, v => !v
  | .text, v => v.isEmpty
  | .bytes, v => v.isEmpty
  | .nonEmptyMessage, v => v.isEmpty

/-- Encode a single field occurrence onto `acc`. -/
@[expose] public def FieldKind.encodeOne (acc : ByteArray) (num : Nat) :
    (k : FieldKind) → k.TypeOf → ByteArray
  | .uint32, v => encodeUInt32 acc num v
  | .uint64, v => encodeUInt64 acc num v
  | .bool, v => encodeBool acc num v
  | .text, v => encodeString acc num v
  | .bytes, v => encodeBytes acc num v
  | .nonEmptyMessage, v => encodeBytes acc num v

/-- Expected `Field.payload` produced by `decodeFields` and `Strict.decodeStrict`. -/
@[expose] public def FieldKind.fieldPayload : (k : FieldKind) → k.TypeOf → ByteArray
  | .uint32, v => encodeVarint ByteArray.empty v.toUInt64
  | .uint64, v => encodeVarint ByteArray.empty v
  | .bool, v => encodeVarint ByteArray.empty (if v then (1 : UInt32) else 0).toUInt64
  | .text, v => v.toUTF8
  | .bytes, v => v
  | .nonEmptyMessage, v => v

/-- Look up a singular field value in a decoded field array.
Boolean fields read the full 64-bit varint (no 32-bit truncation) and text
fields require valid UTF-8 (no Latin-1 fallback). -/
@[expose] public def FieldKind.lookupField (fields : Array Field) (num : Nat) :
    (k : FieldKind) → Option k.TypeOf
  | .uint32 => fieldUInt32? fields num
  | .uint64 => fieldUInt64? fields num
  | .bool => (fieldUInt64? fields num).map (· != 0)
  | .text => (fieldBytes? fields num).bind String.fromUTF8?
  | .bytes => fieldBytes? fields num
  | .nonEmptyMessage => fieldBytes? fields num

end Hydra.Transport.Proto.Strict

namespace Hydra.Transport.Proto.ProtoSchema

open Proto.Wire (Field decodeFields decodeVarint)

/-- Specification of one singular field in wire order. -/
public structure FieldSpec where
  /-- 1-based protobuf field number. -/
  num : Nat
  /-- Scalar or payload kind. -/
  kind : Strict.FieldKind
  /-- Whether to emit the field even when holding its proto3 default value. -/
  emitDefault : Bool := false
  deriving BEq, Inhabited

/-- Ordered list of singular protobuf fields. -/
public abbrev ProtoSchema := List FieldSpec

/-- A positional validator needs contiguous tags in wire order. Sparse envelopes
must not silently reinterpret the field at index `i` as tag `i+1`. -/
@[expose] public def denseKinds (s : ProtoSchema)
    (_ : s.map (·.num) = List.range' 1 s.length := by decide) : Array Strict.FieldKind :=
  (s.map (·.kind)).toArray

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

/-- Verify that every field declared in `s` appears at most once with matching
wire type, that `.uint32` varints fit in `UInt32`, and that every `.text` field
contains valid UTF-8. -/
@[expose] public def validateSchemaFieldsGo (s : ProtoSchema) (seen : List Nat) :
    List Field → Except String Unit
  | [] => .ok ()
  | f :: rest =>
    match s.find? (·.num == f.number) with
    | none => validateSchemaFieldsGo s seen rest
    | some spec =>
      if seen.contains f.number then
        .error s!"duplicate singular field {f.number}"
      else if f.wireType != spec.kind.wireType then
        .error s!"wrong wire type for field {f.number}"
      else if spec.kind == .uint32 &&
          (match decodeVarint (Bytes.Slice.ofByteArray f.payload) 0 with
            | .ok (v, _) => !(decide (v.toNat < UInt32.size))
            | .error _ => true) then
        .error s!"field {f.number} overflows uint32"
      else if spec.kind == .text && (String.fromUTF8? f.payload).isNone then
        .error s!"invalid UTF-8 in text field {f.number}"
      else
        validateSchemaFieldsGo s (f.number :: seen) rest

/-- Validate singular field uniqueness and UTF-8 text payloads for schema `s`. -/
@[expose] public def validateSchemaFields (fields : Array Field) (s : ProtoSchema) :
    Except String Unit :=
  validateSchemaFieldsGo s [] fields.toList

/-- Project singular fields after their validation, substituting proto3 defaults. -/
@[expose] public def MessageIso.project {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (fields : Array Field) : α :=
  iso.ofValues (projectSchema fields s)

/-- Interpret an already parsed message. Keep schema validation in wire order,
including its UTF-8 diagnostics, before projecting implicit defaults. -/
@[expose] public def MessageIso.interpret {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (fields : Array Field) : Except String α := do
  validateSchemaFields fields s
  return iso.project fields

/-- Decode with the standard protobuf parser, ignoring unknown fields. -/
@[expose] public def MessageIso.decode {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (b : ByteArray) : Except String α :=
  decodeFields (Bytes.Slice.ofByteArray b) >>= iso.interpret

/-- Strict singular decoding uses the generated schema for both the positional
wire check and the interpretation. Extensions, when allowed, are skipped by
`decodeStrict`. This does not require equality to the re-encoded bytes. -/
@[expose, inline] public def MessageIso.decodeDense {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (bytes : ByteArray) (label : String := "protobuf")
    (required : Nat → Bool := fun _ => false) (maxBytes : Option Nat := none)
    (allowUnknown := false) (maxLen64 := false) (dense : s.map (·.num) = List.range' 1 s.length := by decide) :
    Except String α :=
  iso.project <$> Strict.decodeStrict bytes (denseKinds s dense) required maxBytes label allowUnknown maxLen64

/-- Typeclass associating a Lean message structure with its canonical `ProtoSchema`,
`MessageIso`, and left-inverse proof (synthesized by `deriving ProtoMessage`). -/
public class ProtoMessage (α : Type) where
  /-- Wire-ordered protobuf field specification. -/
  schema : ProtoSchema
  /-- Bijection between `α` and `HValues schema`. -/
  iso : MessageIso schema α
  /-- Reconstructing from extracted values recovers the original message. -/
  left_inv : ∀ x : α, iso.ofValues (iso.toValues x) = x

/-- Encode a `ProtoMessage` to canonical proto3 wire bytes. -/
@[expose] public def ProtoMessage.encode {α : Type} [ProtoMessage α] (m : α) : ByteArray :=
  (ProtoMessage.iso (α := α)).encode m

/-- Decode a `ProtoMessage` from proto3 wire bytes (implicit-zero defaults). -/
@[expose] public def ProtoMessage.decode {α : Type} [ProtoMessage α]
    (b : ByteArray) : Except String α :=
  (ProtoMessage.iso (α := α)).decode b

end Hydra.Transport.Proto.ProtoSchema

/-- Assign explicit positive protobuf field numbers in field declaration order to a structure. -/
syntax (name := protoTagsAttrSyntax) "proto_tags " num+ : attr

/-- Mark protobuf field numbers (1-based wire tags) on a structure as `emitDefault := true`. -/
syntax (name := protoEmitDefaultsAttrSyntax) "proto_emit_defaults " num+ : attr

/-- Mark `ByteArray` protobuf field numbers (1-based wire tags) as `Strict.FieldKind.nonEmptyMessage`. -/
syntax (name := protoNonEmptyAttrSyntax) "proto_non_empty " num+ : attr

meta section

open Lean Elab Command Meta in
private def parseProtoTagNums (attrLabel : String) (ns : Array (TSyntax `num)) :
    AttrM (Array Nat) := do
  let vals := ns.map (·.getNat)
  let mut seen : Array Nat := #[]
  for v in vals do
    if v == 0 || v ≥ 2 ^ 29 then
      throwError "{attrLabel} entry must be in [1, 2^29), got {v}"
    if seen.contains v then
      throwError "duplicate {attrLabel} entry {v}"
    seen := seen.push v
  return vals

open Lean Elab Command Meta in
/-- Parametric attribute storing explicit protobuf field numbers on a structure declaration. -/
initialize protoTagsAttr : ParametricAttribute (Array Nat) ←
  registerParametricAttribute {
    name := `protoTagsAttrSyntax
    descr := "explicit positive protobuf field numbers for `deriving ProtoMessage`"
    getParam := fun _ stx => match stx with
      | `(attr| proto_tags $ns:num*) => parseProtoTagNums "proto_tags" ns
      | _ => throwError "expected `proto_tags <positive-nat>+`"
  }

open Lean Elab Command Meta in
/-- Parametric attribute marking specific wire tags on a structure as `emitDefault := true`. -/
initialize protoEmitDefaultsAttr : ParametricAttribute (Array Nat) ←
  registerParametricAttribute {
    name := `protoEmitDefaultsAttrSyntax
    descr := "protobuf field numbers with `emitDefault := true` for `deriving ProtoMessage`"
    getParam := fun _ stx => match stx with
      | `(attr| proto_emit_defaults $ns:num*) => parseProtoTagNums "proto_emit_defaults" ns
      | _ => throwError "expected `proto_emit_defaults <positive-nat>+`"
  }

open Lean Elab Command Meta in
/-- Parametric attribute marking `ByteArray` wire tags as `Strict.FieldKind.nonEmptyMessage`. -/
initialize protoNonEmptyAttr : ParametricAttribute (Array Nat) ←
  registerParametricAttribute {
    name := `protoNonEmptyAttrSyntax
    descr := "ByteArray protobuf field numbers encoded as `Strict.FieldKind.nonEmptyMessage`"
    getParam := fun _ stx => match stx with
      | `(attr| proto_non_empty $ns:num*) => parseProtoTagNums "proto_non_empty" ns
      | _ => throwError "expected `proto_non_empty <positive-nat>+`"
  }

open Lean Elab Command Meta Hydra.Transport.Proto.Strict in
private def protoFieldKind? (ty : Expr) : MetaM (Option Name) := do
  let ty ← whnf ty
  match ty with
  | .const ``UInt32 _ => return some ``FieldKind.uint32
  | .const ``UInt64 _ => return some ``FieldKind.uint64
  | .const ``Bool _ => return some ``FieldKind.bool
  | .const ``String _ => return some ``FieldKind.text
  | .const ``ByteArray _ => return some ``FieldKind.bytes
  | _ => return none

open Lean Elab Command Meta in
private partial def protoTupleVal : List Term → MacroM Term
  | [] => `(PUnit.unit)
  | v :: vs => do `(($v, $(← protoTupleVal vs)))

open Lean Elab Command Meta in
private def protoTupleProj (root : Term) (idx : Nat) : MacroM Term := do
  let mut cur := root
  for _ in [:idx] do cur ← `($(cur).2)
  `($(cur).1)

open Lean Elab Command Meta Hydra.Transport.Proto.Strict in
/-- Read `(fieldNum, emitDefault, nonEmpty)` metadata for each structure field from
optional `@[proto_tags ...]`, `@[proto_emit_defaults ...]`, and `@[proto_non_empty ...]`
attributes on `declName`, enforcing arity match and positive distinct tags across the message. -/
private def readProtoFieldMeta (env : Environment) (declName : Name) (fieldNames : List Name) :
    CommandElabM (Array (Name × Nat × Bool × Bool)) := do
  let tags? := protoTagsAttr.getParam? env declName
  let emitDefs := (protoEmitDefaultsAttr.getParam? env declName).getD #[]
  let nonEmpties := (protoNonEmptyAttr.getParam? env declName).getD #[]
  if let some tags := tags? then
    if tags.size != fieldNames.length then
      throwError "proto_tags count ({tags.size}) does not match field count ({fieldNames.length}) of `{declName}`"
  let mut out : Array (Name × Nat × Bool × Bool) := #[]
  let mut usedNums : Array Nat := #[]
  let mut idx := 0
  for fn in fieldNames do
    let num := match tags? with
      | some tags => tags[idx]!
      | none => idx + 1
    idx := idx + 1
    let emitDef := emitDefs.contains num
    let nonEmpty := nonEmpties.contains num
    if num == 0 || num ≥ 2 ^ 29 then
      throwError "invalid protobuf field number {num} for `{declName}.{fn}`"
    if usedNums.contains num then
      throwError "duplicate protobuf field number {num} in `{declName}`"
    usedNums := usedNums.push num
    out := out.push (fn, num, emitDef, nonEmpty)
  for d in emitDefs do
    unless usedNums.contains d do
      throwError "proto_emit_defaults tag {d} does not match any field number of `{declName}`"
  for d in nonEmpties do
    unless usedNums.contains d do
      throwError "proto_non_empty tag {d} does not match any field number of `{declName}`"
  return out

open Lean Elab Command Meta Hydra.Transport.Proto.Strict in
/-- Deriving handler for `Hydra.Transport.Proto.ProtoSchema.ProtoMessage` on
single-constructor structures whose fields are `UInt32`, `UInt64`, `Bool`,
`String`, or `ByteArray` (sequential `1..N` or annotated with `@[proto_tags ...]`,
optional `@[proto_emit_defaults ...]`, and optional `@[proto_non_empty ...]`).
Emits `<T>.schema`, `<T>.iso`, `<T>.encode`, `<T>.decode`, and `instance : ProtoMessage <T>`. -/
private def Hydra.Transport.Proto.ProtoSchema.mkProtoMessageHandler
    (typeNames : Array Name) : CommandElabM Bool := do
  if h : typeNames.size = 1 then
    let declName := typeNames[0]
    let env ← getEnv
    let some info := getStructureInfo? env declName | return false
    let indInfo ← getConstInfoInduct declName
    if indInfo.numParams != 0 then
      throwError "cannot derive ProtoMessage for parameterized structure `{declName}`"
    if info.fieldNames.any (fun fn => (isSubobjectField? env declName fn).isSome) then
      throwError "cannot derive ProtoMessage for `extends` structure `{declName}`"
    let ctor := getStructureCtor env declName
    let fieldNames := info.fieldNames.toList
    let fieldMeta ← readProtoFieldMeta env declName fieldNames
    let fieldKinds ← liftTermElabM <| fieldNames.mapM fun fn => do
      let (_, _, retTy) ← forallMetaTelescope (← getConstInfo (declName ++ fn)).type
      let some k ← protoFieldKind? retTy
        | throwError "cannot derive ProtoMessage for `{declName}`: unsupported field `{fn}` type `{retTy}`"
      return k
    let mut schemaItems : Array Term := #[]
    for ((fn, num, emitDef, nonEmpty), k) in fieldMeta.zip fieldKinds.toArray do
      let resolvedKind ← if nonEmpty then
        if k == ``FieldKind.bytes then pure ``FieldKind.nonEmptyMessage
        else throwError "proto_non_empty tag {num} on `{declName}.{fn}` requires a `ByteArray` field"
      else pure k
      let numLit := Syntax.mkNatLit num
      let emitTerm ← if emitDef then `(true) else `(false)
      schemaItems := schemaItems.push (← `(⟨$numLit, $(mkIdent resolvedKind), $emitTerm⟩))
    let mIdent := mkIdent `m
    let vIdent := mkIdent `v
    let bIdent := mkIdent `b
    let toVals ← fieldNames.mapM fun fn =>
      liftMacroM `($(mkIdent (declName ++ fn)) $mIdent)
    let toTupleBody ← liftMacroM <| protoTupleVal toVals
    let ofArgs ← (List.range fieldNames.length).toArray.mapM fun i =>
      liftMacroM <| protoTupleProj vIdent i
    let ofBody := Syntax.mkApp (mkIdent ctor.name) ofArgs
    let tyId := mkIdent declName
    let short := Name.mkSimple declName.getString!
    let schemaId := mkIdent (Name.str short "schema")
    let isoId := mkIdent (Name.str short "iso")
    let encodeId := mkIdent (Name.str short "encode")
    let decodeId := mkIdent (Name.str short "decode")
    elabCommand <| ← `(
      @[expose] public def $schemaId : Hydra.Transport.Proto.ProtoSchema.ProtoSchema :=
        [$schemaItems,*])
    elabCommand <| ← `(
      @[expose] public def $isoId :
          Hydra.Transport.Proto.ProtoSchema.MessageIso $schemaId $tyId where
        toValues := fun $mIdent => $toTupleBody
        ofValues := fun $vIdent => $ofBody)
    elabCommand <| ← `(
      @[expose] public def $encodeId ($mIdent : $tyId) : ByteArray :=
        ($isoId).encode $mIdent)
    elabCommand <| ← `(
      @[expose] public def $decodeId ($bIdent : ByteArray) : Except String $tyId :=
        ($isoId).decode $bIdent)
    elabCommand <| ← `(
      public instance : Hydra.Transport.Proto.ProtoSchema.ProtoMessage $tyId where
        schema := $schemaId
        iso := $isoId
        left_inv := by intro x; cases x; rfl)
    return true
  else return false

initialize Lean.Elab.registerDerivingHandler ``Hydra.Transport.Proto.ProtoSchema.ProtoMessage Hydra.Transport.Proto.ProtoSchema.mkProtoMessageHandler

end
