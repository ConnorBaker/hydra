module

public import HydraTransport.Proto.Schema
public import HydraTransport.Proto.Strict
public import Proto.Wire
public import HydraTransportLaws.Proto.WireRoundtrip
import all HydraTransport.Proto.Strict
import all Proto.Wire
import all Init.Data.String.Basic

/-! Round-trip and strict-validation laws for the executable `ProtoSchema` /
`HValues` / `MessageIso` codec engine in `HydraTransport.Proto.Schema`.
Proves once by induction:
- `decodeFields_encodeSchema`: raw wire-field decoding recovers `rawFields`.
- `projectSchema_rawFields`: field projection recovers `vs` (including omitted defaults).
- `decodeStrict_encodeSchema`: strict singular-field validation recovers `rawFields`.
- `MessageIso.decode_encode`: derived `.decode` inverts derived `.encode`. -/

namespace Hydra.Transport.Proto.ProtoSchema

open Proto.Wire (Field WireType decodeFields decodeFieldsAux encodeBool encodeBytes
  encodeKey encodeString encodeUInt32 encodeVarint fieldBytes? fieldString? fieldUInt32?)
open Hydra.Transport.Proto.WireRoundtrip

/-! ### Schema proof predicates -/

/-- Expected sequence of decoded `Proto.Wire.Field` records for `(s, vs)`. -/
@[expose] public def rawFields : (s : ProtoSchema) → HValues s → List Field
  | [], _ => []
  | f :: fs, (v, vs) =>
    if shouldEmit f v then
      ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩ :: rawFields fs vs
    else
      rawFields fs vs

/-- All field numbers are valid 29-bit positive protobuf tags and pairwise distinct. -/
@[expose] public def ValidFieldNums (s : ProtoSchema) : Prop :=
  (∀ f ∈ s, 0 < f.num ∧ f.num < 2 ^ 29) ∧
  (s.map FieldSpec.num).Pairwise (· ≠ ·)

/-- A single field's payload fits in `UInt64`. -/
@[expose] public def Fits64Field : (k : ScalarKind) → k.TypeOf → Prop
  | .text, t => t.toUTF8.size < UInt64.size
  | .bytes, b => b.size < UInt64.size
  | .nonEmptyMessage, b => b.size < UInt64.size
  | .uint32, _ => True
  | .bool, _ => True

/-- All length-delimited field payloads fit in `UInt64`. -/
@[expose] public def Fits64Schema : (s : ProtoSchema) → HValues s → Prop
  | [], _ => True
  | f :: fs, (v, vs) => Fits64Field f.kind v ∧ Fits64Schema fs vs

/-- A single field's payload fits in `UInt32` (and emitted `nonEmptyMessage` is non-empty). -/
@[expose] public def FitsStrictField (f : FieldSpec) (v : f.kind.TypeOf) : Prop :=
  match f.kind, v with
  | .text, t => t.toUTF8.size < UInt32.size
  | .bytes, b => b.size < UInt32.size
  | .nonEmptyMessage, b => (shouldEmit f v = true → 0 < b.size) ∧ b.size < UInt32.size
  | .uint32, _ => True
  | .bool, _ => True

/-- All length-delimited field payloads fit in `UInt32`, and any emitted
`nonEmptyMessage` has strictly positive byte size. -/
@[expose] public def FitsStrictSchema : (s : ProtoSchema) → HValues s → Prop
  | [], _ => True
  | f :: fs, (v, vs) => FitsStrictField f v ∧ FitsStrictSchema fs vs

/-- Every field in `s` agrees with `fieldsSpec` at 0-based index `f.num - 1`. -/
@[expose] public def StrictSpecOk (fieldsSpec : Array Strict.FieldKind) (s : ProtoSchema) : Prop :=
  ∀ f ∈ s, ∃ k, f.kind.toStrict? = some k ∧ fieldsSpec[f.num - 1]? = some k

/-- Every field required by `required` in `s` is emitted for `vs`. -/
@[expose] public def AllRequiredEmitted (required : Nat → Bool) : (s : ProtoSchema) → HValues s → Prop
  | [], _ => True
  | f :: fs, (v, vs) =>
    (required f.num = true → shouldEmit f v = true) ∧ AllRequiredEmitted required fs vs

/-! ### Encoding concatenation laws -/

private theorem encodeOne_eq_append (acc : ByteArray) (num : Nat) (k : ScalarKind) (v : k.TypeOf) :
    k.encodeOne acc num v = acc ++ k.encodeOne ByteArray.empty num v := by
  cases k with
  | uint32 => exact encodeUInt32_eq_append acc num v
  | bool => exact encodeBool_eq_append acc num v
  | text => exact encodeString_eq_append acc num v
  | bytes => exact encodeBytes_eq_append acc num v
  | nonEmptyMessage => exact encodeBytes_eq_append acc num v

private theorem encodeField_eq_append (acc : ByteArray) (f : FieldSpec) (v : f.kind.TypeOf) :
    encodeField acc f v = acc ++ encodeField ByteArray.empty f v := by
  unfold encodeField
  split
  · exact encodeOne_eq_append acc f.num f.kind v
  · exact ByteArray.append_empty.symm

private theorem encodeSchemaAux_eq_append (acc : ByteArray) (s : ProtoSchema) (vs : HValues s) :
    encodeSchemaAux acc s vs = acc ++ encodeSchema s vs := by
  induction s generalizing acc with
  | nil => exact ByteArray.append_empty.symm
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    show encodeSchemaAux (encodeField acc f v) fs vs =
      acc ++ encodeSchemaAux (encodeField ByteArray.empty f v) fs vs
    rw [ih (encodeField acc f v) vs, ih (encodeField ByteArray.empty f v) vs,
      encodeField_eq_append acc f v, ByteArray.append_assoc]

public theorem encodeSchema_cons (f : FieldSpec) (fs : ProtoSchema)
    (v : f.kind.TypeOf) (vs : HValues fs) :
    encodeSchema (f :: fs) (v, vs) = encodeField ByteArray.empty f v ++ encodeSchema fs vs :=
  encodeSchemaAux_eq_append (encodeField ByteArray.empty f v) fs vs

public theorem encodeSchema_nil : encodeSchema [] PUnit.unit = ByteArray.empty := rfl

/-! ### 1. `decodeFields_encodeSchema` -/

private theorem decodeFieldsAux_step_one (f : FieldSpec) (v : f.kind.TypeOf)
    (hnum : f.num < 2 ^ 29)
    (hfit : Fits64Field f.kind v)
    (pre post : ByteArray) (out : Array Field) :
    decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ f.kind.encodeOne ByteArray.empty f.num v ++ post))
      pre.size out =
    decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ f.kind.encodeOne ByteArray.empty f.num v ++ post))
      (pre.size + (f.kind.encodeOne ByteArray.empty f.num v).size)
      (out.push ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩) := by
  rcases f with ⟨num, kind, emitDefault⟩
  cases kind with
  | uint32 => exact decodeFieldsAux_step_uint32 num hnum v pre post out
  | bool => exact decodeFieldsAux_step_bool num hnum v pre post out
  | text => exact decodeFieldsAux_step_string num hnum v hfit pre post out
  | bytes => exact decodeFieldsAux_step_bytes num hnum v hfit pre post out
  | nonEmptyMessage => exact decodeFieldsAux_step_bytes num hnum v hfit pre post out

private theorem decodeFieldsAux_encodeSchema (s : ProtoSchema) (vs : HValues s)
    (hnums : ∀ f ∈ s, 0 < f.num ∧ f.num < 2 ^ 29)
    (hfits : Fits64Schema s vs)
    (pre post : ByteArray) (out : Array Field) :
    decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ encodeSchema s vs ++ post)) pre.size out =
    decodeFieldsAux (Bytes.Slice.ofByteArray (pre ++ encodeSchema s vs ++ post))
      (pre.size + (encodeSchema s vs).size) (out ++ (rawFields s vs).toArray) := by
  induction s generalizing pre out with
  | nil =>
    rcases vs with ⟨⟩
    simp [rawFields, encodeSchema, encodeSchemaAux]
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    obtain ⟨hfFit, hfsFit⟩ := hfits
    have hfNum : f.num < 2 ^ 29 := (hnums f (List.mem_cons_self ..)).2
    have hfsNum : ∀ g ∈ fs, 0 < g.num ∧ g.num < 2 ^ 29 := fun g hg =>
      hnums g (List.mem_cons_of_mem f hg)
    rw [encodeSchema_cons]
    cases hemit : shouldEmit f v with
    | false =>
      have he : encodeField ByteArray.empty f v = ByteArray.empty := by simp [encodeField, hemit]
      rw [he, ByteArray.empty_append]
      simpa [rawFields, hemit] using ih vs hfsNum hfsFit pre out
    | true =>
      have he : encodeField ByteArray.empty f v = f.kind.encodeOne ByteArray.empty f.num v := by
        simp [encodeField, hemit]
      rw [he]
      let enc1 := f.kind.encodeOne ByteArray.empty f.num v
      let enc2 := encodeSchema fs vs
      let fld : Field := ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩
      have hassoc1 : pre ++ (enc1 ++ enc2) ++ post = pre ++ enc1 ++ (enc2 ++ post) := by
        simp only [ByteArray.append_assoc]
      have hassoc2 : pre ++ (enc1 ++ enc2) ++ post = (pre ++ enc1) ++ enc2 ++ post := by
        simp only [ByteArray.append_assoc]
      have hstep := decodeFieldsAux_step_one f v hfNum hfFit pre (enc2 ++ post) out
      have hrec := ih vs hfsNum hfsFit (pre ++ enc1) (out.push fld)
      rw [← hassoc1] at hstep
      rw [← hassoc2] at hrec
      rw [hstep, show pre.size + enc1.size = (pre ++ enc1).size from (ByteArray.size_append ..).symm,
        hrec]
      have hpos : (pre ++ enc1).size + enc2.size = pre.size + (enc1 ++ enc2).size := by
        simp only [ByteArray.size_append]; omega
      have hout : out.push fld ++ (rawFields fs vs).toArray =
          out ++ (fld :: rawFields fs vs).toArray := by
        apply Array.toList_inj.mp
        simp [Array.toList_append]
      rw [hpos, hout]
      simp [rawFields, hemit, fld, enc1, enc2]

/-- Decoding `encodeSchema s vs` with `Proto.Wire.decodeFields` recovers `rawFields s vs`. -/
public theorem decodeFields_encodeSchema (s : ProtoSchema) (vs : HValues s)
    (hnums : ∀ f ∈ s, 0 < f.num ∧ f.num < 2 ^ 29)
    (hfits : Fits64Schema s vs) :
    decodeFields (Bytes.Slice.ofByteArray (encodeSchema s vs)) =
      .ok (rawFields s vs).toArray := by
  unfold decodeFields
  have h := decodeFieldsAux_encodeSchema s vs hnums hfits ByteArray.empty ByteArray.empty #[]
  simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.zero_add,
    Array.empty_append] at h
  rw [h]
  exact decodeFieldsAux_end (encodeSchema s vs) (rawFields s vs).toArray

/-! ### 2. `projectSchema_rawFields` -/

private theorem isDefault_eq_default (k : ScalarKind) (v : k.TypeOf)
    (hd : k.isDefault v = true) : v = k.default := by
  cases k with
  | uint32 => simpa [ScalarKind.isDefault, ScalarKind.default] using hd
  | bool => cases v <;> simp [ScalarKind.isDefault, ScalarKind.default] at hd ⊢
  | text => exact String.isEmpty_iff.mp hd
  | bytes => exact ByteArray.ext (Array.eq_empty_of_size_eq_zero (by
      have : v.size = 0 := by simpa [ScalarKind.isDefault, ByteArray.isEmpty] using hd
      exact this))
  | nonEmptyMessage => exact ByteArray.ext (Array.eq_empty_of_size_eq_zero (by
      have : v.size = 0 := by simpa [ScalarKind.isDefault, ByteArray.isEmpty] using hd
      exact this))

private theorem lookupField_nil (num : Nat) (k : ScalarKind) :
    k.lookupField #[] num = none := by
  cases k with
  | uint32 => exact fieldUInt32?_nil num
  | bool => simp [ScalarKind.lookupField, fieldUInt32?_nil]
  | text => exact fieldString?_nil num
  | bytes => exact fieldBytes?_nil num
  | nonEmptyMessage => exact fieldBytes?_nil num

private theorem lookupField_cons_skip (f : Field) (rest : List Field) (num : Nat) (k : ScalarKind)
    (hne : f.number ≠ num) :
    k.lookupField ⟨f :: rest⟩ num = k.lookupField ⟨rest⟩ num := by
  cases k with
  | uint32 => exact fieldUInt32?_cons_skip f rest num (.inl hne)
  | bool => simp [ScalarKind.lookupField, fieldUInt32?_cons_skip f rest num (.inl hne)]
  | text => exact fieldString?_cons_skip f rest num (.inl hne)
  | bytes => exact fieldBytes?_cons_skip f rest num (.inl hne)
  | nonEmptyMessage => exact fieldBytes?_cons_skip f rest num (.inl hne)

private theorem lookupField_cons_match (num : Nat) (k : ScalarKind) (v : k.TypeOf) (rest : List Field) :
    k.lookupField ⟨⟨num, k.wireType, k.fieldPayload v⟩ :: rest⟩ num = some v := by
  cases k with
  | uint32 => exact fieldUInt32?_cons_match_encoded _ rest num v rfl rfl rfl
  | bool =>
    simp only [ScalarKind.lookupField, ScalarKind.wireType, ScalarKind.fieldPayload]
    rw [fieldUInt32?_cons_match_encoded _ rest num (if v then 1 else 0) rfl rfl rfl]
    cases v <;> decide
  | text => exact fieldString?_cons_match_utf8 _ rest num v rfl rfl rfl
  | bytes => exact fieldBytes?_cons_match _ rest num rfl rfl
  | nonEmptyMessage => exact fieldBytes?_cons_match _ rest num rfl rfl

private theorem mem_rawFields_spec {s : ProtoSchema} {vs : HValues s} {fld : Field}
    (hmem : fld ∈ rawFields s vs) : ∃ g ∈ s, fld.number = g.num := by
  induction s with
  | nil => cases hmem
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    change fld ∈ (if shouldEmit f v then
        ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩ :: rawFields fs vs
      else rawFields fs vs) at hmem
    split at hmem
    · rcases List.mem_cons.mp hmem with rfl | htail
      · exact ⟨f, List.mem_cons_self .., rfl⟩
      · obtain ⟨g, hg, heq⟩ := ih htail
        exact ⟨g, List.mem_cons_of_mem f hg, heq⟩
    · obtain ⟨g, hg, heq⟩ := ih hmem
      exact ⟨g, List.mem_cons_of_mem f hg, heq⟩

private theorem mem_rawFields_num {s : ProtoSchema} {vs : HValues s} {fld : Field}
    (hmem : fld ∈ rawFields s vs) : fld.number ∈ s.map FieldSpec.num :=
  let ⟨g, hg, heq⟩ := mem_rawFields_spec hmem
  List.mem_map.mpr ⟨g, hg, heq.symm⟩

private theorem lookupField_not_mem (fields : List Field) (num : Nat) (k : ScalarKind)
    (hnot : ∀ fld ∈ fields, fld.number ≠ num) :
    k.lookupField ⟨fields⟩ num = none := by
  induction fields with
  | nil => exact lookupField_nil num k
  | cons fld rest ih =>
    rw [lookupField_cons_skip fld rest num k (hnot fld (List.mem_cons_self ..))]
    exact ih (fun g hg => hnot g (List.mem_cons_of_mem fld hg))

private theorem projectSchema_cons_skip (f : Field) (rest : List Field) (s : ProtoSchema)
    (hnot : f.number ∉ s.map FieldSpec.num) :
    projectSchema ⟨f :: rest⟩ s = projectSchema ⟨rest⟩ s := by
  induction s with
  | nil => rfl
  | cons g gs ih =>
    have hne : f.number ≠ g.num := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hrest : f.number ∉ gs.map FieldSpec.num := fun h => hnot (List.mem_cons_of_mem g.num h)
    unfold projectSchema
    rw [lookupField_cons_skip f rest g.num g.kind hne, ih hrest]

/-- Projecting `rawFields s vs` back through `s` recovers `vs` whenever field
numbers are pairwise distinct, including omitted proto3 default fields. -/
public theorem projectSchema_rawFields (s : ProtoSchema) (vs : HValues s)
    (hdistinct : (s.map FieldSpec.num).Pairwise (· ≠ ·)) :
    projectSchema (rawFields s vs).toArray s = vs := by
  induction s with
  | nil => rfl
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    rw [List.map_cons, List.pairwise_cons] at hdistinct
    obtain ⟨hhead, htail⟩ := hdistinct
    change ((f.kind.lookupField (if shouldEmit f v then
        ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩ :: rawFields fs vs
      else rawFields fs vs).toArray f.num).getD f.kind.default,
      projectSchema (if shouldEmit f v then
        ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩ :: rawFields fs vs
      else rawFields fs vs).toArray fs) = (v, vs)
    cases hemit : shouldEmit f v with
    | false =>
      have hdef : f.kind.isDefault v = true := by
        unfold shouldEmit at hemit
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hemit
        exact hemit.2
      have hnone : f.kind.lookupField (rawFields fs vs).toArray f.num = none :=
        lookupField_not_mem (rawFields fs vs) f.num f.kind fun fld hmem heq =>
          hhead fld.number (mem_rawFields_num hmem) heq.symm
      simp only [Bool.false_eq_true, ↓reduceIte, hnone, Option.getD_none,
        isDefault_eq_default f.kind v hdef, ih vs htail]
    | true =>
      have hmatch : f.kind.lookupField
          (⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩ :: rawFields fs vs).toArray f.num =
          some v := lookupField_cons_match f.num f.kind v (rawFields fs vs)
      have hskip : projectSchema
          (⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩ :: rawFields fs vs).toArray fs =
          projectSchema (rawFields fs vs).toArray fs :=
        projectSchema_cons_skip _ _ fs fun hmem => hhead f.num hmem rfl
      simp only [↓reduceIte, hmatch, Option.getD_some, hskip, ih vs htail]

/-! ### 3. `decodeStrict_encodeSchema` -/

/-- Exact loop body of `Strict.decodeStrict` (with `allowUnknown = false`). -/
private def strictStep (bytes : ByteArray) (fieldsSpec : Array Strict.FieldKind)
    (label : String) (st : Array Bool × Array Field × Nat) :
    Except String (ForInStep (Array Bool × Array Field × Nat)) :=
  let (seen, out, pos) := st
  if (pos == bytes.size) = true then pure (.done st)
  else do
    let (key, start) ← Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) pos label
    if (key / 8 == 0) = true then
      throw s!"invalid {label} field number"
    else
      let index := key / 8 - 1
      match fieldsSpec[index]? with
      | none => throw s!"unknown {label} field"
      | some expected =>
        let wire := expected.wireType
        if (key % 8 == wire.toNat && !seen.getD index false) = true then
          let (value, next) ← Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label
          match wire with
          | .varint =>
            pure (.yield (seen.setIfInBounds index true,
              out.push ⟨index + 1, wire, encodeVarint ByteArray.empty value.toUInt64⟩, next))
          | .lengthDelimited =>
            let finish := next + value
            if finish ≤ bytes.size then
              let slice := bytes.extract next finish
              match expected with
              | .text =>
                if (String.fromUTF8? slice).isSome = true then
                  pure (.yield (seen.setIfInBounds index true, out.push ⟨index + 1, wire, slice⟩, finish))
                else throw s!"invalid {label} text"
              | .nonEmptyMessage =>
                if (value == 0) = true then throw s!"empty {label} submessage"
                else pure (.yield (seen.setIfInBounds index true, out.push ⟨index + 1, wire, slice⟩, finish))
              | .bytes | .uint32 =>
                pure (.yield (seen.setIfInBounds index true, out.push ⟨index + 1, wire, slice⟩, finish))
            else throw s!"truncated {label} field"
          | .fixed64 | .fixed32 | .startGroup | .endGroup =>
            throw s!"unsupported {label} wire type"
        else throw s!"wrong wire type or repeated {label} field"

private theorem key_nat_parts (field : Nat) (hf : field < 2 ^ 29) (wt : WireType) :
    let key := (field <<< 3) + wt.toNat
    key < UInt32.size ∧ key / 8 = field ∧ key % 8 = wt.toNat := by
  have hwt : wt.toNat < 8 := by cases wt <;> decide
  have hfit : (field <<< 3) + wt.toNat < UInt32.size := by
    rw [Nat.shiftLeft_eq]
    have : 2 ^ 29 * 2 ^ 3 = UInt32.size := by decide
    omega
  refine ⟨hfit, ?_, ?_⟩
  · rw [Nat.shiftLeft_eq]; omega
  · rw [Nat.shiftLeft_eq]; omega

private theorem strictStep_bytes (fieldsSpec : Array Strict.FieldKind) (index : Nat)
    (expected : Strict.FieldKind) (hspec : fieldsSpec[index]? = some expected)
    (b : ByteArray)
    (hkind : expected = .bytes ∨
      (expected = .text ∧ (String.fromUTF8? b).isSome = true) ∨
      (expected = .nonEmptyMessage ∧ 0 < b.size))
    (hidx : index + 1 < 2 ^ 29) (hb : b.size < UInt32.size)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD index false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ encodeBytes ByteArray.empty (index + 1) b ++ post) fieldsSpec label
      (seen, out, pre.size) =
      .ok (.yield (seen.setIfInBounds index true, out.push ⟨index + 1, .lengthDelimited, b⟩,
        pre.size + (encodeBytes ByteArray.empty (index + 1) b).size)) := by
  let field := index + 1
  let bytes := pre ++ encodeBytes ByteArray.empty field b ++ post
  let keyNat := (field <<< 3) + WireType.lengthDelimited.toNat
  let keyBytes := encodeKey ByteArray.empty field .lengthDelimited
  let lenBytes := encodeVarint ByteArray.empty b.size.toUInt64
  have henc : encodeBytes ByteArray.empty field b = keyBytes ++ lenBytes ++ b := by
    unfold encodeBytes Bytes.Pool.pushBytes
    dsimp only
    rw [encodeVarint_eq_append keyBytes b.size.toUInt64]
  have hkpos : 0 < keyBytes.size := varint_grows ByteArray.empty _
  have hbytes1 : bytes = pre ++ keyBytes ++ (lenBytes ++ b ++ post) := by
    dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hbytes2 : bytes = (pre ++ keyBytes) ++ lenBytes ++ (b ++ post) := by
    dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hbytes3 : bytes = (pre ++ keyBytes ++ lenBytes) ++ b ++ post := by
    dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hne : (pre.size == bytes.size) = false := by
    have hlt : pre.size < bytes.size := by
      rw [hbytes1]; simp only [ByteArray.size_append]; omega
    simp [Nat.ne_of_lt hlt]
  obtain ⟨hkeyFit, hdiv, hmod⟩ := key_nat_parts field hidx .lengthDelimited
  have hread1 : Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) pre.size label =
      .ok (keyNat, pre.size + keyBytes.size) := by
    rw [hbytes1]
    exact readUInt32_encodeVarint keyNat hkeyFit pre (lenBytes ++ b ++ post) label
  have hread2 : Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) (pre.size + keyBytes.size) label =
      .ok (b.size, pre.size + keyBytes.size + lenBytes.size) := by
    rw [hbytes2]
    have h := readUInt32_encodeVarint b.size hb (pre ++ keyBytes) (b ++ post) label
    simp only [ByteArray.size_append] at h
    exact h
  have hwt : expected.wireType = .lengthDelimited := by
    rcases hkind with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hfin : pre.size + keyBytes.size + lenBytes.size + b.size ≤ bytes.size := by
    rw [hbytes3]; simp only [ByteArray.size_append]; omega
  have hextract : bytes.extract (pre.size + keyBytes.size + lenBytes.size)
      (pre.size + keyBytes.size + lenBytes.size + b.size) = b := by
    rw [hbytes3]
    have h := extract_mid (pre ++ keyBytes ++ lenBytes) b post
    simp only [ByteArray.size_append] at h
    exact h
  have hsz : pre.size + (encodeBytes ByteArray.empty field b).size =
      pre.size + keyBytes.size + lenBytes.size + b.size := by
    rw [henc, ByteArray.size_append, ByteArray.size_append]; omega
  unfold strictStep
  change (if (pre.size == bytes.size) = true then _ else _) = _
  rw [hne]
  dsimp only [bind, Except.bind]
  rw [hread1]
  dsimp only
  rw [hdiv, show (field == 0) = false by simp [field]]
  have hwt_beq : (keyNat % 8 == expected.wireType.toNat) = true := by
    rw [hmod, hwt]; exact beq_self_eq_true _
  rw [show (field - 1) = index by omega]
  simp only [Bool.false_eq_true, ↓reduceIte, hspec, hwt_beq, hseen, Bool.not_false, Bool.and_self]
  rw [hread2]
  dsimp only
  rcases hkind with rfl | ⟨rfl, hutf8⟩ | ⟨rfl, hpos⟩
  · dsimp only [Strict.FieldKind.wireType]
    rw [ite_eq_left hfin, hextract, hsz]; rfl
  · dsimp only [Strict.FieldKind.wireType]
    rw [ite_eq_left hfin, hextract, ite_eq_left hutf8, hsz]; rfl
  · dsimp only [Strict.FieldKind.wireType]
    have hne0 : (b.size == 0) = false := by simp [Nat.ne_of_gt hpos]
    rw [ite_eq_left hfin, hextract, hne0, ite_eq_right (by simp), hsz]; rfl

private theorem strictStep_uint32 (fieldsSpec : Array Strict.FieldKind) (index : Nat)
    (hspec : fieldsSpec[index]? = some .uint32)
    (hidx : index + 1 < 2 ^ 29) (v : UInt32)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD index false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ encodeUInt32 ByteArray.empty (index + 1) v ++ post) fieldsSpec label
      (seen, out, pre.size) =
      .ok (.yield (seen.setIfInBounds index true,
        out.push ⟨index + 1, .varint, encodeVarint ByteArray.empty v.toUInt64⟩,
        pre.size + (encodeUInt32 ByteArray.empty (index + 1) v).size)) := by
  let field := index + 1
  let bytes := pre ++ encodeUInt32 ByteArray.empty field v ++ post
  let keyNat := (field <<< 3) + WireType.varint.toNat
  let keyBytes := encodeKey ByteArray.empty field .varint
  let valBytes := encodeVarint ByteArray.empty v.toUInt64
  have henc : encodeUInt32 ByteArray.empty field v = keyBytes ++ valBytes := by
    change encodeVarint keyBytes v.toUInt64 = keyBytes ++ valBytes
    exact encodeVarint_eq_append keyBytes v.toUInt64
  have hkpos : 0 < keyBytes.size := varint_grows ByteArray.empty _
  have hbytes1 : bytes = pre ++ keyBytes ++ (valBytes ++ post) := by
    dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hbytes2 : bytes = (pre ++ keyBytes) ++ valBytes ++ post := by
    dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hne : (pre.size == bytes.size) = false := by
    have hlt : pre.size < bytes.size := by
      rw [hbytes1]; simp only [ByteArray.size_append]; omega
    simp [Nat.ne_of_lt hlt]
  obtain ⟨hkeyFit, hdiv, hmod⟩ := key_nat_parts field hidx .varint
  have hread1 : Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) pre.size label =
      .ok (keyNat, pre.size + keyBytes.size) := by
    rw [hbytes1]
    exact readUInt32_encodeVarint keyNat hkeyFit pre (valBytes ++ post) label
  have hto : v.toNat.toUInt64 = v.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', UInt32.toNat_toUInt64,
      Nat.mod_eq_of_lt (Nat.lt_trans v.toNat_lt (by decide))]
  have hread2 : Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) (pre.size + keyBytes.size) label =
      .ok (v.toNat, pre.size + keyBytes.size + valBytes.size) := by
    rw [hbytes2]
    have h := readUInt32_encodeVarint v.toNat v.toNat_lt (pre ++ keyBytes) post label
    simp only [ByteArray.size_append, hto] at h
    exact h
  have hsz : pre.size + (encodeUInt32 ByteArray.empty field v).size =
      pre.size + keyBytes.size + valBytes.size := by
    rw [henc, ByteArray.size_append]; omega
  unfold strictStep
  change (if (pre.size == bytes.size) = true then _ else _) = _
  rw [hne]
  dsimp only [bind, Except.bind]
  rw [hread1]
  dsimp only
  rw [hdiv, show (field == 0) = false by simp [field]]
  have hwt_beq : (keyNat % 8 == WireType.varint.toNat) = true := by
    rw [hmod]; exact beq_self_eq_true _
  rw [show (field - 1) = index by omega]
  simp only [Bool.false_eq_true, ↓reduceIte, hspec, Strict.FieldKind.wireType, hwt_beq,
    hseen, Bool.not_false, Bool.and_self]
  rw [hread2]
  dsimp only
  rw [hto, hsz]
  rfl

private theorem strictStep_one (fieldsSpec : Array Strict.FieldKind) (f : FieldSpec)
    (v : f.kind.TypeOf) (hpos : 0 < f.num) (hlt : f.num < 2 ^ 29)
    (hspec : ∃ k, f.kind.toStrict? = some k ∧ fieldsSpec[f.num - 1]? = some k)
    (hfit : FitsStrictField f v)
    (hemit : shouldEmit f v = true)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD (f.num - 1) false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ f.kind.encodeOne ByteArray.empty f.num v ++ post) fieldsSpec label
      (seen, out, pre.size) =
      .ok (.yield (seen.setIfInBounds (f.num - 1) true,
        out.push ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩,
        pre.size + (f.kind.encodeOne ByteArray.empty f.num v).size)) := by
  obtain ⟨k, hk, hslot⟩ := hspec
  have hsucc : f.num - 1 + 1 = f.num := by omega
  have hidx : f.num - 1 + 1 < 2 ^ 29 := by omega
  rcases f with ⟨num, kind, emitDefault⟩
  cases kind with
  | uint32 =>
    simp [ScalarKind.toStrict?] at hk; subst hk
    simpa [hsucc, ScalarKind.encodeOne, ScalarKind.wireType, ScalarKind.fieldPayload] using
      strictStep_uint32 fieldsSpec (num - 1) hslot hidx v pre post seen hseen out label
  | bool =>
    simp [ScalarKind.toStrict?] at hk; subst hk
    simpa [hsucc, ScalarKind.encodeOne, ScalarKind.wireType, ScalarKind.fieldPayload, encodeBool] using
      strictStep_uint32 fieldsSpec (num - 1) hslot hidx (if v then 1 else 0) pre post seen hseen out label
  | text =>
    simp [ScalarKind.toStrict?] at hk; subst hk
    have hs : v.toUTF8.size < UInt32.size := hfit
    have heq : encodeString ByteArray.empty num v = encodeBytes ByteArray.empty num v.toUTF8 := rfl
    have hstep := strictStep_bytes fieldsSpec (num - 1) .text hslot v.toUTF8
      (.inr (.inl ⟨rfl, by rw [fromUTF8?_toUTF8]; rfl⟩)) hidx hs pre post seen hseen out label
    simpa only [hsucc, ScalarKind.encodeOne, ScalarKind.wireType, ScalarKind.fieldPayload, heq] using hstep
  | bytes =>
    simp [ScalarKind.toStrict?] at hk; subst hk
    have hb : v.size < UInt32.size := hfit
    simpa [hsucc, ScalarKind.encodeOne, ScalarKind.wireType, ScalarKind.fieldPayload] using
      strictStep_bytes fieldsSpec (num - 1) .bytes hslot v (.inl rfl) hidx hb pre post seen hseen out label
  | nonEmptyMessage =>
    simp [ScalarKind.toStrict?] at hk; subst hk
    have hpair : (shouldEmit ⟨num, .nonEmptyMessage, emitDefault⟩ v = true → 0 < v.size) ∧
        v.size < UInt32.size := hfit
    simpa [hsucc, ScalarKind.encodeOne, ScalarKind.wireType, ScalarKind.fieldPayload] using
      strictStep_bytes fieldsSpec (num - 1) .nonEmptyMessage hslot v
        (.inr (.inr ⟨rfl, hpair.1 hemit⟩)) hidx hpair.2 pre post seen hseen out label

private theorem decodeStrict_false_eq (bytes : ByteArray) (fieldsSpec : Array Strict.FieldKind)
    (required : Nat → Bool) (limit : Nat) (label : String) (hsize : bytes.size ≤ limit) :
    Strict.decodeStrict bytes fieldsSpec required (some limit) label false = (do
      let (seen, out, pos) ← forIn (m := Except String) [:fieldsSpec.size]
        (Array.replicate fieldsSpec.size false, #[], 0)
        (fun _ st => strictStep bytes fieldsSpec label st)
      if (pos == bytes.size) = true then
        forIn (m := Except String) [:fieldsSpec.size] PUnit.unit fun index _ =>
          if required (index + 1) = true then
            if seen.getD index false = true then pure (.yield PUnit.unit)
            else throw s!"missing {label} field"
          else pure (.yield PUnit.unit)
        pure out
      else throw s!"extra {label} fields") := by
  unfold Strict.decodeStrict
  simp only [hsize, ↓reduceIte, Bool.false_eq_true]
  refine congrArg (fun g => Bind.bind (forIn (m := Except String) [:fieldsSpec.size]
    (Array.replicate fieldsSpec.size false, #[], 0) g) _) ?_
  funext _ st
  unfold strictStep
  by_cases hpos : (st.2.2 == bytes.size) = true
  · simp [hpos]
  · simp only [hpos]
    cases Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) st.2.2 label with
    | error e => rfl
    | ok p =>
      rcases p with ⟨key, start⟩
      cases hzero : (key / 8 == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hzero]
        cases fieldsSpec[key / 8 - 1]? with
        | none => rfl
        | some expected =>
          dsimp only
          cases hok : (key % 8 == expected.wireType.toNat && !st.1.getD (key / 8 - 1) false)
          · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [↓reduceIte]
            cases Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label with
            | error e => rfl
            | ok q =>
              rcases q with ⟨value, next⟩
              cases expected
              · rfl
              · dsimp only [Strict.FieldKind.wireType]
                by_cases hf : next + value ≤ bytes.size <;> simp only [hf, ↓reduceIte]
                · by_cases hu : (String.fromUTF8? (bytes.extract next (next + value))).isSome = true <;>
                    simp only [hu, ↓reduceIte] <;> rfl
                · rfl
              · dsimp only [Strict.FieldKind.wireType]
                by_cases hf : next + value ≤ bytes.size <;> simp only [hf, ↓reduceIte] <;> rfl
              · dsimp only [Strict.FieldKind.wireType]
                by_cases hf : next + value ≤ bytes.size <;> simp only [hf, ↓reduceIte]
                · by_cases hv : (value == 0) = true <;> simp only [hv, ↓reduceIte] <;> rfl
                · rfl
      · simp only [↓reduceIte, hzero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

private theorem getD_setIfInBounds_ne (arr : Array Bool) (i j : Nat) (v : Bool) (hne : i ≠ j) :
    (arr.setIfInBounds i v).getD j false = arr.getD j false := by
  have hsz : (arr.setIfInBounds i v).size = arr.size := by simp [Array.size_setIfInBounds]
  by_cases hj : j < arr.size
  · simp only [Array.getD, hsz, hj, ↓reduceDIte]
    exact Array.getElem_setIfInBounds_ne hj hne
  · simp only [Array.getD, hsz, hj, ↓reduceDIte]

private theorem getD_setIfInBounds_self (arr : Array Bool) (i : Nat) (v : Bool) (hi : i < arr.size) :
    (arr.setIfInBounds i v).getD i false = v := by
  have hsz : (arr.setIfInBounds i v).size = arr.size := by simp [Array.size_setIfInBounds]
  simp only [Array.getD, hsz, hi, ↓reduceDIte]
  exact Array.getElem_setIfInBounds_self (by rwa [hsz])

/-- Mark every emitted field's 0-based slot in `seen`. -/
private def markSeen (seen : Array Bool) : List Field → Array Bool
  | [] => seen
  | fld :: rest => markSeen (seen.setIfInBounds (fld.number - 1) true) rest

private theorem markSeen_getD_true (seen : Array Bool) (flds : List Field) (idx : Nat)
    (hidx : idx < seen.size)
    (hpre : seen.getD idx false = true ∨ ∃ fld ∈ flds, fld.number - 1 = idx) :
    (markSeen seen flds).getD idx false = true := by
  induction flds generalizing seen with
  | nil =>
    rcases hpre with h | ⟨_, hmem, _⟩
    · exact h
    · cases hmem
  | cons fld rest ih =>
    apply ih (seen.setIfInBounds (fld.number - 1) true) (by simpa [Array.size_setIfInBounds] using hidx)
    by_cases heq : fld.number - 1 = idx
    · left; rw [heq]; exact getD_setIfInBounds_self seen idx true hidx
    · rcases hpre with h | ⟨g, hg, hgeq⟩
      · left; rw [getD_setIfInBounds_ne seen (fld.number - 1) idx true heq]; exact h
      · right
        rcases List.mem_cons.mp hg with rfl | htail
        · exact absurd hgeq heq
        · exact ⟨g, htail, hgeq⟩

private theorem forIn_range_loop_done (bytes : ByteArray) (fieldsSpec : Array Strict.FieldKind)
    (label : String) (fuel : Nat) (seen : Array Bool) (out : Array Field) :
    forIn (m := Except String) (List.range fuel) (seen, out, bytes.size)
      (fun _ st => strictStep bytes fieldsSpec label st) = .ok (seen, out, bytes.size) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    rw [List.range_succ_eq_map, List.forIn_cons]
    simp [strictStep, bind, Except.bind, pure, Except.pure]

private theorem forIn_strict_schema (fieldsSpec : Array Strict.FieldKind) (label : String)
    (s : ProtoSchema) (vs : HValues s) (fuel : Nat)
    (hfuel : (rawFields s vs).length ≤ fuel)
    (hnums : ValidFieldNums s)
    (hspec : StrictSpecOk fieldsSpec s)
    (hfits : FitsStrictSchema s vs)
    (pre : ByteArray) (seen : Array Bool)
    (hseen : ∀ f ∈ s, seen.getD (f.num - 1) false = false)
    (out : Array Field) :
    forIn (m := Except String) (List.range fuel) (seen, out, pre.size)
      (fun _ st => strictStep (pre ++ encodeSchema s vs) fieldsSpec label st) =
    .ok (markSeen seen (rawFields s vs), out ++ (rawFields s vs).toArray,
      (pre ++ encodeSchema s vs).size) := by
  induction s generalizing fuel pre seen out with
  | nil =>
    rcases vs with ⟨⟩
    simpa [encodeSchema, encodeSchemaAux, rawFields, markSeen] using
      forIn_range_loop_done pre fieldsSpec label fuel seen out
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    obtain ⟨hbounds, hpairwise⟩ := hnums
    rw [List.map_cons, List.pairwise_cons] at hpairwise
    obtain ⟨hhead, htail⟩ := hpairwise
    obtain ⟨hfFit, hfsFit⟩ := hfits
    have hfBounds := hbounds f (List.mem_cons_self ..)
    have hfsNums : ValidFieldNums fs :=
      ⟨fun g hg => hbounds g (List.mem_cons_of_mem f hg), htail⟩
    have hfsSpec : StrictSpecOk fieldsSpec fs := fun g hg =>
      hspec g (List.mem_cons_of_mem f hg)
    rw [encodeSchema_cons]
    cases hemit : shouldEmit f v with
    | false =>
      have he : encodeField ByteArray.empty f v = ByteArray.empty := by simp [encodeField, hemit]
      rw [he, ByteArray.empty_append]
      simpa [rawFields, hemit] using ih vs fuel (by simpa [rawFields, hemit] using hfuel)
        hfsNums hfsSpec hfsFit pre seen (fun g hg => hseen g (List.mem_cons_of_mem f hg)) out
    | true =>
      have hlen : (rawFields fs vs).length + 1 ≤ fuel := by simpa [rawFields, hemit] using hfuel
      cases fuel with
      | zero => omega
      | succ fuel' =>
        have he : encodeField ByteArray.empty f v = f.kind.encodeOne ByteArray.empty f.num v := by
          simp [encodeField, hemit]
        rw [he, List.range_succ_eq_map, List.forIn_cons]
        let enc1 := f.kind.encodeOne ByteArray.empty f.num v
        let enc2 := encodeSchema fs vs
        let fld : Field := ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩
        have hstep := strictStep_one fieldsSpec f v hfBounds.1 hfBounds.2
          (hspec f (List.mem_cons_self ..)) hfFit hemit pre enc2 seen
          (hseen f (List.mem_cons_self ..)) out label
        have hassoc : pre ++ (enc1 ++ enc2) = pre ++ enc1 ++ enc2 :=
          ByteArray.append_assoc.symm
        rw [hassoc, hstep]
        dsimp only [bind, Except.bind]
        have hrangeMap : forIn (m := Except String) (List.map Nat.succ (List.range fuel'))
            (seen.setIfInBounds (f.num - 1) true, out.push fld, pre.size + enc1.size)
            (fun _ st => strictStep (pre ++ enc1 ++ enc2) fieldsSpec label st) =
          forIn (m := Except String) (List.range fuel')
            (seen.setIfInBounds (f.num - 1) true, out.push fld, (pre ++ enc1).size)
            (fun _ st => strictStep ((pre ++ enc1) ++ enc2) fieldsSpec label st) := by
          rw [ByteArray.size_append, List.forIn_map]
        rw [hrangeMap]
        have hseen' : ∀ g ∈ fs, (seen.setIfInBounds (f.num - 1) true).getD (g.num - 1) false = false := by
          intro g hg
          have hne : f.num - 1 ≠ g.num - 1 := by
            have hne' : f.num ≠ g.num := hhead g.num (List.mem_map.mpr ⟨g, hg, rfl⟩)
            have hgPos : 0 < g.num := (hbounds g (List.mem_cons_of_mem f hg)).1
            omega
          rw [getD_setIfInBounds_ne seen (f.num - 1) (g.num - 1) true hne]
          exact hseen g (List.mem_cons_of_mem f hg)
        rw [ih vs fuel' (by omega) hfsNums hfsSpec hfsFit (pre ++ enc1)
          (seen.setIfInBounds (f.num - 1) true) hseen' (out.push fld)]
        have hout : out.push fld ++ (rawFields fs vs).toArray =
            out ++ (fld :: rawFields fs vs).toArray := by
          apply Array.toList_inj.mp
          simp [Array.toList_append]
        simp [rawFields, hemit, markSeen, fld, hout, enc2]

private theorem rawFields_map_nodup (s : ProtoSchema) (vs : HValues s)
    (hpos : ∀ g ∈ s, 0 < g.num)
    (hp : (s.map FieldSpec.num).Pairwise (· ≠ ·)) :
    ((rawFields s vs).map (fun fld => fld.number - 1)).Nodup := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    rw [List.map_cons, List.pairwise_cons] at hp
    have hfpos := hpos f (List.mem_cons_self ..)
    have hfspos : ∀ g ∈ fs, 0 < g.num := fun g hg => hpos g (List.mem_cons_of_mem f hg)
    change ((if shouldEmit f v then
        ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩ :: rawFields fs vs
      else rawFields fs vs).map (fun fld => fld.number - 1)).Nodup
    split
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih vs hfspos hp.2⟩
      obtain ⟨fld, hfmem, hfEq⟩ := List.mem_map.mp hmem
      obtain ⟨g, hg, hgEq⟩ := mem_rawFields_spec hfmem
      have hgpos := hfspos g hg
      have hne := hp.1 g.num (List.mem_map.mpr ⟨g, hg, rfl⟩)
      dsimp only at hfEq
      omega
    · exact ih vs hfspos hp.2

private theorem rawFields_length_le (fieldsSpec : Array Strict.FieldKind)
    (s : ProtoSchema) (vs : HValues s)
    (hnums : ValidFieldNums s) (hspec : StrictSpecOk fieldsSpec s) :
    (rawFields s vs).length ≤ fieldsSpec.size := by
  have hsub : ((rawFields s vs).map (fun fld => fld.number - 1)).Nodup :=
    rawFields_map_nodup s vs (fun g hg => (hnums.1 g hg).1) hnums.2
  have hmemLt : ∀ x ∈ (rawFields s vs).map (fun fld => fld.number - 1), x < fieldsSpec.size := by
    intro x hx
    obtain ⟨fld, hfm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨g, hg, heq⟩ := mem_rawFields_spec hfm
    obtain ⟨_, _, hslot⟩ := hspec g hg
    rw [heq]
    exact Decidable.byContradiction fun hge => by
      simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hslot
  have hsubset : ((rawFields s vs).map (fun fld => fld.number - 1)) ⊆ List.range fieldsSpec.size :=
    fun x hx => List.mem_range.mpr (hmemLt x hx)
  have hcard : ((rawFields s vs).map (fun fld => fld.number - 1)).length ≤
      (List.range fieldsSpec.size).length :=
    List.Nodup.length_le_of_subset hsub hsubset
  simpa using hcard

private theorem required_emitted_in_rawFields {required : Nat → Bool}
    {s : ProtoSchema} {vs : HValues s}
    (hall : AllRequiredEmitted required s vs)
    {f : FieldSpec} (hf : f ∈ s) (hreq : required f.num = true) :
    ∃ fld ∈ rawFields s vs, fld.number = f.num := by
  induction s with
  | nil => cases hf
  | cons g gs ih =>
    rcases vs with ⟨v, vs⟩
    obtain ⟨hg, hgs⟩ := hall
    show ∃ fld ∈ (if shouldEmit g v then
        ⟨g.num, g.kind.wireType, g.kind.fieldPayload v⟩ :: rawFields gs vs
      else rawFields gs vs), fld.number = f.num
    rcases List.mem_cons.mp hf with rfl | htail
    · have he := hg hreq
      simp only [he, ↓reduceIte]
      exact ⟨_, List.mem_cons_self .., rfl⟩
    · obtain ⟨fld, hfm, hfn⟩ := ih hgs htail
      split
      · exact ⟨fld, List.mem_cons_of_mem _ hfm, hfn⟩
      · exact ⟨fld, hfm, hfn⟩

private theorem forIn_legacy_range_eq {β : Type} (n : Nat) (init : β)
    (f : Nat → β → Except String (ForInStep β)) :
    forIn (m := Except String) [:n] init f = forIn (m := Except String) (List.range n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  change forIn (m := Except String) (List.range' 0 ((n - 0 + 1 - 1) / 1) 1) init f = _
  rw [show (n - 0 + 1 - 1) / 1 = n by omega, ← List.range_eq_range']

/-- `Strict.decodeStrict` accepts `encodeSchema s vs` and returns `rawFields s vs`
for any valid schema whose emitted fields fit `UInt32` (and `nonEmptyMessage` fields
are non-empty) and satisfy `required`. -/
public theorem decodeStrict_encodeSchema (fieldsSpec : Array Strict.FieldKind)
    (required : Nat → Bool) (maxBytes : Nat) (label : String)
    (s : ProtoSchema) (vs : HValues s)
    (hnums : ValidFieldNums s)
    (hspec : StrictSpecOk fieldsSpec s)
    (hreq : AllRequiredEmitted required s vs)
    (hreqCov : ∀ idx < fieldsSpec.size, required (idx + 1) = true → ∃ f ∈ s, f.num = idx + 1)
    (hfits : FitsStrictSchema s vs)
    (hsize : (encodeSchema s vs).size ≤ maxBytes) :
    Strict.decodeStrict (encodeSchema s vs) fieldsSpec required (some maxBytes) label =
      .ok (rawFields s vs).toArray := by
  rw [decodeStrict_false_eq (encodeSchema s vs) fieldsSpec required maxBytes label hsize]
  have hlen : (rawFields s vs).length ≤ fieldsSpec.size :=
    rawFields_length_le fieldsSpec s vs hnums hspec
  have hrange : forIn (m := Except String) [:fieldsSpec.size]
      (Array.replicate fieldsSpec.size false, #[], 0)
      (fun _ st => strictStep (encodeSchema s vs) fieldsSpec label st) =
    .ok (markSeen (Array.replicate fieldsSpec.size false) (rawFields s vs),
      (rawFields s vs).toArray, (encodeSchema s vs).size) := by
    rw [forIn_legacy_range_eq]
    have hloop := forIn_strict_schema fieldsSpec label s vs fieldsSpec.size hlen hnums hspec hfits
      ByteArray.empty (Array.replicate fieldsSpec.size false)
      (fun f _ => by
        simp only [Array.getD, Array.size_replicate]
        split <;> simp [Array.getElem_replicate])
      #[]
    simpa [ByteArray.empty_append, ByteArray.size_empty, Array.empty_append] using hloop
  rw [hrange]
  simp only [bind, Except.bind, beq_self_eq_true, ↓reduceIte]
  have hcheck : forIn (m := Except String) [:fieldsSpec.size] PUnit.unit (fun index _ =>
      if required (index + 1) = true then
        if (markSeen (Array.replicate fieldsSpec.size false) (rawFields s vs)).getD index false = true
        then pure (.yield PUnit.unit)
        else throw s!"missing {label} field"
      else pure (.yield PUnit.unit)) = .ok PUnit.unit := by
    rw [forIn_legacy_range_eq]
    suffices ∀ (xs : List Nat), (∀ idx ∈ xs, idx < fieldsSpec.size) →
        forIn (m := Except String) xs PUnit.unit (fun index _ =>
          if required (index + 1) = true then
            if (markSeen (Array.replicate fieldsSpec.size false) (rawFields s vs)).getD index false = true
            then pure (.yield PUnit.unit)
            else throw s!"missing {label} field"
          else pure (.yield PUnit.unit)) = .ok PUnit.unit from
      this (List.range fieldsSpec.size) (fun _ h => List.mem_range.mp h)
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons idx rest ih =>
      rw [List.forIn_cons]
      have hidxLt := hxs idx (List.mem_cons_self ..)
      by_cases hri : required (idx + 1) = true
      · obtain ⟨f, hf, hfn⟩ := hreqCov idx hidxLt hri
        obtain ⟨fld, hfm, hfnum⟩ := required_emitted_in_rawFields hreq hf (hfn ▸ hri)
        have hmark : (markSeen (Array.replicate fieldsSpec.size false) (rawFields s vs)).getD idx false = true :=
          markSeen_getD_true _ _ idx (by simpa [Array.size_replicate] using hidxLt)
            (.inr ⟨fld, hfm, by omega⟩)
        simp only [hri, hmark, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        exact ih (fun j hj => hxs j (List.mem_cons_of_mem idx hj))
      · simp only [hri, bind, Except.bind, pure, Except.pure]
        exact ih (fun j hj => hxs j (List.mem_cons_of_mem idx hj))
  rw [hcheck]
  rfl

/-! ### 4. Size bounds & universal `MessageIso` round-trip combinators -/

public theorem encodeBytes_payload_le (num : Nat) (b : ByteArray) :
    b.size ≤ (encodeBytes ByteArray.empty num b).size := by
  simp only [encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append]
  omega

public theorem encodeString_payload_le (num : Nat) (s : String) :
    s.toUTF8.size ≤ (encodeString ByteArray.empty num s).size :=
  encodeBytes_payload_le num s.toUTF8

public theorem encodeBytes_pos (num : Nat) (b : ByteArray) :
    0 < (encodeBytes ByteArray.empty num b).size := by
  have hg := varint_grows (encodeKey ByteArray.empty num .lengthDelimited) b.size.toUInt64
  simp only [encodeBytes, Bytes.Pool.pushBytes, ByteArray.size_append]
  omega

public theorem encodeField_size_le_of_emit (f : FieldSpec) (v : f.kind.TypeOf)
    (he : shouldEmit f v = true) :
    match f.kind, v with
    | .text, t => t.toUTF8.size ≤ (encodeField ByteArray.empty f v).size
    | .bytes, b => b.size ≤ (encodeField ByteArray.empty f v).size
    | .nonEmptyMessage, b => b.size ≤ (encodeField ByteArray.empty f v).size
    | .uint32, _ => True
    | .bool, _ => True := by
  rcases f with ⟨num, kind, emitDefault⟩
  unfold encodeField
  rw [ite_eq_left he]
  cases kind with
  | text => exact encodeString_payload_le num v
  | bytes => exact encodeBytes_payload_le num v
  | nonEmptyMessage => exact encodeBytes_payload_le num v
  | uint32 => trivial
  | bool => trivial

public theorem encodeField_default_size (f : FieldSpec) (v : f.kind.TypeOf)
    (he : shouldEmit f v = false) :
    match f.kind, v with
    | .text, t => t.toUTF8.size = 0
    | .bytes, b => b.size = 0
    | .nonEmptyMessage, b => b.size = 0
    | .uint32, _ => True
    | .bool, _ => True := by
  unfold shouldEmit at he
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at he
  rcases f with ⟨num, kind, _⟩
  cases kind with
  | text =>
    have : v = "" := String.isEmpty_iff.mp he.2
    subst this; rfl
  | bytes => simpa [ScalarKind.isDefault, ByteArray.isEmpty] using he.2
  | nonEmptyMessage => simpa [ScalarKind.isDefault, ByteArray.isEmpty] using he.2
  | uint32 => trivial
  | bool => trivial

public theorem encodeField_size_mono (acc : ByteArray) (f : FieldSpec) (v : f.kind.TypeOf) :
    acc.size ≤ (encodeField acc f v).size := by
  rw [encodeField_eq_append, ByteArray.size_append]; omega

public theorem encodeSchema_head_le (f : FieldSpec) (fs : ProtoSchema)
    (v : f.kind.TypeOf) (vs : HValues fs) :
    (encodeField ByteArray.empty f v).size ≤ (encodeSchema (f :: fs) (v, vs)).size := by
  rw [encodeSchema_cons, ByteArray.size_append]; omega

public theorem encodeSchema_tail_le (f : FieldSpec) (fs : ProtoSchema)
    (v : f.kind.TypeOf) (vs : HValues fs) :
    (encodeSchema fs vs).size ≤ (encodeSchema (f :: fs) (v, vs)).size := by
  rw [encodeSchema_cons, ByteArray.size_append]; omega

public theorem fits64_all (s : ProtoSchema) (vs : HValues s)
    (hsz : (encodeSchema s vs).size < UInt64.size) : Fits64Schema s vs := by
  induction s with
  | nil => trivial
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    refine ⟨?_, ih vs (Nat.lt_of_le_of_lt (encodeSchema_tail_le f fs v vs) hsz)⟩
    have hle := encodeSchema_head_le f fs v vs
    cases he : shouldEmit f v with
    | false =>
      have hz := encodeField_default_size f v he
      rcases f with ⟨num, kind, ed⟩
      cases kind with
      | text | bytes | nonEmptyMessage => dsimp only [Fits64Field]; omega
      | uint32 | bool => trivial
    | true =>
      have hp := encodeField_size_le_of_emit f v he
      rcases f with ⟨num, kind, ed⟩
      cases kind with
      | text | bytes | nonEmptyMessage => dsimp only [Fits64Field]; omega
      | uint32 | bool => trivial

public theorem fitsStrictField_of_le (f : FieldSpec) (v : f.kind.TypeOf) (bound : Nat)
    (hbound : bound < UInt32.size)
    (hfield : (encodeField ByteArray.empty f v).size ≤ bound)
    (hne : match f.kind, v with
      | .nonEmptyMessage, b => shouldEmit f v = true → 0 < b.size
      | _, _ => True) :
    FitsStrictField f v := by
  cases he : shouldEmit f v with
  | false =>
    have hz := encodeField_default_size f v he
    rcases f with ⟨num, kind, ed⟩
    cases kind with
    | text | bytes => dsimp only [FitsStrictField]; omega
    | nonEmptyMessage => exact ⟨fun h => absurd (he.symm.trans h) Bool.false_ne_true, by omega⟩
    | uint32 | bool => trivial
  | true =>
    have hle := encodeField_size_le_of_emit f v he
    rcases f with ⟨num, kind, ed⟩
    cases kind with
    | text | bytes => dsimp only [FitsStrictField]; omega
    | nonEmptyMessage => exact ⟨fun _ => hne he, by omega⟩
    | uint32 | bool => trivial

public theorem fitsStrict_cons_of_le {f : FieldSpec} {fs : ProtoSchema}
    {v : f.kind.TypeOf} {vs : HValues fs} {bound : Nat}
    (hb : bound < UInt32.size) (hsz : (encodeSchema (f :: fs) (v, vs)).size ≤ bound)
    (hne : match f.kind, v with
      | .nonEmptyMessage, b => shouldEmit f v = true → 0 < b.size
      | _, _ => True)
    (hrest : FitsStrictSchema fs vs) :
    FitsStrictSchema (f :: fs) (v, vs) :=
  ⟨fitsStrictField_of_le f v bound hb (Nat.le_trans (encodeSchema_head_le f fs v vs) hsz) hne, hrest⟩

/-- Every payload in a schema bounded by `bound < UInt32.size` fits `UInt32`
(for schemas without `nonEmptyMessage`, or when all emitted `nonEmptyMessage` fields
are non-empty). -/
public theorem fitsStrict_all_of_le (s : ProtoSchema) (vs : HValues s) (bound : Nat)
    (hb : bound < UInt32.size) (hsz : (encodeSchema s vs).size ≤ bound)
    (hne : ∀ f ∈ s, f.kind ≠ .nonEmptyMessage) :
    FitsStrictSchema s vs := by
  induction s with
  | nil => trivial
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    refine fitsStrict_cons_of_le hb hsz ?_
      (ih vs (Nat.le_trans (encodeSchema_tail_le f fs v vs) hsz)
        (fun g hg => hne g (List.mem_cons_of_mem f hg)))
    rcases f with ⟨num, kind, ed⟩
    cases kind with
    | nonEmptyMessage => exact absurd rfl (hne _ (List.mem_cons_self ..))
    | text | bytes | uint32 | bool => trivial

public theorem shouldEmit_text {num : Nat} {s : String} (h : s.isEmpty = false) :
    shouldEmit ⟨num, .text, false⟩ s = true := by
  simp [shouldEmit, ScalarKind.isDefault, h]

public theorem shouldEmit_bytes {num : Nat} {b : ByteArray} (h : b.isEmpty = false) :
    shouldEmit ⟨num, .bytes, false⟩ b = true := by
  simp [shouldEmit, ScalarKind.isDefault, h]

public theorem shouldEmit_nonEmpty {num : Nat} {b : ByteArray} (h : b.isEmpty = false) :
    shouldEmit ⟨num, .nonEmptyMessage, false⟩ b = true := by
  simp [shouldEmit, ScalarKind.isDefault, h]

public theorem shouldEmit_uint32 {num : Nat} {v : UInt32} (h : v ≠ 0) :
    shouldEmit ⟨num, .uint32, false⟩ v = true := by
  simp [shouldEmit, ScalarKind.isDefault, h]

public theorem bytearray_isEmpty_false_of_pos {b : ByteArray} (h : 0 < b.size) :
    b.isEmpty = false := by
  rw [Bool.eq_false_iff]; intro he
  have : b.size = 0 := by simpa [ByteArray.isEmpty] using he
  omega

public theorem size_pos_of_isEmpty_false {b : ByteArray} (h : b.isEmpty = false) :
    0 < b.size := by
  cases hb : b.size with
  | zero => simp [ByteArray.isEmpty, hb] at h
  | succ n => omega

/-- Universal round-trip law for any `MessageIso` whose `ofValues` inverts `toValues`. -/
public theorem MessageIso.decode_encode {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (m : α)
    (hlaw : ∀ x, iso.ofValues (iso.toValues x) = x)
    (hv : ValidFieldNums s)
    (hsize : (iso.encode m).size < UInt64.size) :
    iso.decode (iso.encode m) = .ok m := by
  unfold MessageIso.encode at hsize ⊢
  unfold MessageIso.decode
  rw [decodeFields_encodeSchema s (iso.toValues m) hv.1 (fits64_all s (iso.toValues m) hsize)]
  simp only [bind, Except.bind, pure, Except.pure,
    projectSchema_rawFields s (iso.toValues m) hv.2, hlaw m]

/-- Universal strict validation law for any `MessageIso`. -/
public theorem MessageIso.decodeStrict_encode {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (m : α)
    (fieldsSpec : Array Strict.FieldKind) (required : Nat → Bool)
    (maxBytes : Nat) (label : String)
    (hv : ValidFieldNums s)
    (hspec : StrictSpecOk fieldsSpec s)
    (hreq : AllRequiredEmitted required s (iso.toValues m))
    (hreqCov : ∀ idx < fieldsSpec.size, required (idx + 1) = true → ∃ f ∈ s, f.num = idx + 1)
    (hfits : FitsStrictSchema s (iso.toValues m))
    (hsize : (iso.encode m).size ≤ maxBytes) :
    Strict.decodeStrict (iso.encode m) fieldsSpec required (some maxBytes) label =
      .ok (rawFields s (iso.toValues m)).toArray :=
  decodeStrict_encodeSchema fieldsSpec required maxBytes label s (iso.toValues m)
    hv hspec hreq hreqCov hfits hsize

/-- Universal prefix-required check for any `MessageIso`. -/
public theorem MessageIso.checkPrefixRequired_encode {s : ProtoSchema} {α : Type}
    (iso : MessageIso s α) (m : α) (requiredCount : Nat)
    (fieldsSpec : Array Strict.FieldKind) (maxBytes : Nat) (label : String)
    (hv : ValidFieldNums s)
    (hspec : StrictSpecOk fieldsSpec s)
    (hreq : AllRequiredEmitted (· ≤ requiredCount) s (iso.toValues m))
    (hreqCov : ∀ idx < fieldsSpec.size, decide (idx + 1 ≤ requiredCount) = true → ∃ f ∈ s, f.num = idx + 1)
    (hfits : FitsStrictSchema s (iso.toValues m))
    (hsize : (iso.encode m).size ≤ maxBytes) :
    Strict.checkPrefixRequired (iso.encode m) requiredCount fieldsSpec (some maxBytes) label = .ok () := by
  unfold Strict.checkPrefixRequired
  rw [iso.decodeStrict_encode m fieldsSpec (· ≤ requiredCount) maxBytes label hv hspec hreq hreqCov hfits hsize]
  rfl

public theorem encodeSchema_size_le_self_cons {f : FieldSpec} {fs : ProtoSchema}
    (v : f.kind.TypeOf) (vs : HValues fs) :
    (encodeField ByteArray.empty f v).size ≤ (encodeSchema (f :: fs) (v, vs)).size :=
  encodeSchema_head_le f fs v vs

end Hydra.Transport.Proto.ProtoSchema
