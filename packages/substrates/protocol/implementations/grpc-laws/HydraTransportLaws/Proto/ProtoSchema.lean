module

public import HydraTransport.Proto.Schema
public import HydraTransport.Proto.Strict
public import Proto.Wire
public import HydraTransportLaws.Proto.WireRoundtrip
import all HydraTransport.Proto.Schema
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

/-- `ValidFieldNums` is decidable for any concrete `ProtoSchema` (discharged by `by decide`). -/
public instance (s : ProtoSchema) : Decidable (ValidFieldNums s) := by unfold ValidFieldNums; exact inferInstance

/-- A single field's payload fits in `UInt64`. -/
@[expose] public def Fits64Field : (k : Strict.FieldKind) → k.TypeOf → Prop
  | .text, t => t.toUTF8.size < UInt64.size
  | .bytes, b => b.size < UInt64.size
  | .nonEmptyMessage, b => b.size < UInt64.size
  | .uint32, _ => True
  | .uint64, _ => True
  | .bool, _ => True

/-- All length-delimited field payloads fit in `UInt64`. -/
@[expose] public def Fits64Schema : (s : ProtoSchema) → HValues s → Prop
  | [], _ => True
  | f :: fs, (v, vs) => Fits64Field f.kind v ∧ Fits64Schema fs vs

/-- A single field's payload fits in `UInt32` or `UInt64` (per `maxLen64`) and
any emitted `nonEmptyMessage` is non-empty. -/
@[expose] public def FitsStrictFieldWith (maxLen64 : Bool) (f : FieldSpec) (v : f.kind.TypeOf) : Prop :=
  let cap := if maxLen64 then UInt64.size else UInt32.size
  match f.kind, v with
  | .text, t => t.toUTF8.size < cap
  | .bytes, b => b.size < cap
  | .nonEmptyMessage, b => (shouldEmit f v = true → 0 < b.size) ∧ b.size < cap
  | .uint32, _ => True
  | .uint64, _ => True
  | .bool, _ => True

/-- A single field's payload fits in `UInt32` (and emitted `nonEmptyMessage` is non-empty). -/
public abbrev FitsStrictField (f : FieldSpec) (v : f.kind.TypeOf) : Prop :=
  FitsStrictFieldWith false f v

/-- All length-delimited field payloads fit in `cap` (per `maxLen64`), and any emitted
`nonEmptyMessage` has strictly positive byte size. -/
@[expose] public def FitsStrictSchemaWith (maxLen64 : Bool) : (s : ProtoSchema) → HValues s → Prop
  | [], _ => True
  | f :: fs, (v, vs) => FitsStrictFieldWith maxLen64 f v ∧ FitsStrictSchemaWith maxLen64 fs vs

/-- All length-delimited field payloads fit in `UInt32`, and any emitted
`nonEmptyMessage` has strictly positive byte size. -/
public abbrev FitsStrictSchema (s : ProtoSchema) (vs : HValues s) : Prop :=
  FitsStrictSchemaWith false s vs

/-- Every field in `s` agrees with `fieldsSpec` at 0-based index `f.num - 1`. -/
@[expose] public def StrictSpecOk (fieldsSpec : Array Strict.FieldKind) (s : ProtoSchema) : Prop :=
  ∀ f ∈ s, fieldsSpec[f.num - 1]? = some f.kind

/-- `StrictSpecOk` is decidable for any concrete `fieldsSpec` and `ProtoSchema`. -/
public instance (fieldsSpec : Array Strict.FieldKind) (s : ProtoSchema) :
    Decidable (StrictSpecOk fieldsSpec s) := by unfold StrictSpecOk; exact inferInstance

/-- Every field required by `required` in `s` is emitted for `vs`. -/
@[expose] public def AllRequiredEmitted (required : Nat → Bool) : (s : ProtoSchema) → HValues s → Prop
  | [], _ => True
  | f :: fs, (v, vs) =>
    (required f.num = true → shouldEmit f v = true) ∧ AllRequiredEmitted required fs vs

/-! ### Encoding concatenation laws -/

private theorem encodeOne_eq_append (acc : ByteArray) (num : Nat) (k : Strict.FieldKind) (v : k.TypeOf) :
    k.encodeOne acc num v = acc ++ k.encodeOne ByteArray.empty num v := by
  cases k with
  | uint32 => exact encodeUInt32_eq_append acc num v
  | uint64 => exact encodeUInt64_eq_append acc num v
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
  | uint64 => exact decodeFieldsAux_step_uint64 num hnum v pre post out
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

private theorem fieldUInt64?_nil (num : Nat) : fieldUInt64? #[] num = none := rfl

private theorem fieldUInt64?_cons_skip (f : Field) (rest : List Field) (num : Nat)
    (hne : f.number ≠ num) : fieldUInt64? ⟨f :: rest⟩ num = fieldUInt64? ⟨rest⟩ num := by
  have hb : (f.number == num && f.wireType == WireType.varint) = false := by
    have : (f.number == num) = false := beq_false_of_ne hne
    simp [this]
  unfold fieldUInt64?
  rw [← Array.forIn_toList, ← Array.forIn_toList, List.forIn_cons]
  simp only [hb, Bool.false_eq_true, ↓reduceIte, bind, pure, Id.run]

private theorem fieldUInt64?_cons_match_encoded (num : Nat) (v : UInt64) (rest : List Field) :
    fieldUInt64? ⟨⟨num, .varint, encodeVarint ByteArray.empty v⟩ :: rest⟩ num = some v := by
  have hb : (num == num && WireType.varint == WireType.varint) = true := by simp; decide
  have hd : Proto.Wire.decodeVarint (Bytes.Slice.ofByteArray (encodeVarint ByteArray.empty v)) 0 =
      .ok (v, (encodeVarint ByteArray.empty v).size) := by
    simpa using decodeVarint_encodeVarint_empty v
  unfold fieldUInt64?
  rw [← Array.forIn_toList, List.forIn_cons]
  simp only [hb, ↓reduceIte, hd, bind, pure, Id.run]

private theorem isDefault_eq_default (k : Strict.FieldKind) (v : k.TypeOf)
    (hd : k.isDefault v = true) : v = k.default := by
  cases k with
  | uint32 => simpa [Strict.FieldKind.isDefault, Strict.FieldKind.default] using hd
  | uint64 => simpa [Strict.FieldKind.isDefault, Strict.FieldKind.default] using hd
  | bool => cases v <;> simp [Strict.FieldKind.isDefault, Strict.FieldKind.default] at hd ⊢
  | text => exact String.isEmpty_iff.mp hd
  | bytes => exact ByteArray.ext (Array.eq_empty_of_size_eq_zero (by
      have : v.size = 0 := by simpa [Strict.FieldKind.isDefault, ByteArray.isEmpty] using hd
      exact this))
  | nonEmptyMessage => exact ByteArray.ext (Array.eq_empty_of_size_eq_zero (by
      have : v.size = 0 := by simpa [Strict.FieldKind.isDefault, ByteArray.isEmpty] using hd
      exact this))

private theorem lookupField_nil (num : Nat) (k : Strict.FieldKind) :
    k.lookupField #[] num = none := by
  cases k with
  | uint32 => exact fieldUInt32?_nil num
  | uint64 => exact fieldUInt64?_nil num
  | bool => simp [Strict.FieldKind.lookupField, fieldUInt64?_nil]
  | text => simp [Strict.FieldKind.lookupField, fieldBytes?_nil]
  | bytes => exact fieldBytes?_nil num
  | nonEmptyMessage => exact fieldBytes?_nil num

private theorem lookupField_cons_skip (f : Field) (rest : List Field) (num : Nat) (k : Strict.FieldKind)
    (hne : f.number ≠ num) :
    k.lookupField ⟨f :: rest⟩ num = k.lookupField ⟨rest⟩ num := by
  cases k with
  | uint32 => exact fieldUInt32?_cons_skip f rest num (.inl hne)
  | uint64 => exact fieldUInt64?_cons_skip f rest num hne
  | bool => simp [Strict.FieldKind.lookupField, fieldUInt64?_cons_skip f rest num hne]
  | text => simp [Strict.FieldKind.lookupField, fieldBytes?_cons_skip f rest num (.inl hne)]
  | bytes => exact fieldBytes?_cons_skip f rest num (.inl hne)
  | nonEmptyMessage => exact fieldBytes?_cons_skip f rest num (.inl hne)

private theorem lookupField_cons_match (num : Nat) (k : Strict.FieldKind) (v : k.TypeOf) (rest : List Field) :
    k.lookupField ⟨⟨num, k.wireType, k.fieldPayload v⟩ :: rest⟩ num = some v := by
  cases k with
  | uint32 => exact fieldUInt32?_cons_match_encoded _ rest num v rfl rfl rfl
  | uint64 => exact fieldUInt64?_cons_match_encoded num v rest
  | bool =>
    simp only [Strict.FieldKind.lookupField, Strict.FieldKind.wireType, Strict.FieldKind.fieldPayload]
    rw [fieldUInt64?_cons_match_encoded num (if v then (1 : UInt32) else 0).toUInt64 rest]
    cases v <;> decide
  | text =>
    simp only [Strict.FieldKind.lookupField, Strict.FieldKind.wireType, Strict.FieldKind.fieldPayload]
    rw [fieldBytes?_cons_match _ rest num rfl rfl]
    exact fromUTF8?_toUTF8 v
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

private theorem lookupField_not_mem (fields : List Field) (num : Nat) (k : Strict.FieldKind)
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

private theorem rawFields_valid_go (s full : ProtoSchema) (vs : HValues s) (seen : List Nat)
    (hsub : ∀ f ∈ s, full.find? (·.num == f.num) = some f)
    (hnot : ∀ f ∈ s, f.num ∉ seen)
    (hdist : (s.map FieldSpec.num).Pairwise (· ≠ ·)) :
    validateSchemaFieldsGo full seen (rawFields s vs) = .ok () := by
  induction s generalizing seen with
  | nil => rfl
  | cons f fs ih =>
    rcases vs with ⟨v, vs⟩
    rw [List.map_cons, List.pairwise_cons] at hdist
    have hsub' : ∀ g ∈ fs, full.find? (·.num == g.num) = some g := fun g hg =>
      hsub g (List.mem_cons_of_mem f hg)
    change validateSchemaFieldsGo full seen (if shouldEmit f v then
        ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩ :: rawFields fs vs
      else rawFields fs vs) = .ok ()
    split
    · unfold validateSchemaFieldsGo
      rw [hsub f (List.mem_cons_self ..)]
      have hns : seen.contains f.num = false := by
        rw [List.contains_eq_mem]; exact decide_eq_false (hnot f (List.mem_cons_self ..))
      have htail := ih vs (f.num :: seen) hsub'
        (fun g hg hmem => by
          rcases List.mem_cons.mp hmem with hfg | ht
          · exact hdist.1 g.num (List.mem_map.mpr ⟨g, hg, rfl⟩) hfg.symm
          · exact hnot g (List.mem_cons_of_mem f hg) ht)
        hdist.2
      rcases f with ⟨num, kind, ed⟩
      cases kind with
      | uint32 =>
        have hdec := decodeVarint_encodeVarint_empty v.toUInt64
        rw [ByteArray.append_empty] at hdec
        have hlt : decide (v.toUInt64.toNat < UInt32.size) = true := decide_eq_true v.toBitVec.isLt
        dsimp only [Strict.FieldKind.fieldPayload, Strict.FieldKind.wireType] at *
        simp only [hns, hdec, hlt, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact htail
      | text =>
        dsimp only [Strict.FieldKind.fieldPayload, Strict.FieldKind.wireType] at *
        have hutf : (String.fromUTF8? v.toUTF8).isNone = false := by
          simp [String.fromUTF8?, String.fromUTF8, v.isValidUTF8]
        simp only [hns, hutf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact htail
      | uint64 | bool | bytes | nonEmptyMessage =>
        dsimp only [Strict.FieldKind.fieldPayload, Strict.FieldKind.wireType] at *
        simp only [hns, Bool.false_eq_true, ↓reduceIte]
        exact htail
    · exact ih vs seen hsub' (fun g hg => hnot g (List.mem_cons_of_mem f hg)) hdist.2

private theorem find?_of_pairwise {s : ProtoSchema}
    (hdist : (s.map FieldSpec.num).Pairwise (· ≠ ·)) {f : FieldSpec} (hf : f ∈ s) :
    s.find? (·.num == f.num) = some f := by
  induction s with
  | nil => cases hf
  | cons g gs ih =>
    rw [List.map_cons, List.pairwise_cons] at hdist
    rcases List.mem_cons.mp hf with rfl | ht
    · simp
    · have hne : (g.num == f.num) = false :=
        beq_false_of_ne (hdist.1 f.num (List.mem_map.mpr ⟨f, ht, rfl⟩))
      simp only [List.find?_cons, hne]
      exact ih hdist.2 ht

/-- Every `rawFields s vs` passes `validateSchemaFields` when field numbers are distinct. -/
public theorem validateSchemaFields_rawFields (s : ProtoSchema) (vs : HValues s)
    (hdistinct : (s.map FieldSpec.num).Pairwise (· ≠ ·)) :
    validateSchemaFields (rawFields s vs).toArray s = .ok () :=
  rawFields_valid_go s s vs [] (fun _ hf => find?_of_pairwise hdistinct hf)
    (fun _ _ => by simp) hdistinct


end Hydra.Transport.Proto.ProtoSchema
