module

public import HydraTransport.Proto.Schema
public import HydraTransport.Proto.Strict
public import Proto.Wire
public import HydraTransportLaws.Proto.WireRoundtrip
public import HydraTransportLaws.Proto.ProtoSchema
import HydraFoundationProof.WP.Tactic
import all HydraTransport.Proto.Schema
import all HydraTransport.Proto.Strict
import all Proto.Wire
import all HydraTransportLaws.Proto.ProtoSchema
import all Init.Data.String.Basic

/-! Strict singular-field parsing: agreement with the standard decoder on all
inputs (including well-formed extensions), then round trips for emitted schemas. -/

namespace Hydra.Transport.Proto.ProtoSchema

open Proto.Wire (Field WireType decodeFields decodeFieldsAux decodeVarint encodeKey encodeVarint)
open Hydra.Transport.Proto.WireRoundtrip

open Hydra.WP (Except.bind_ok)

/-! ### Arbitrary strict input, including extensions -/

private theorem read32_ok {s : Bytes.Slice} {start len next : Nat} {label : String}
    (ok : Strict.readUInt32 s start label = .ok (len, next)) :
    decodeVarint s start = .ok (len.toUInt64, next) ∧ len.toUInt64.toNat = len := by
  obtain ⟨⟨v, pos⟩, h, good⟩ := Except.bind_ok ok
  dsimp only at good; split at good <;> cases good
  rw [show v.toNat.toUInt64 = v from UInt64.ofNat_toNat]; exact ⟨h, rfl⟩

private theorem readLength_ok {s : Bytes.Slice} {start len next : Nat} {label : String} {wide : Bool}
    (ok : Strict.readLength s start label wide = .ok (len, next)) :
    decodeVarint s start = .ok (len.toUInt64, next) ∧ len.toUInt64.toNat = len := by
  cases wide
  · exact read32_ok ok
  · obtain ⟨⟨v, pos⟩, h, good⟩ := Except.bind_ok ok
    cases good
    obtain ⟨⟨w, j⟩, read, accepted⟩ := Except.bind_ok h
    dsimp only at accepted; split at accepted <;> cases accepted
    rw [show v.toNat.toUInt64 = v from UInt64.ofNat_toNat]; exact ⟨read, rfl⟩

private theorem wire_length {bytes : ByteArray} {pos key start len next : Nat}
    {label : String} {wide : Bool}
    (hk : decodeVarint (Bytes.Slice.ofByteArray bytes) pos = .ok (key.toUInt64, start))
    (n : key.toUInt64.toNat = key) (wire : key % 8 = 2)
    (hl : Strict.readLength (Bytes.Slice.ofByteArray bytes) start label wide = .ok (len, next))
    (fits : next + len ≤ bytes.size) (out : Array Field) :
    decodeFieldsAux (Bytes.Slice.ofByteArray bytes) pos out =
      decodeFieldsAux (Bytes.Slice.ofByteArray bytes) (next + len)
        (out.push ⟨key / 8, .lengthDelimited, bytes.extract next (next + len)⟩) := by
  obtain ⟨hr, hn⟩ := readLength_ok hl
  rw [decodeFieldsAux_lengthDelimited hk (by rwa [n]) hr (by rwa [hn, slice_size_ofByteArray]), n, hn]
  rw [slice_sub_extract fits]

private theorem wire_known {bytes : ByteArray} {pos key start next : Nat} {kind : Strict.FieldKind}
    {label : String} {wide : Bool} {payload : ByteArray}
    (hk : decodeVarint (Bytes.Slice.ofByteArray bytes) pos = .ok (key.toUInt64, start))
    (n : key.toUInt64.toNat = key) (wire : key % 8 = kind.wireType.toNat)
    (ok : Strict.readPayload bytes start label wide kind = .ok (payload, next)) (out : Array Field) :
    decodeFieldsAux (Bytes.Slice.ofByteArray bytes) pos out =
      decodeFieldsAux (Bytes.Slice.ofByteArray bytes) next (out.push ⟨key / 8, kind.wireType, payload⟩) := by
  cases kind with
  | uint32 =>
    obtain ⟨⟨v, j⟩, hv, e⟩ := Except.bind_ok ok; cases e
    rw [decodeFieldsAux_varint hk (by rw [n]; exact wire) (read32_ok hv).1, n]; rfl
  | uint64 | bool =>
    obtain ⟨⟨v, j⟩, hv, e⟩ := Except.bind_ok ok; cases e
    obtain ⟨⟨w, k⟩, h, good⟩ := Except.bind_ok hv
    dsimp only at good; split at good <;> cases good
    rw [decodeFieldsAux_varint hk (by rw [n]; exact wire) h, n]; rfl
  | bytes | text | nonEmptyMessage =>
    obtain ⟨⟨len, j⟩, hl, good⟩ := Except.bind_ok ok
    dsimp only at good; split at good
    · rename_i fits
      repeat' first | (split at good) | (cases good)
      all_goals exact wire_length hk n wire hl fits out
    · cases good

private theorem wire_skip {bytes : ByteArray} {pos key start next : Nat}
    {label : String} {wide : Bool}
    (hk : decodeVarint (Bytes.Slice.ofByteArray bytes) pos = .ok (key.toUInt64, start))
    (n : key.toUInt64.toNat = key)
    (ok : Strict.skipField (Bytes.Slice.ofByteArray bytes) (key % 8) start label wide = .ok next)
    (out : Array Field) : ∃ f : Field, f.number = key / 8 ∧
    decodeFieldsAux (Bytes.Slice.ofByteArray bytes) pos out =
      decodeFieldsAux (Bytes.Slice.ofByteArray bytes) next (out.push f) := by
  unfold Strict.skipField at ok
  split at ok
  · rename_i wire
    obtain ⟨⟨v, j⟩, h, e⟩ := Except.bind_ok ok; cases e
    rw [decodeFieldsAux_varint hk (by rwa [n]) h, n]; exact ⟨_, rfl, rfl⟩
  · dsimp only at ok; split at ok <;> cases ok
    rw [← n]; exact decodeFieldsAux_fixed hk (.inl ⟨by rwa [n], rfl⟩) ‹_› out
  · rename_i wire
    obtain ⟨⟨len, j⟩, hl, good⟩ := Except.bind_ok ok
    dsimp only at good; split at good <;> cases good
    exact ⟨_, rfl, wire_length hk n wire hl ‹_› out⟩
  · dsimp only at ok; split at ok <;> cases ok
    rw [← n]; exact decodeFieldsAux_fixed hk (.inr ⟨by rwa [n], rfl⟩) ‹_› out
  · cases ok

/-! In addition to agreeing on bytes, a successful strict step for a matching
schema must discharge the generated decoder's validation. `ValidPrefix` relates
its list of visited tags to the strict decoder's bitset for any continuation. -/

private theorem valid_payload {bytes payload : ByteArray} {start next : Nat} {label : String} {wide : Bool}
    {f : FieldSpec} {s : ProtoSchema} {seen : List Nat} {rest : List Field}
    (read : Strict.readPayload bytes start label wide f.kind = .ok (payload, next))
    (found : s.find? (·.num == f.num) = some f) (fresh : f.num ∉ seen) :
    validateSchemaFieldsGo s seen (⟨f.num, f.kind.wireType, payload⟩ :: rest) =
      validateSchemaFieldsGo s (f.num :: seen) rest := by
  have absent : seen.contains f.num = false := by rw [List.contains_eq_mem]; exact decide_eq_false fresh
  rw [validateSchemaFieldsGo, found]; dsimp only; rw [ite_eq_right (by rw [absent]; decide)]
  rcases f with ⟨num, kind, ed⟩
  cases kind with
  | uint64 | bool | bytes | nonEmptyMessage => rfl
  | uint32 =>
    obtain ⟨⟨v, j⟩, hv, e⟩ := Except.bind_ok read; cases e
    obtain ⟨⟨x, k⟩, _, good⟩ := Except.bind_ok hv
    dsimp only at good; split at good <;> cases good
    rename_i valid
    have lt := (Bool.and_eq_true_iff.mp valid).1
    have hdec := decodeVarint_encodeVarint_empty x
    rw [ByteArray.append_empty] at hdec
    rw [show x.toNat.toUInt64 = x from UInt64.ofNat_toNat,
      ite_eq_right (by dsimp only; decide), hdec]; dsimp only; simp only [lt]; rfl
  | text =>
    obtain ⟨⟨len, j⟩, _, good⟩ := Except.bind_ok read
    dsimp only at good
    rw [ite_eq_right (by dsimp only; decide)]
    split at good <;> try contradiction
    rw [ite_eq_left (by decide)] at good
    split at good <;> try contradiction
    rename_i valid
    split at good <;> cases good
    cases h : String.fromUTF8? _ <;> rw [h] at valid <;> first | rfl | cases valid

private def ValidPrefix (spec : Array Strict.FieldKind) (seen : Array Bool) (fs : Array Field) : Prop :=
  ∀ s : ProtoSchema, s.map (·.num) = List.range' 1 s.length → s.map (·.kind) = spec.toList →
    ∃ nums : List Nat, (∀ n ∈ nums, seen.getD (n - 1) false = true) ∧
      ∀ rest, validateSchemaFieldsGo s [] (fs.toList ++ rest) = validateSchemaFieldsGo s nums rest

private theorem ValidPrefix.push {spec : Array Strict.FieldKind} {seen : Array Bool} {fs : Array Field}
    {bytes payload : ByteArray} {start next i : Nat} {label : String} {wide : Bool} {kind : Strict.FieldKind}
    (inv : ValidPrefix spec seen fs) (size : seen.size = spec.size)
    (known : spec[i]? = some kind) (fresh : seen.getD i false = false)
    (read : Strict.readPayload bytes start label wide kind = .ok (payload, next)) :
    ValidPrefix spec (seen.setIfInBounds i true) (fs.push ⟨i + 1, kind.wireType, payload⟩) := by
  intro s dense kinds
  obtain ⟨nums, marked, valid⟩ := inv s dense kinds
  have h := known
  rw [← Array.getElem?_toList, ← kinds, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨f, hf, rfl⟩ := h
  have eq : f.num = i + 1 := by
    have get := List.getElem?_range' (s := 1) (step := 1) (List.getElem?_eq_some_iff.mp hf).choose
    rw [← dense, List.getElem?_map, hf, Option.map_some, Option.some.injEq, Nat.one_mul, Nat.add_comm] at get
    exact get
  have found := find?_of_pairwise (s := s) (by rw [dense]; exact List.nodup_range') (List.mem_of_getElem? hf)
  have absent : f.num ∉ nums := by
    intro hn; have := marked _ hn; rw [eq, Nat.add_sub_cancel, fresh] at this; cases this
  refine ⟨f.num :: nums, ?_, ?_⟩
  · intro n hn
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    split
    · rw [ite_eq_left (size ▸ (Array.getElem?_eq_some_iff.mp known).choose)]; rfl
    · rw [← Array.getD_eq_getD_getElem?]; apply marked
      exact (List.mem_cons.mp hn).resolve_left (by omega)
  · intro rest
    rw [Array.toList_push, List.append_assoc, valid, ← eq]
    exact valid_payload read found absent

private theorem wire_loop (bytes : ByteArray) (spec : Array Strict.FieldKind) (label : String)
    (allow wide : Bool) (steps : List Nat) (seen : Array Bool) (out : Array Field) (pos : Nat)
    {seen' kept} (size : seen.size = spec.size)
    (inv : ValidPrefix spec seen (out.filter (·.number ≤ spec.size)))
    (ok : forIn steps (seen, out.filter (·.number ≤ spec.size), pos)
      (fun _ => Strict.decodeStep allow bytes spec label wide) = .ok (seen', kept, bytes.size)) :
    ValidPrefix spec seen' kept ∧ ∃ all, decodeFieldsAux (Bytes.Slice.ofByteArray bytes) pos out = .ok all ∧
      kept = all.filter (·.number ≤ spec.size) := by
  induction steps generalizing seen pos out with
  | nil => cases ok; exact ⟨inv, _, decodeFieldsAux_end _ _, rfl⟩
  | cons _ _ ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨step, read, more⟩ := Except.bind_ok ok
    unfold Strict.decodeStep at read
    dsimp only at read
    split at read
    · cases read; cases more
      exact ⟨inv, _, decodeFieldsAux_end _ _, rfl⟩
    obtain ⟨⟨key, start⟩, hk, good⟩ := Except.bind_ok read
    obtain ⟨hv, n⟩ := read32_ok hk
    dsimp only at good
    split at good
    · cases good
    rename_i positive
    have num : key / 8 - 1 + 1 = key / 8 := by simp only [beq_iff_eq] at positive; omega
    split at good
    · rename_i unknown
      have skip := Array.getElem?_eq_none_iff.mp unknown
      split at good
      · obtain ⟨next, hs, e⟩ := Except.bind_ok good; cases e
        obtain ⟨f, hf, same⟩ := wire_skip hv n hs out
        rw [same]; apply ih seen _ _ size <;>
          rw [Array.filter_push_of_neg (by simp only [decide_eq_true_eq]; omega) (by simp)]
        · exact inv
        · exact more
      · cases good
    · rename_i k known
      obtain ⟨isLt, _⟩ := Array.getElem?_eq_some_iff.mp known
      split at good
      · rename_i wire
        obtain ⟨⟨payload, next⟩, hs, e⟩ := Except.bind_ok good; cases e
        rw [wire_known hv n (beq_iff_eq.mp (Bool.and_eq_true_iff.mp wire).1) hs out]
        apply ih (seen.setIfInBounds (key / 8 - 1) true)
        · rw [Array.size_setIfInBounds, size]
        · rw [Array.filter_push_of_pos (by simp only [decide_eq_true_eq]; omega) (by simp)]
          have step := inv.push size known
            (by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp wire).2) hs
          rw [num] at step; exact step
        · rw [Array.filter_push_of_pos (by simp only [decide_eq_true_eq]; omega) (by simp)]
          dsimp only at more; rw [num] at more; exact more
      · cases good

/-- On arbitrary input, strict success returns exactly the ordered subsequence of
known tags from the pinned parser, not necessarily its entire result. With
matching kinds it also discharges the generated schema validation. -/
public theorem decodeStrict_fields {bytes : ByteArray} {spec : Array Strict.FieldKind}
    {required : Nat → Bool} {maxBytes : Option Nat} {label : String} {allow wide : Bool} {kept}
    (ok : Strict.decodeStrict bytes spec required maxBytes label allow wide = .ok kept) :
    (∃ all, decodeFields (Bytes.Slice.ofByteArray bytes) = .ok all ∧ kept = all.filter (·.number ≤ spec.size)) ∧
    ∀ s : ProtoSchema, s.map (·.num) = List.range' 1 s.length → s.map (·.kind) = spec.toList →
      validateSchemaFields kept s = .ok () := by
  unfold Strict.decodeStrict at ok
  dsimp only at ok
  cases maxBytes <;> dsimp only at ok
  case' some => split at ok <;> try contradiction
  all_goals
    obtain ⟨⟨seen, out, pos⟩, steps, done⟩ := Except.bind_ok ok
    dsimp only at done
    split at done
    · rename_i he
      split at done <;> cases done
      rw [Std.Legacy.Range.forIn_eq_forIn_range', beq_iff_eq.mp he] at steps
      obtain ⟨valid, parsed⟩ := wire_loop bytes spec label allow wide _ _ #[] 0
        (Array.size_replicate ..) (fun _ _ _ => ⟨[], by simp, fun _ => rfl⟩) steps
      refine ⟨parsed, fun s dense kinds => ?_⟩
      obtain ⟨nums, _, h⟩ := valid s dense kinds
      simpa only [validateSchemaFields, List.append_nil, validateSchemaFieldsGo] using h []
    · cases done

private theorem validate_filter (s : ProtoSchema) (n : Nat) (h : ∀ f ∈ s, f.num ≤ n)
    (fs : List Field) (seen : List Nat) :
    validateSchemaFieldsGo s seen (fs.filter (·.number ≤ n)) = validateSchemaFieldsGo s seen fs := by
  induction fs generalizing seen with
  | nil => rfl
  | cons f fs ih =>
    rw [List.filter_cons]; split
    · simp only [validateSchemaFieldsGo, ih]
    · rename_i gt
      have none : s.find? (·.num == f.number) = none := List.find?_eq_none.mpr fun g hg eq =>
        gt (decide_eq_true ((beq_iff_eq.mp eq : g.num = f.number) ▸ h g hg))
      simp only [validateSchemaFieldsGo, none, ih]

private theorem forIn_filter {β : Type} (fs : List Field) (n : Nat) (st : β)
    (step : Field → β → Id (ForInStep β))
    (skip : ∀ (f : Field), n < f.number → step f st = .yield st)
    (reset : ∀ f b, step f st = .yield b → b = st) :
    forIn (fs.filter (·.number ≤ n)) st step = forIn fs st step := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.filter_cons]; split
    · rw [List.forIn_cons, List.forIn_cons]
      cases eq : step f st with
      | done b => rfl
      | yield b => rw [reset f b eq]; exact ih
    · rename_i gt
      rw [List.forIn_cons, skip f (by simp only [decide_eq_true_eq] at gt; omega)]
      exact ih

/-- An extension cannot change the presence or value of a covered text field,
even when the field is omitted or carries an explicit empty string. -/
public theorem fieldString?_strict {bytes : ByteArray} {spec : Array Strict.FieldKind}
    {required : Nat → Bool} {maxBytes : Option Nat} {label : String} {allow wide : Bool} {kept}
    (ok : Strict.decodeStrict bytes spec required maxBytes label allow wide = .ok kept)
    {i : Nat} (hi : i ≤ spec.size) :
    Except.ok (Proto.Wire.fieldString? kept i) =
      ((Proto.Wire.fieldString? · i) <$> decodeFields (Bytes.Slice.ofByteArray bytes)) := by
  obtain ⟨⟨fs⟩, read, rfl⟩ := (decodeStrict_fields ok).1
  rw [read]
  change Except.ok (Proto.Wire.fieldString? (fs.toArray.filter _) i) = Except.ok (Proto.Wire.fieldString? fs.toArray i)
  simp only [Proto.Wire.fieldString?, ← Array.forIn_toList, Array.toList_filter]
  rw [forIn_filter fs spec.size _ _ (by intro f gt; simp only [beq_false_of_ne (show f.number ≠ i by omega),
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl)
    (by intro f b hv; split at hv <;> cases hv; rfl)]

private theorem lookup_filter (k : Strict.FieldKind) (i n : Nat) (h : i ≤ n) (fs : List Field) :
    k.lookupField (fs.filter (·.number ≤ n)).toArray i = k.lookupField fs.toArray i := by
  cases k <;>
    simp only [Strict.FieldKind.lookupField, Proto.Wire.fieldBytes?, Proto.Wire.fieldUInt32?,
      fieldUInt64?, ← Array.forIn_toList] <;>
    rw [forIn_filter fs n _ _ (by intro f gt; simp only [beq_false_of_ne (show f.number ≠ i by omega),
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl)
      (by intro f b hv; repeat' first | split at hv | cases hv | rfl)]

private theorem project_filter (s : ProtoSchema) (n : Nat) (h : ∀ f ∈ s, f.num ≤ n) (fs : List Field) :
    projectSchema (fs.filter (·.number ≤ n)).toArray s = projectSchema fs.toArray s := by
  induction s with
  | nil => rfl
  | cons f s ih =>
    rw [projectSchema, projectSchema, lookup_filter _ _ _ (h f List.mem_cons_self),
      ih fun g hg => h g (List.mem_cons_of_mem _ hg)]

/-- No canonicality premise. Even a schema-level error (e.g. deferred UTF-8)
is unchanged, provided all the projected tags fall inside the strict spec. -/
public theorem MessageIso.interpret_strict {s : ProtoSchema} {α : Type} (iso : MessageIso s α)
    {bytes : ByteArray} {spec : Array Strict.FieldKind} {required : Nat → Bool}
    {maxBytes : Option Nat} {label : String} {allow wide : Bool} {kept}
    (ok : Strict.decodeStrict bytes spec required maxBytes label allow wide = .ok kept)
    (covers : ∀ f ∈ s, f.num ≤ spec.size) :
    iso.interpret kept = iso.decode bytes := by
  obtain ⟨⟨fs⟩, read, rfl⟩ := (decodeStrict_fields ok).1
  rw [MessageIso.decode, read]
  change iso.interpret (fs.toArray.filter _) = iso.interpret fs.toArray
  simp only [MessageIso.interpret, MessageIso.project, validateSchemaFields, List.filter_toArray,
    validate_filter s spec.size covers, project_filter s spec.size covers]

/-- Fusing the positional wire check and generated decoding preserves the
entire result, including the first diagnostic, with either extension policy. -/
public theorem MessageIso.decodeDense_eq {s : ProtoSchema} {α : Type} (iso : MessageIso s α)
    (bytes : ByteArray) (label : String) (required : Nat → Bool) (maxBytes : Option Nat)
    (allow wide : Bool) (dense : s.map (·.num) = List.range' 1 s.length) :
    iso.decodeDense bytes label required maxBytes allow wide dense =
      (Strict.decodeStrict bytes (denseKinds s dense) required maxBytes label allow wide *> iso.decode bytes) := by
  unfold MessageIso.decodeDense
  cases h : Strict.decodeStrict bytes (denseKinds s dense) required maxBytes label allow wide with
  | error => rfl
  | ok fs =>
    have covers : ∀ f ∈ s, f.num ≤ (denseKinds s dense).size := by
      intro f hf
      have hmem : f.num ∈ s.map FieldSpec.num := List.mem_map.mpr ⟨f, hf, rfl⟩
      rw [dense, List.mem_range'_1] at hmem
      simp only [denseKinds, List.size_toArray, List.length_map]; omega
    rw [← iso.interpret_strict h covers, MessageIso.interpret,
      (decodeStrict_fields h).2 s dense (by simp only [denseKinds, List.toList_toArray])]; rfl

/-! ### Strict round trips -/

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

private theorem strictStep_dispatch (fieldsSpec : Array Strict.FieldKind) (index : Nat)
    (expected : Strict.FieldKind) (hspec : fieldsSpec[index]? = some expected)
    (hidx : index + 1 < 2 ^ 29) (pre tail : ByteArray) (seen : Array Bool)
    (hseen : seen.getD index false = false) (out : Array Field) (label : String) (maxLen64 : Bool) :
    let keyBytes := encodeKey ByteArray.empty (index + 1) expected.wireType
    let bytes := pre ++ keyBytes ++ tail
    let start := pre.size + keyBytes.size
    Strict.decodeStep false bytes fieldsSpec label maxLen64 (seen, out, pre.size) =
      (do
        let (payload, next) ← Strict.readPayload bytes start label maxLen64 expected
        return .yield (seen.setIfInBounds index true,
          out.push ⟨index + 1, expected.wireType, payload⟩, next)) := by
  let field := index + 1
  let keyNat := (field <<< 3) + expected.wireType.toNat
  let keyBytes := encodeKey ByteArray.empty field expected.wireType
  let bytes := pre ++ keyBytes ++ tail
  have hkpos : 0 < keyBytes.size := varint_grows ByteArray.empty _
  have hne : (pre.size == bytes.size) = false := by
    simp [Nat.ne_of_lt (show pre.size < bytes.size by simp [bytes, ByteArray.size_append]; omega)]
  obtain ⟨hkeyFit, hdiv, hmod⟩ := key_nat_parts field hidx expected.wireType
  have hread1 : Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) pre.size label =
      .ok (keyNat, pre.size + keyBytes.size) :=
    readUInt32_encodeVarint keyNat hkeyFit pre tail label
  have hwt_beq : (keyNat % 8 == expected.wireType.toNat) = true := by
    rw [hmod]; exact beq_self_eq_true _
  unfold Strict.decodeStep
  change (if (pre.size == bytes.size) = true then _ else _) = _
  rw [hne]; dsimp only [bind, Except.bind]; rw [hread1]; dsimp only
  rw [hdiv, show (field == 0) = false by simp [field], show field - 1 = index by omega]
  simp only [Bool.false_eq_true, ↓reduceIte, hspec, hwt_beq, hseen, Bool.not_false, Bool.and_self]
  rfl

private def payloadBytes (k : Strict.FieldKind) (v : k.TypeOf) : ByteArray :=
  let b := k.fieldPayload v
  if k.wireType == .varint then b else encodeVarint ByteArray.empty b.size.toUInt64 ++ b

private theorem encodeOne_parts (num : Nat) (k : Strict.FieldKind) (v : k.TypeOf) :
    k.encodeOne ByteArray.empty num v = encodeKey ByteArray.empty num k.wireType ++ payloadBytes k v := by
  cases k with
  | uint32 | uint64 | bool => exact encodeVarint_eq_append _ _
  | text | bytes | nonEmptyMessage =>
    change encodeVarint _ _ ++ _ = _ ++ (_ ++ _)
    rw [encodeVarint_eq_append, ByteArray.append_assoc]; rfl

private theorem readBytes_payload (b pre post : ByteArray) (label : String) (wide : Bool)
    (hb : b.size < if wide then UInt64.size else UInt32.size) :
    let len := encodeVarint ByteArray.empty b.size.toUInt64
    Strict.readLength (Bytes.Slice.ofByteArray (pre ++ (len ++ b) ++ post)) pre.size label wide =
      .ok (b.size, pre.size + len.size) := by
  dsimp only; rw [← ByteArray.append_assoc, ByteArray.append_assoc]
  cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb
  · exact readUInt32_encodeVarint _ hb pre (b ++ post) label
  · simp only [Strict.readLength, readUInt64_encodeVarint, bind, Except.bind, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hb]
    rfl

private theorem readPayload_one (f : FieldSpec) (v : f.kind.TypeOf) (pre post : ByteArray) (label : String)
    (wide : Bool) (fit : FitsStrictFieldWith wide f v) (emit : shouldEmit f v = true) :
    let payload := payloadBytes f.kind v
    Strict.readPayload (pre ++ payload ++ post) pre.size label wide f.kind =
      .ok (f.kind.fieldPayload v, pre.size + payload.size) := by
  rcases f with ⟨num, k, ed⟩
  cases k with
  | uint32 =>
    have nto : v.toNat.toUInt64 = v.toUInt64 := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_ofNat', UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (Nat.lt_trans v.toNat_lt (by decide))])
    have hv := readUInt32_encodeVarint _ v.toNat_lt pre post label
    rw [nto] at hv
    simp only [Strict.readPayload, payloadBytes, Strict.FieldKind.wireType, Strict.FieldKind.fieldPayload,
      show (WireType.varint == .varint) = true from rfl, ↓reduceIte, hv, bind, Except.bind, nto]; rfl
  | uint64 | bool =>
    simp only [Strict.readPayload, payloadBytes, Strict.FieldKind.wireType, Strict.FieldKind.fieldPayload,
      show (WireType.varint == .varint) = true from rfl, ↓reduceIte, readUInt64_encodeVarint,
      readBool_encodeVarint, bind, Except.bind]; rfl
  | text | bytes | nonEmptyMessage =>
    let b := Strict.FieldKind.fieldPayload _ v
    have hb : b.size < if wide then UInt64.size else UInt32.size := by first | exact fit | exact fit.2
    have hl := readBytes_payload b pre post label wide hb
    dsimp only [b] at hl
    let len := encodeVarint ByteArray.empty b.size.toUInt64
    have bound : pre.size + len.size + b.size ≤ (pre ++ (len ++ b) ++ post).size := by
      simp only [ByteArray.size_append]; omega
    have get : (pre ++ (len ++ b) ++ post).extract (pre.size + len.size)
        (pre.size + len.size + b.size) = b := by
      rw [← ByteArray.append_assoc, ← ByteArray.size_append]; exact extract_mid _ _ _
    dsimp only [len, b] at bound get
    simp only [Strict.readPayload, payloadBytes, Strict.FieldKind.wireType,
      show (WireType.lengthDelimited == .varint) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hl, bind, Except.bind, bound, get]
    simp only [ByteArray.size_append, Nat.add_assoc, Strict.FieldKind.fieldPayload]
    first
    | rfl
    | rw [ite_eq_left (by decide), fromUTF8?_toUTF8]; rfl
    | rw [ite_eq_right (by decide), ite_eq_right (by
        intro h; exact (Nat.ne_of_gt (fit.1 emit)) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2))]; rfl

private theorem strictStep_one (fieldsSpec : Array Strict.FieldKind) (f : FieldSpec)
    (v : f.kind.TypeOf) (hpos : 0 < f.num) (hlt : f.num < 2 ^ 29) (maxLen64 : Bool)
    (hspec : fieldsSpec[f.num - 1]? = some f.kind)
    (hfit : FitsStrictFieldWith maxLen64 f v)
    (hemit : shouldEmit f v = true)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD (f.num - 1) false = false)
    (out : Array Field) (label : String) :
    Strict.decodeStep false (pre ++ f.kind.encodeOne ByteArray.empty f.num v ++ post) fieldsSpec label maxLen64
      (seen, out, pre.size) =
      .ok (.yield (seen.setIfInBounds (f.num - 1) true,
        out.push ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩,
        pre.size + (f.kind.encodeOne ByteArray.empty f.num v).size)) := by
  have hd := strictStep_dispatch fieldsSpec (f.num - 1) f.kind hspec (by omega) pre
    (payloadBytes f.kind v ++ post) seen hseen out label maxLen64
  rw [show f.num - 1 + 1 = f.num by omega] at hd
  have hr := readPayload_one f v (pre ++ encodeKey ByteArray.empty f.num f.kind.wireType) post
    label maxLen64 hfit hemit
  simp only [ByteArray.append_assoc, ByteArray.size_append] at hd hr
  rw [encodeOne_parts]; simp only [ByteArray.append_assoc, hd, hr, ByteArray.size_append, Nat.add_assoc]; rfl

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
    · left; rw [heq, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_left rfl, ite_eq_left hidx]; rfl
    · rcases hpre with h | ⟨g, hg, hgeq⟩
      · left; rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne heq, ← Array.getD_eq_getD_getElem?]; exact h
      · right
        rcases List.mem_cons.mp hg with rfl | htail
        · exact absurd hgeq heq
        · exact ⟨g, htail, hgeq⟩

private theorem forIn_range_loop_done (bytes : ByteArray) (fieldsSpec : Array Strict.FieldKind)
    (label : String) (maxLen64 : Bool) (fuel : Nat) (seen : Array Bool) (out : Array Field) :
    forIn (m := Except String) (List.range fuel) (seen, out, bytes.size)
      (fun _ st => Strict.decodeStep false bytes fieldsSpec label maxLen64 st) = .ok (seen, out, bytes.size) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    rw [List.range_succ_eq_map, List.forIn_cons]
    simp [Strict.decodeStep, bind, Except.bind, pure, Except.pure]

private theorem forIn_strict_schema (fieldsSpec : Array Strict.FieldKind) (label : String)
    (maxLen64 : Bool)
    (s : ProtoSchema) (vs : HValues s) (fuel : Nat)
    (hfuel : (rawFields s vs).length ≤ fuel)
    (hnums : ValidFieldNums s)
    (hspec : StrictSpecOk fieldsSpec s)
    (hfits : FitsStrictSchemaWith maxLen64 s vs)
    (pre : ByteArray) (seen : Array Bool)
    (hseen : ∀ f ∈ s, seen.getD (f.num - 1) false = false)
    (out : Array Field) :
    forIn (m := Except String) (List.range fuel) (seen, out, pre.size)
      (fun _ st => Strict.decodeStep false (pre ++ encodeSchema s vs) fieldsSpec label maxLen64 st) =
    .ok (markSeen seen (rawFields s vs), out ++ (rawFields s vs).toArray,
      (pre ++ encodeSchema s vs).size) := by
  induction s generalizing fuel pre seen out with
  | nil =>
    rcases vs with ⟨⟩
    simpa [encodeSchema, encodeSchemaAux, rawFields, markSeen] using
      forIn_range_loop_done pre fieldsSpec label maxLen64 fuel seen out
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
        have hstep := strictStep_one fieldsSpec f v hfBounds.1 hfBounds.2 maxLen64
          (hspec f (List.mem_cons_self ..)) hfFit hemit pre enc2 seen
          (hseen f (List.mem_cons_self ..)) out label
        have hassoc : pre ++ (enc1 ++ enc2) = pre ++ enc1 ++ enc2 :=
          ByteArray.append_assoc.symm
        rw [hassoc, hstep]
        dsimp only [bind, Except.bind]
        rw [List.forIn_map, ← ByteArray.size_append]
        have hseen' : ∀ g ∈ fs, (seen.setIfInBounds (f.num - 1) true).getD (g.num - 1) false = false := by
          intro g hg
          have hne : f.num - 1 ≠ g.num - 1 := by
            have hne' : f.num ≠ g.num := hhead g.num (List.mem_map.mpr ⟨g, hg, rfl⟩)
            have hgPos : 0 < g.num := (hbounds g (List.mem_cons_of_mem f hg)).1
            omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hne, ← Array.getD_eq_getD_getElem?]
          exact hseen g (List.mem_cons_of_mem f hg)
        rw [ih vs fuel' (by omega) hfsNums hfsSpec hfsFit (pre ++ enc1)
          (seen.setIfInBounds (f.num - 1) true) hseen' (out.push fld)]
        have hout : out.push fld ++ (rawFields fs vs).toArray =
            out ++ (fld :: rawFields fs vs).toArray := by
          apply Array.toList_inj.mp
          simp [Array.toList_append]
        simp [rawFields, hemit, markSeen, fld, hout, enc2]

private theorem rawFields_length_le (fieldsSpec : Array Strict.FieldKind)
    (s : ProtoSchema) (vs : HValues s)
    (hnums : ValidFieldNums s) (hspec : StrictSpecOk fieldsSpec s) :
    (rawFields s vs).length ≤ fieldsSpec.size := by
  have sub : s.map FieldSpec.num ⊆ List.range' 1 fieldsSpec.size := by
    intro n hn
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hn
    have pos := (hnums.1 f hf).1
    obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp (hspec f hf)
    rw [List.mem_range'_1]; omega
  have nodup : (s.map FieldSpec.num).Nodup := hnums.2
  simpa only [List.length_map, List.length_range'] using
    Nat.le_trans (rawFields_nums s vs).length_le (nodup.length_le_of_subset sub)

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

/-- Parameterized `Strict.decodeStrict` round-trip law (supports both 32-bit and 64-bit
length-delimited field length caps via `maxLen64`). -/
public theorem decodeStrict_encodeSchemaWith (fieldsSpec : Array Strict.FieldKind)
    (required : Nat → Bool) (maxBytes : Option Nat) (label : String) (maxLen64 : Bool)
    (s : ProtoSchema) (vs : HValues s)
    (hnums : ValidFieldNums s)
    (hspec : StrictSpecOk fieldsSpec s)
    (hreq : AllRequiredEmitted required s vs)
    (hreqCov : ∀ idx < fieldsSpec.size, required (idx + 1) = true → ∃ f ∈ s, f.num = idx + 1)
    (hfits : FitsStrictSchemaWith maxLen64 s vs)
    (hsize : ∀ limit, maxBytes = some limit → (encodeSchema s vs).size ≤ limit) :
    Strict.decodeStrict (encodeSchema s vs) fieldsSpec required maxBytes label false maxLen64 =
      .ok (rawFields s vs).toArray := by
  have hlen : (rawFields s vs).length ≤ fieldsSpec.size :=
    rawFields_length_le fieldsSpec s vs hnums hspec
  have hrange : forIn (m := Except String) [:fieldsSpec.size]
      (Array.replicate fieldsSpec.size false, #[], 0)
      (fun _ st => Strict.decodeStep false (encodeSchema s vs) fieldsSpec label maxLen64 st) =
    .ok (markSeen (Array.replicate fieldsSpec.size false) (rawFields s vs),
      (rawFields s vs).toArray, (encodeSchema s vs).size) := by
    rw [forIn_legacy_range_eq]
    have hloop := forIn_strict_schema fieldsSpec label maxLen64 s vs fieldsSpec.size hlen hnums hspec hfits
      ByteArray.empty (Array.replicate fieldsSpec.size false)
      (fun f _ => by
        simp only [Array.getD, Array.size_replicate]
        split <;> simp [Array.getElem_replicate])
      #[]
    simpa [ByteArray.empty_append, ByteArray.size_empty, Array.empty_append] using hloop
  have hcheck : fieldsSpec.size.allLTTR (fun i _ => !required (i + 1) ||
      (markSeen (Array.replicate fieldsSpec.size false) (rawFields s vs)).getD i false) = true := by
    apply Nat.allLTTR_eq_true.mpr
    intro idx hidxLt
    cases hri : required (idx + 1) with
    | false => rfl
    | true =>
      obtain ⟨f, hf, hfn⟩ := hreqCov idx hidxLt hri
      obtain ⟨fld, hfm, hfnum⟩ := required_emitted_in_rawFields hreq hf (hfn ▸ hri)
      exact markSeen_getD_true _ _ idx (by simpa [Array.size_replicate] using hidxLt)
        (.inr ⟨fld, hfm, by omega⟩)
  unfold Strict.decodeStrict
  cases hm : maxBytes with
  | none => simp only [Bool.false_eq_true, ↓reduceIte, hrange, bind, Except.bind, beq_self_eq_true, hcheck]; rfl
  | some limit =>
    simp only [hsize limit hm, Bool.false_eq_true, ↓reduceIte, hrange, bind, Except.bind, beq_self_eq_true, hcheck]
    rfl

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
      .ok (rawFields s vs).toArray :=
  decodeStrict_encodeSchemaWith fieldsSpec required (some maxBytes) label false s vs
    hnums hspec hreq hreqCov hfits (fun _ h => by cases h; exact hsize)

/-- `Strict.decodeStrict` with `maxLen64 := true` accepts `encodeSchema s vs`
when every length-delimited field payload fits in `UInt64` (and emitted
`nonEmptyMessage` fields are non-empty). -/
public theorem decodeStrict64_encodeSchema (fieldsSpec : Array Strict.FieldKind)
    (required : Nat → Bool) (maxBytes : Option Nat) (label : String)
    (s : ProtoSchema) (vs : HValues s)
    (hnums : ValidFieldNums s)
    (hspec : StrictSpecOk fieldsSpec s)
    (hreq : AllRequiredEmitted required s vs)
    (hreqCov : ∀ idx < fieldsSpec.size, required (idx + 1) = true → ∃ f ∈ s, f.num = idx + 1)
    (hfits : FitsStrictSchemaWith true s vs)
    (hsize : ∀ limit, maxBytes = some limit → (encodeSchema s vs).size ≤ limit) :
    Strict.decodeStrict (encodeSchema s vs) fieldsSpec required maxBytes label false true =
      .ok (rawFields s vs).toArray :=
  decodeStrict_encodeSchemaWith fieldsSpec required maxBytes label true s vs
    hnums hspec hreq hreqCov hfits hsize

end Hydra.Transport.Proto.ProtoSchema
