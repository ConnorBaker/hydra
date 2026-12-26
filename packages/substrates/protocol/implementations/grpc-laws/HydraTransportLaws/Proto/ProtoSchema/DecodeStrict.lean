module

public import HydraTransport.Proto.Schema
public import HydraTransport.Proto.Strict
public import Proto.Wire
public import HydraTransportLaws.Proto.WireRoundtrip
public import HydraTransportLaws.Proto.ProtoSchema
import all HydraTransport.Proto.Schema
import all HydraTransport.Proto.Strict
import all Proto.Wire
import all HydraTransportLaws.Proto.ProtoSchema
import all Init.Data.String.Basic

/-! Strict singular-field validation round-trip laws (`decodeStrict_encodeSchema`,
`decodeStrict64_encodeSchema`) for `Hydra.Transport.Proto.ProtoSchema`. -/

namespace Hydra.Transport.Proto.ProtoSchema

open Proto.Wire (Field WireType decodeFields decodeFieldsAux encodeBool encodeBytes
  encodeKey encodeString encodeUInt32 encodeVarint fieldBytes? fieldString? fieldUInt32?)
open Hydra.Transport.Proto.WireRoundtrip

/-! ### 3. `decodeStrict_encodeSchema` -/

/-- Exact loop body of `Strict.decodeStrict` (with `allowUnknown = false`). -/
private def strictStep (bytes : ByteArray) (fieldsSpec : Array Strict.FieldKind)
    (label : String) (maxLen64 : Bool) (st : Array Bool × Array Field × Nat) :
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
          match expected, wire with
          | .uint64, .varint =>
            let (v64, next) ← Strict.readUInt64 (Bytes.Slice.ofByteArray bytes) start label
            pure (.yield (seen.setIfInBounds index true,
              out.push ⟨index + 1, wire, encodeVarint ByteArray.empty v64⟩, next))
          | .bool, .varint =>
            let (vb, next) ← Strict.readBool (Bytes.Slice.ofByteArray bytes) start label
            pure (.yield (seen.setIfInBounds index true,
              out.push ⟨index + 1, wire, encodeVarint ByteArray.empty vb⟩, next))
          | _, .varint =>
            let (value, next) ← Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label
            pure (.yield (seen.setIfInBounds index true,
              out.push ⟨index + 1, wire, encodeVarint ByteArray.empty value.toUInt64⟩, next))
          | _, .lengthDelimited =>
            let (value, next) ← if maxLen64 then
                let (v64, next) ← Strict.readUInt64 (Bytes.Slice.ofByteArray bytes) start label
                pure (v64.toNat, next)
              else Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label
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
              | .bytes | .uint32 | .uint64 | .bool =>
                pure (.yield (seen.setIfInBounds index true, out.push ⟨index + 1, wire, slice⟩, finish))
            else throw s!"truncated {label} field"
          | _, .fixed64 | _, .fixed32 | _, .startGroup | _, .endGroup =>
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
    (b : ByteArray) (maxLen64 : Bool)
    (hkind : expected = .bytes ∨
      (expected = .text ∧ (String.fromUTF8? b).isSome = true) ∨
      (expected = .nonEmptyMessage ∧ 0 < b.size))
    (hidx : index + 1 < 2 ^ 29) (hb : b.size < if maxLen64 then UInt64.size else UInt32.size)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD index false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ encodeBytes ByteArray.empty (index + 1) b ++ post) fieldsSpec label maxLen64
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
  have hread32 : maxLen64 = false →
      Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) (pre.size + keyBytes.size) label =
      .ok (b.size, pre.size + keyBytes.size + lenBytes.size) := by
    intro hf; subst hf; simp only [Bool.false_eq_true, ↓reduceIte] at hb
    rw [hbytes2]; simpa only [ByteArray.size_append] using
      readUInt32_encodeVarint b.size hb (pre ++ keyBytes) (b ++ post) label
  have hread64 : maxLen64 = true →
      Strict.readUInt64 (Bytes.Slice.ofByteArray bytes) (pre.size + keyBytes.size) label =
      .ok (b.size.toUInt64, pre.size + keyBytes.size + lenBytes.size) := by
    intro ht; subst ht; rw [hbytes2]; simpa only [ByteArray.size_append] using
      readUInt64_encodeVarint b.size.toUInt64 (pre ++ keyBytes) (b ++ post) label
  have hto64 : maxLen64 = true → b.size.toUInt64.toNat = b.size := by
    intro ht; subst ht; simp only [↓reduceIte] at hb
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hb]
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
  cases hm : maxLen64 with
  | false =>
    have hr := hread32 hm
    rcases hkind with rfl | ⟨rfl, hutf8⟩ | ⟨rfl, hpos⟩ <;>
    · dsimp only [Strict.FieldKind.wireType]
      rw [ite_eq_right Bool.false_ne_true]
      dsimp only [bytes] at hr
      rw [hr]; dsimp only
      try rw [ite_eq_left hfin, hextract]
      try rw [ite_eq_left hutf8]
      try rw [show (b.size == 0) = false by simp [Nat.ne_of_gt hpos], ite_eq_right (by simp)]
      rw [hsz]; rfl
  | true =>
    have hr := hread64 hm
    have ht := hto64 hm
    rcases hkind with rfl | ⟨rfl, hutf8⟩ | ⟨rfl, hpos⟩ <;>
    · dsimp only [Strict.FieldKind.wireType]
      rw [ite_eq_left rfl]
      dsimp only [bytes] at hr
      rw [hr]; dsimp only [pure, Except.pure]; rw [ht]
      try rw [ite_eq_left hfin, hextract]
      try rw [ite_eq_left hutf8]
      try rw [show (b.size == 0) = false by simp [Nat.ne_of_gt hpos], ite_eq_right (by simp)]
      try rw [hsz]

private theorem strictStep_uint32 (fieldsSpec : Array Strict.FieldKind) (index : Nat)
    (hspec : fieldsSpec[index]? = some .uint32)
    (hidx : index + 1 < 2 ^ 29) (v : UInt32) (maxLen64 : Bool)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD index false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ encodeUInt32 ByteArray.empty (index + 1) v ++ post) fieldsSpec label maxLen64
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

private theorem strictStep_uint64 (fieldsSpec : Array Strict.FieldKind) (index : Nat)
    (hspec : fieldsSpec[index]? = some .uint64) (hidx : index + 1 < 2 ^ 29) (v : UInt64)
    (maxLen64 : Bool)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD index false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ encodeUInt64 ByteArray.empty (index + 1) v ++ post) fieldsSpec label maxLen64
      (seen, out, pre.size) =
      .ok (.yield (seen.setIfInBounds index true,
        out.push ⟨index + 1, .varint, encodeVarint ByteArray.empty v⟩,
        pre.size + (encodeUInt64 ByteArray.empty (index + 1) v).size)) := by
  let field := index + 1
  let bytes := pre ++ encodeUInt64 ByteArray.empty field v ++ post
  let keyNat := (field <<< 3) + WireType.varint.toNat
  let keyBytes := encodeKey ByteArray.empty field .varint
  let valBytes := encodeVarint ByteArray.empty v
  have henc : encodeUInt64 ByteArray.empty field v = keyBytes ++ valBytes := encodeVarint_eq_append keyBytes v
  have hkpos : 0 < keyBytes.size := varint_grows ByteArray.empty _
  have hbytes1 : bytes = pre ++ keyBytes ++ (valBytes ++ post) := by dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hbytes2 : bytes = (pre ++ keyBytes) ++ valBytes ++ post := by dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hne : (pre.size == bytes.size) = false := by
    have hlt : pre.size < bytes.size := by rw [hbytes1]; simp only [ByteArray.size_append]; omega
    simp [Nat.ne_of_lt hlt]
  obtain ⟨hkeyFit, hdiv, hmod⟩ := key_nat_parts field hidx .varint
  have hread1 : Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) pre.size label = .ok (keyNat, pre.size + keyBytes.size) := by
    rw [hbytes1]; exact readUInt32_encodeVarint keyNat hkeyFit pre (valBytes ++ post) label
  have hread2 : Strict.readUInt64 (Bytes.Slice.ofByteArray bytes) (pre.size + keyBytes.size) label =
      .ok (v, pre.size + keyBytes.size + valBytes.size) := by
    rw [hbytes2]; simpa only [ByteArray.size_append] using readUInt64_encodeVarint v (pre ++ keyBytes) post label
  have hsz : pre.size + (encodeUInt64 ByteArray.empty field v).size = pre.size + keyBytes.size + valBytes.size := by
    rw [henc, ByteArray.size_append]; omega
  unfold strictStep; change (if (pre.size == bytes.size) = true then _ else _) = _; rw [hne]
  dsimp only [bind, Except.bind]; rw [hread1]; dsimp only
  rw [hdiv, show (field == 0) = false by simp [field], show (field - 1) = index by omega]
  have hwt_beq : (keyNat % 8 == WireType.varint.toNat) = true := by rw [hmod]; exact beq_self_eq_true _
  simp only [Bool.false_eq_true, ↓reduceIte, hspec, Strict.FieldKind.wireType, hwt_beq, hseen, Bool.not_false, Bool.and_self]
  rw [hread2]; dsimp only; rw [hsz]; rfl

private theorem strictStep_bool (fieldsSpec : Array Strict.FieldKind) (index : Nat)
    (hspec : fieldsSpec[index]? = some .bool) (hidx : index + 1 < 2 ^ 29) (v : Bool)
    (maxLen64 : Bool)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD index false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ encodeBool ByteArray.empty (index + 1) v ++ post) fieldsSpec label maxLen64
      (seen, out, pre.size) =
      .ok (.yield (seen.setIfInBounds index true,
        out.push ⟨index + 1, .varint, encodeVarint ByteArray.empty (if v then (1 : UInt32) else 0).toUInt64⟩,
        pre.size + (encodeBool ByteArray.empty (index + 1) v).size)) := by
  let field := index + 1
  let bytes := pre ++ encodeBool ByteArray.empty field v ++ post
  let keyNat := (field <<< 3) + WireType.varint.toNat
  let keyBytes := encodeKey ByteArray.empty field .varint
  let valBytes := encodeVarint ByteArray.empty (if v then (1 : UInt32) else 0).toUInt64
  have henc : encodeBool ByteArray.empty field v = keyBytes ++ valBytes := by
    change encodeVarint keyBytes (if v then (1 : UInt32) else 0).toUInt64 = keyBytes ++ valBytes
    exact encodeVarint_eq_append keyBytes _
  have hkpos : 0 < keyBytes.size := varint_grows ByteArray.empty _
  have hbytes1 : bytes = pre ++ keyBytes ++ (valBytes ++ post) := by dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hbytes2 : bytes = (pre ++ keyBytes) ++ valBytes ++ post := by dsimp only [bytes]; rw [henc]; simp only [ByteArray.append_assoc]
  have hne : (pre.size == bytes.size) = false := by
    have hlt : pre.size < bytes.size := by rw [hbytes1]; simp only [ByteArray.size_append]; omega
    simp [Nat.ne_of_lt hlt]
  obtain ⟨hkeyFit, hdiv, hmod⟩ := key_nat_parts field hidx .varint
  have hread1 : Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) pre.size label = .ok (keyNat, pre.size + keyBytes.size) := by
    rw [hbytes1]; exact readUInt32_encodeVarint keyNat hkeyFit pre (valBytes ++ post) label
  have hread2 : Strict.readBool (Bytes.Slice.ofByteArray bytes) (pre.size + keyBytes.size) label =
      .ok ((if v then (1 : UInt32) else 0).toUInt64, pre.size + keyBytes.size + valBytes.size) := by
    rw [hbytes2]; simpa only [ByteArray.size_append] using readBool_encodeVarint v (pre ++ keyBytes) post label
  have hsz : pre.size + (encodeBool ByteArray.empty field v).size = pre.size + keyBytes.size + valBytes.size := by
    rw [henc, ByteArray.size_append]; omega
  unfold strictStep; change (if (pre.size == bytes.size) = true then _ else _) = _; rw [hne]
  dsimp only [bind, Except.bind]; rw [hread1]; dsimp only
  rw [hdiv, show (field == 0) = false by simp [field], show (field - 1) = index by omega]
  have hwt_beq : (keyNat % 8 == WireType.varint.toNat) = true := by rw [hmod]; exact beq_self_eq_true _
  simp only [Bool.false_eq_true, ↓reduceIte, hspec, Strict.FieldKind.wireType, hwt_beq, hseen, Bool.not_false, Bool.and_self]
  rw [hread2]; dsimp only; rw [hsz]; rfl

private theorem strictStep_one (fieldsSpec : Array Strict.FieldKind) (f : FieldSpec)
    (v : f.kind.TypeOf) (hpos : 0 < f.num) (hlt : f.num < 2 ^ 29) (maxLen64 : Bool)
    (hspec : fieldsSpec[f.num - 1]? = some f.kind.toStrict)
    (hfit : FitsStrictFieldWith maxLen64 f v)
    (hemit : shouldEmit f v = true)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD (f.num - 1) false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ f.kind.encodeOne ByteArray.empty f.num v ++ post) fieldsSpec label maxLen64
      (seen, out, pre.size) =
      .ok (.yield (seen.setIfInBounds (f.num - 1) true,
        out.push ⟨f.num, f.kind.wireType, f.kind.fieldPayload v⟩,
        pre.size + (f.kind.encodeOne ByteArray.empty f.num v).size)) := by
  have hsucc : f.num - 1 + 1 = f.num := by omega
  have hidx : f.num - 1 + 1 < 2 ^ 29 := by omega
  rcases f with ⟨num, kind, emitDefault⟩
  cases kind with
  | uint32 =>
    simpa [hsucc, ScalarKind.encodeOne, ScalarKind.wireType, ScalarKind.fieldPayload] using
      strictStep_uint32 fieldsSpec (num - 1) hspec hidx v maxLen64 pre post seen hseen out label
  | uint64 =>
    simpa [hsucc, ScalarKind.encodeOne, ScalarKind.wireType, ScalarKind.fieldPayload] using
      strictStep_uint64 fieldsSpec (num - 1) hspec hidx v maxLen64 pre post seen hseen out label
  | bool =>
    simpa [hsucc, ScalarKind.encodeOne, ScalarKind.wireType, ScalarKind.fieldPayload] using
      strictStep_bool fieldsSpec (num - 1) hspec hidx v maxLen64 pre post seen hseen out label
  | text =>
    have hs : v.toUTF8.size < if maxLen64 then UInt64.size else UInt32.size := hfit
    have heq : encodeString ByteArray.empty num v = encodeBytes ByteArray.empty num v.toUTF8 := rfl
    have hstep := strictStep_bytes fieldsSpec (num - 1) .text hspec v.toUTF8 maxLen64
      (.inr (.inl ⟨rfl, by rw [fromUTF8?_toUTF8]; rfl⟩)) hidx hs pre post seen hseen out label
    simpa only [hsucc, ScalarKind.encodeOne, ScalarKind.wireType, ScalarKind.fieldPayload, heq] using hstep
  | bytes =>
    have hb : v.size < if maxLen64 then UInt64.size else UInt32.size := hfit
    simpa [hsucc, ScalarKind.encodeOne, ScalarKind.wireType, ScalarKind.fieldPayload] using
      strictStep_bytes fieldsSpec (num - 1) .bytes hspec v maxLen64 (.inl rfl) hidx hb pre post seen hseen out label
  | nonEmptyMessage =>
    have hpair : (shouldEmit ⟨num, .nonEmptyMessage, emitDefault⟩ v = true → 0 < v.size) ∧
        v.size < if maxLen64 then UInt64.size else UInt32.size := hfit
    simpa [hsucc, ScalarKind.encodeOne, ScalarKind.wireType, ScalarKind.fieldPayload] using
      strictStep_bytes fieldsSpec (num - 1) .nonEmptyMessage hspec v maxLen64
        (.inr (.inr ⟨rfl, hpair.1 hemit⟩)) hidx hpair.2 pre post seen hseen out label

private theorem decodeStrict_false_eq (bytes : ByteArray) (fieldsSpec : Array Strict.FieldKind)
    (required : Nat → Bool) (maxBytes : Option Nat) (label : String) (maxLen64 : Bool)
    (hsize : ∀ limit, maxBytes = some limit → bytes.size ≤ limit) :
    Strict.decodeStrict bytes fieldsSpec required maxBytes label false maxLen64 = (do
      let (seen, out, pos) ← forIn (m := Except String) [:fieldsSpec.size]
        (Array.replicate fieldsSpec.size false, #[], 0)
        (fun _ st => strictStep bytes fieldsSpec label maxLen64 st)
      if (pos == bytes.size) = true then
        forIn (m := Except String) [:fieldsSpec.size] PUnit.unit fun index _ =>
          if required (index + 1) = true then
            if seen.getD index false = true then pure (.yield PUnit.unit)
            else throw s!"missing {label} field"
          else pure (.yield PUnit.unit)
        pure out
      else throw s!"extra {label} fields") := by
  unfold Strict.decodeStrict
  have stepEq : (fun (_ : Nat) (st : Array Bool × Array Field × Nat) =>
      if (st.2.2 == bytes.size) = true then pure (.done st)
      else do
        let (key, start) ← Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) st.2.2 label
        if (key / 8 == 0) = true then throw s!"invalid {label} field number"
        else match fieldsSpec[key / 8 - 1]? with
          | none => throw s!"unknown {label} field"
          | some expected =>
            let wire := expected.wireType
            if (key % 8 == wire.toNat && !st.1.getD (key / 8 - 1) false) = true then
              let payload ← match expected, wire with
                | .uint64, .varint =>
                  let (v64, next) ← Strict.readUInt64 (Bytes.Slice.ofByteArray bytes) start label
                  pure (encodeVarint ByteArray.empty v64, next)
                | .bool, .varint =>
                  let (vb, next) ← Strict.readBool (Bytes.Slice.ofByteArray bytes) start label
                  pure (encodeVarint ByteArray.empty vb, next)
                | _, .varint =>
                  let (value, next) ← Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label
                  pure (encodeVarint ByteArray.empty value.toUInt64, next)
                | _, .lengthDelimited =>
                  let (value, next) ← if maxLen64 then
                      let (v64, next) ← Strict.readUInt64 (Bytes.Slice.ofByteArray bytes) start label
                      pure (v64.toNat, next)
                    else Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label
                  let finish := next + value
                  if finish ≤ bytes.size then
                    let slice := bytes.extract next finish
                    match expected with
                    | .text =>
                      if (String.fromUTF8? slice).isSome = true then pure (slice, finish)
                      else throw s!"invalid {label} text"
                    | .nonEmptyMessage =>
                      if (value == 0) = true then throw s!"empty {label} submessage"
                      else pure (slice, finish)
                    | .bytes | .uint32 | .uint64 | .bool => pure (slice, finish)
                  else throw s!"truncated {label} field"
                | _, .fixed64 | _, .fixed32 | _, .startGroup | _, .endGroup =>
                  throw s!"unsupported {label} wire type"
              pure (.yield (st.1.setIfInBounds (key / 8 - 1) true,
                st.2.1.push ⟨key / 8 - 1 + 1, wire, payload.1⟩, payload.2))
            else throw s!"wrong wire type or repeated {label} field") =
      (fun _ st => strictStep bytes fieldsSpec label maxLen64 st) := by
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
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [↓reduceIte]
              cases expected with
              | uint64 =>
                dsimp only [Strict.FieldKind.wireType]
                cases Strict.readUInt64 (Bytes.Slice.ofByteArray bytes) start label <;> rfl
              | bool =>
                dsimp only [Strict.FieldKind.wireType]
                cases Strict.readBool (Bytes.Slice.ofByteArray bytes) start label <;> rfl
              | uint32 =>
                dsimp only [Strict.FieldKind.wireType]
                cases Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label <;> rfl
              | text =>
                dsimp only [Strict.FieldKind.wireType]
                cases maxLen64 <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · cases Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label with
                  | error _ => rfl
                  | ok q =>
                    rcases q with ⟨value, next⟩
                    by_cases hf : next + value ≤ bytes.size
                    · simp only [hf, ↓reduceIte]
                      by_cases hu : (String.fromUTF8? (bytes.extract next (next + value))).isSome = true <;>
                        simp only [hu, ↓reduceIte] <;> rfl
                    · simp only [hf, ↓reduceIte]; rfl
                · cases Strict.readUInt64 (Bytes.Slice.ofByteArray bytes) start label with
                  | error _ => rfl
                  | ok q =>
                    rcases q with ⟨v64, next⟩
                    dsimp only [pure, Except.pure]
                    by_cases hf : next + v64.toNat ≤ bytes.size
                    · simp only [hf, ↓reduceIte]
                      by_cases hu : (String.fromUTF8? (bytes.extract next (next + v64.toNat))).isSome = true <;>
                        simp only [hu, ↓reduceIte] <;> rfl
                    · simp only [hf, ↓reduceIte]; rfl
              | bytes =>
                dsimp only [Strict.FieldKind.wireType]
                cases maxLen64 <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · cases Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label with
                  | error _ => rfl
                  | ok q =>
                    rcases q with ⟨value, next⟩
                    by_cases hf : next + value ≤ bytes.size <;> simp only [hf, ↓reduceIte] <;> rfl
                · cases Strict.readUInt64 (Bytes.Slice.ofByteArray bytes) start label with
                  | error _ => rfl
                  | ok q =>
                    rcases q with ⟨v64, next⟩
                    dsimp only [pure, Except.pure]
                    by_cases hf : next + v64.toNat ≤ bytes.size <;> simp only [hf, ↓reduceIte] <;> rfl
              | nonEmptyMessage =>
                dsimp only [Strict.FieldKind.wireType]
                cases maxLen64 <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · cases Strict.readUInt32 (Bytes.Slice.ofByteArray bytes) start label with
                  | error _ => rfl
                  | ok q =>
                    rcases q with ⟨value, next⟩
                    by_cases hf : next + value ≤ bytes.size
                    · simp only [hf, ↓reduceIte]
                      by_cases hv : (value == 0) = true <;> simp only [hv, ↓reduceIte] <;> rfl
                    · simp only [hf, ↓reduceIte]; rfl
                · cases Strict.readUInt64 (Bytes.Slice.ofByteArray bytes) start label with
                  | error _ => rfl
                  | ok q =>
                    rcases q with ⟨v64, next⟩
                    dsimp only [pure, Except.pure]
                    by_cases hf : next + v64.toNat ≤ bytes.size
                    · simp only [hf, ↓reduceIte]
                      by_cases hv : (v64.toNat == 0) = true <;> simp only [hv, ↓reduceIte] <;> rfl
                    · simp only [hf, ↓reduceIte]; rfl
        · simp only [↓reduceIte, hzero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  cases hm : maxBytes with
  | none =>
    simp only [Bool.false_eq_true]
    exact congrArg (fun g => Bind.bind (forIn (m := Except String) [:fieldsSpec.size]
      (Array.replicate fieldsSpec.size false, #[], 0) g) _) stepEq
  | some limit =>
    simp only [hsize limit hm, ↓reduceIte, Bool.false_eq_true]
    exact congrArg (fun g => Bind.bind (forIn (m := Except String) [:fieldsSpec.size]
      (Array.replicate fieldsSpec.size false, #[], 0) g) _) stepEq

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
    (label : String) (maxLen64 : Bool) (fuel : Nat) (seen : Array Bool) (out : Array Field) :
    forIn (m := Except String) (List.range fuel) (seen, out, bytes.size)
      (fun _ st => strictStep bytes fieldsSpec label maxLen64 st) = .ok (seen, out, bytes.size) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    rw [List.range_succ_eq_map, List.forIn_cons]
    simp [strictStep, bind, Except.bind, pure, Except.pure]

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
      (fun _ st => strictStep (pre ++ encodeSchema s vs) fieldsSpec label maxLen64 st) =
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
        have hrangeMap : forIn (m := Except String) (List.map Nat.succ (List.range fuel'))
            (seen.setIfInBounds (f.num - 1) true, out.push fld, pre.size + enc1.size)
            (fun _ st => strictStep (pre ++ enc1 ++ enc2) fieldsSpec label maxLen64 st) =
          forIn (m := Except String) (List.range fuel')
            (seen.setIfInBounds (f.num - 1) true, out.push fld, (pre ++ enc1).size)
            (fun _ st => strictStep ((pre ++ enc1) ++ enc2) fieldsSpec label maxLen64 st) := by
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
    have hslot := hspec g hg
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
  rw [decodeStrict_false_eq (encodeSchema s vs) fieldsSpec required maxBytes label maxLen64 hsize]
  have hlen : (rawFields s vs).length ≤ fieldsSpec.size :=
    rawFields_length_le fieldsSpec s vs hnums hspec
  have hrange : forIn (m := Except String) [:fieldsSpec.size]
      (Array.replicate fieldsSpec.size false, #[], 0)
      (fun _ st => strictStep (encodeSchema s vs) fieldsSpec label maxLen64 st) =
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
