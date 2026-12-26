module

public import HydraTransport.Proto.Strict
public import Proto.Wire
public import HydraTransportLaws.Proto.WireRoundtrip
import all HydraTransport.Proto.Strict
import all Proto.Wire
import Std.Data.String.ToNat
import all Init.Data.Nat.ToString
import all Init.Data.String.Basic

/-! Round-trip laws for `Hydra.Transport.Proto.Strict` canonical integer and
message-shape decoders over the total definitions in `Proto.Wire`. -/

namespace Hydra.Transport.Proto.WireRoundtrip

open Proto.Wire (Field WireType decodeFields decodeFieldsAux decodeVarint decodeVarintGo
  encodeBytes encodeKey encodeString encodeUInt32 encodeVarint fieldBytes? fieldString? fieldUInt32?)

/-! ### `Strict.canonicalUInt64` round-trip -/

/-- Any `UInt64` formatted with `toString` round-trips through `Strict.canonicalUInt64`. -/
public theorem canonicalUInt64_toString (n : UInt64) (label : String := "identifier") :
    Strict.canonicalUInt64 (toString n) label = .ok n := by
  have hstr : toString n = n.toNat.repr := rfl
  have hnat : n.toNat.repr.toNat? = some n.toNat := Nat.toNat?_repr n.toNat
  have hcanon : Strict.canonicalNat (toString n) label = .ok n.toNat := by
    unfold Strict.canonicalNat
    rw [hstr, hnat]
    simp only [toString, beq_self_eq_true, ↓reduceIte]
    rfl
  unfold Strict.canonicalUInt64
  rw [hcanon]
  simp only [bind, Except.bind, n.toNat_lt, ↓reduceDIte]
  rw [show UInt64.ofNatLT n.toNat n.toNat_lt = n from UInt64.toNat_inj.mp (UInt64.toNat_ofNatLT)]
  rfl

/-- Decimal rendering of any `UInt64` is non-empty. -/
public theorem toString_uint64_isEmpty (n : UInt64) : (toString n).isEmpty = false := by
  have hpos : 0 < n.toNat.repr.length := Nat.length_repr_pos
  rw [Bool.eq_false_iff]
  intro h
  have hempty : n.toNat.repr = "" := String.isEmpty_iff.mp h
  rw [hempty] at hpos
  simp at hpos

private theorem decimal_utf8ByteSize_eq_length (m : Nat) :
    m.repr.utf8ByteSize = m.repr.length := by
  have hdigit : ∀ k < 10, (Nat.digitChar k).utf8Size = 1 := by
    intro k hk; match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  by_cases hm : m < 10
  · rw [Nat.repr_of_lt hm]; simpa using hdigit m hm
  · rw [Nat.repr_of_ge (Nat.le_of_not_gt hm)]
    simp [hdigit _ (Nat.mod_lt m (by decide)), decimal_utf8ByteSize_eq_length (m / 10)]
termination_by m
decreasing_by
  have : 10 ≤ m := Nat.le_of_not_gt hm
  omega

/-- Decimal rendering of any `UInt64` occupies at most 20 UTF-8 bytes. -/
public theorem toString_uint64_utf8ByteSize_le (n : UInt64) :
    (toString n).toUTF8.size ≤ 20 := by
  have hle : n.toNat ≤ UInt64.size - 1 := Nat.le_sub_one_of_lt n.toNat_lt
  change n.toNat.repr.utf8ByteSize ≤ 20
  rw [decimal_utf8ByteSize_eq_length n.toNat]
  have hlen : n.toNat.repr.length ≤ (UInt64.size - 1).repr.length :=
    (Nat.length_repr_le_iff Nat.length_repr_pos).mpr
      (Nat.lt_of_le_of_lt hle ((Nat.length_repr_le_iff Nat.length_repr_pos).mp (Nat.le_refl _)))
  have hmax : (UInt64.size - 1).repr.length = 20 := by decide
  exact hmax ▸ hlen

/-! ### `Strict.decodeStrict` round-trip helpers -/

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
    (hkind : expected = .bytes ∨ (expected = .text ∧ (String.fromUTF8? b).isSome = true))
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
  have hkpos : 0 < keyBytes.size :=
    varint_grows ByteArray.empty _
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
    rcases hkind with rfl | ⟨rfl, _⟩ <;> rfl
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
  rcases hkind with rfl | ⟨rfl, hutf8⟩
  · dsimp only [Strict.FieldKind.wireType]
    rw [ite_eq_left hfin, hextract, hsz]; rfl
  · dsimp only [Strict.FieldKind.wireType]
    rw [ite_eq_left hfin, hextract, ite_eq_left hutf8, hsz]; rfl

private theorem strictStep_string (fieldsSpec : Array Strict.FieldKind) (index : Nat)
    (hspec : fieldsSpec[index]? = some .text)
    (hidx : index + 1 < 2 ^ 29) (s : String) (hs : s.toUTF8.size < UInt32.size)
    (pre post : ByteArray) (seen : Array Bool) (hseen : seen.getD index false = false)
    (out : Array Field) (label : String) :
    strictStep (pre ++ encodeString ByteArray.empty (index + 1) s ++ post) fieldsSpec label
      (seen, out, pre.size) =
      .ok (.yield (seen.setIfInBounds index true, out.push ⟨index + 1, .lengthDelimited, s.toUTF8⟩,
        pre.size + (encodeString ByteArray.empty (index + 1) s).size)) :=
  strictStep_bytes fieldsSpec index .text hspec s.toUTF8
    (.inr ⟨rfl, by rw [fromUTF8?_toUTF8]; rfl⟩) hidx hs pre post seen hseen out label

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
  have hkpos : 0 < keyBytes.size :=
    varint_grows ByteArray.empty _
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
                by_cases hf : next + value ≤ bytes.size
                · simp only [hf, ↓reduceIte]
                  by_cases hu : (String.fromUTF8? (bytes.extract next (next + value))).isSome = true
                  · simp only [hu, ↓reduceIte]; rfl
                  · simp only [hu]; rfl
                · simp only [hf, ↓reduceIte]; rfl
              · dsimp only [Strict.FieldKind.wireType]
                by_cases hf : next + value ≤ bytes.size <;> simp only [hf, ↓reduceIte] <;> rfl
              · dsimp only [Strict.FieldKind.wireType]
                by_cases hf : next + value ≤ bytes.size
                · simp only [hf, ↓reduceIte]
                  by_cases hv : (value == 0) = true
                  · simp only [hv, ↓reduceIte]; rfl
                  · simp only [hv]; rfl
                · simp only [hf, ↓reduceIte]; rfl
      · simp only [↓reduceIte, hzero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

private theorem forIn_range5 {m : Type → Type} [Monad m] {β : Type} (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [:5] init f = forIn [0, 1, 2, 3, 4] init f := by
  exact Std.Legacy.Range.forIn_eq_forIn_range' (r := [:5]) (init := init) (f := f)

/-- `Strict.decodeStrict` round-trips a 5-field `#[.text, .text, .text, .bytes, .bytes]`
message when all five fields are present and within `maxBytes`. -/
public theorem decodeStrict_req5 (s1 s2 s3 : String) (b4 b5 : ByteArray)
    (maxBytes : Nat) (label : String)
    (hs1 : s1.toUTF8.size < UInt32.size) (hs2 : s2.toUTF8.size < UInt32.size)
    (hs3 : s3.toUTF8.size < UInt32.size) (hb4 : b4.size < UInt32.size)
    (hb5 : b5.size < UInt32.size)
    (hsize : (encodeString ByteArray.empty 1 s1 ++
      encodeString ByteArray.empty 2 s2 ++
      encodeString ByteArray.empty 3 s3 ++
      encodeBytes ByteArray.empty 4 b4 ++
      encodeBytes ByteArray.empty 5 b5).size ≤ maxBytes) :
    Strict.decodeStrict
      (encodeString ByteArray.empty 1 s1 ++
        encodeString ByteArray.empty 2 s2 ++
        encodeString ByteArray.empty 3 s3 ++
        encodeBytes ByteArray.empty 4 b4 ++
        encodeBytes ByteArray.empty 5 b5)
      #[.text, .text, .text, .bytes, .bytes] (· ≤ 3) (some maxBytes) label =
      .ok #[⟨1, .lengthDelimited, s1.toUTF8⟩,
            ⟨2, .lengthDelimited, s2.toUTF8⟩,
            ⟨3, .lengthDelimited, s3.toUTF8⟩,
            ⟨4, .lengthDelimited, b4⟩,
            ⟨5, .lengthDelimited, b5⟩] := by
  let f1 := encodeString ByteArray.empty 1 s1
  let f2 := encodeString ByteArray.empty 2 s2
  let f3 := encodeString ByteArray.empty 3 s3
  let f4 := encodeBytes ByteArray.empty 4 b4
  let f5 := encodeBytes ByteArray.empty 5 b5
  let bytes := f1 ++ f2 ++ f3 ++ f4 ++ f5
  let spec : Array Strict.FieldKind := #[.text, .text, .text, .bytes, .bytes]
  have step1 := strictStep_string spec 0 rfl (by decide) s1 hs1
    ByteArray.empty (f2 ++ f3 ++ f4 ++ f5) (Array.replicate 5 false) rfl #[] label
  have step2 := strictStep_string spec 1 rfl (by decide) s2 hs2
    f1 (f3 ++ f4 ++ f5) #[true, false, false, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩] label
  have step3 := strictStep_string spec 2 rfl (by decide) s3 hs3
    (f1 ++ f2) (f4 ++ f5) #[true, true, false, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩] label
  have step4 := strictStep_bytes spec 3 .bytes rfl b4 (.inl rfl) (by decide) hb4
    (f1 ++ f2 ++ f3) f5 #[true, true, true, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
      ⟨3, .lengthDelimited, s3.toUTF8⟩] label
  have step5 := strictStep_bytes spec 4 .bytes rfl b5 (.inl rfl) (by decide) hb5
    (f1 ++ f2 ++ f3 ++ f4) ByteArray.empty #[true, true, true, true, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
      ⟨3, .lengthDelimited, s3.toUTF8⟩, ⟨4, .lengthDelimited, b4⟩] label
  have hb1 : bytes = ByteArray.empty ++ f1 ++ (f2 ++ f3 ++ f4 ++ f5) := by
    simp only [bytes, ByteArray.empty_append, ByteArray.append_assoc]
  have hb2 : bytes = f1 ++ f2 ++ (f3 ++ f4 ++ f5) := by
    simp only [bytes, ByteArray.append_assoc]
  have hb3 : bytes = (f1 ++ f2) ++ f3 ++ (f4 ++ f5) := by
    simp only [bytes, ByteArray.append_assoc]
  have hb4' : bytes = (f1 ++ f2 ++ f3) ++ f4 ++ f5 := by
    simp only [bytes, ByteArray.append_assoc]
  have hb5' : bytes = (f1 ++ f2 ++ f3 ++ f4) ++ f5 ++ ByteArray.empty := by
    simp only [bytes, ByteArray.append_empty, ByteArray.append_assoc]
  rw [← hb1] at step1; rw [show ByteArray.empty.size = 0 from rfl] at step1
  rw [← hb2] at step2; rw [← hb3] at step3
  rw [← hb4'] at step4; rw [← hb5'] at step5
  have hstep1' : strictStep bytes spec label (Array.replicate 5 false, #[], 0) =
      .ok (.yield (#[true, false, false, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩], f1.size)) := by
    rw [step1]; simp only [Nat.zero_add]; rfl
  have hstep2' : strictStep bytes spec label (#[true, false, false, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩], f1.size) =
      .ok (.yield (#[true, true, false, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩],
        (f1 ++ f2).size)) := by
    simpa [ByteArray.size_append] using step2
  have hstep3' : strictStep bytes spec label (#[true, true, false, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩],
      (f1 ++ f2).size) =
      .ok (.yield (#[true, true, true, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩],
        (f1 ++ f2 ++ f3).size)) := by
    simpa [ByteArray.size_append] using step3
  have hstep4' : strictStep bytes spec label (#[true, true, true, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
        ⟨3, .lengthDelimited, s3.toUTF8⟩],
      (f1 ++ f2 ++ f3).size) =
      .ok (.yield (#[true, true, true, true, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩, ⟨4, .lengthDelimited, b4⟩],
        (f1 ++ f2 ++ f3 ++ f4).size)) := by
    simpa [ByteArray.size_append] using step4
  have hstep5' : strictStep bytes spec label (#[true, true, true, true, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
        ⟨3, .lengthDelimited, s3.toUTF8⟩, ⟨4, .lengthDelimited, b4⟩],
      (f1 ++ f2 ++ f3 ++ f4).size) =
      .ok (.yield (#[true, true, true, true, true],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩, ⟨4, .lengthDelimited, b4⟩,
          ⟨5, .lengthDelimited, b5⟩],
        bytes.size)) := by
    simpa [bytes, ByteArray.size_append] using step5
  rw [decodeStrict_false_eq bytes spec (· ≤ 3) maxBytes label hsize]
  have hspecsz : spec.size = 5 := rfl
  rw [hspecsz]
  simp only [forIn_range5, List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure,
    hstep1', hstep2', hstep3', hstep4', hstep5', beq_self_eq_true, ↓reduceIte]
  rfl

/-- `Strict.decodeStrict` round-trips a 5-field `#[.text, .text, .text, .uint32, .bytes]`
message when all five fields are present and within `maxBytes`. -/
public theorem decodeStrict_reply5 (s1 s2 s3 : String) (v4 : UInt32) (b5 : ByteArray)
    (maxBytes : Nat) (label : String)
    (hs1 : s1.toUTF8.size < UInt32.size) (hs2 : s2.toUTF8.size < UInt32.size)
    (hs3 : s3.toUTF8.size < UInt32.size) (hb5 : b5.size < UInt32.size)
    (hsize : (encodeString ByteArray.empty 1 s1 ++
      encodeString ByteArray.empty 2 s2 ++
      encodeString ByteArray.empty 3 s3 ++
      encodeUInt32 ByteArray.empty 4 v4 ++
      encodeBytes ByteArray.empty 5 b5).size ≤ maxBytes) :
    Strict.decodeStrict
      (encodeString ByteArray.empty 1 s1 ++
        encodeString ByteArray.empty 2 s2 ++
        encodeString ByteArray.empty 3 s3 ++
        encodeUInt32 ByteArray.empty 4 v4 ++
        encodeBytes ByteArray.empty 5 b5)
      #[.text, .text, .text, .uint32, .bytes] (· ≤ 4) (some maxBytes) label =
      .ok #[⟨1, .lengthDelimited, s1.toUTF8⟩,
            ⟨2, .lengthDelimited, s2.toUTF8⟩,
            ⟨3, .lengthDelimited, s3.toUTF8⟩,
            ⟨4, .varint, encodeVarint ByteArray.empty v4.toUInt64⟩,
            ⟨5, .lengthDelimited, b5⟩] := by
  let f1 := encodeString ByteArray.empty 1 s1
  let f2 := encodeString ByteArray.empty 2 s2
  let f3 := encodeString ByteArray.empty 3 s3
  let f4 := encodeUInt32 ByteArray.empty 4 v4
  let f5 := encodeBytes ByteArray.empty 5 b5
  let bytes := f1 ++ f2 ++ f3 ++ f4 ++ f5
  let spec : Array Strict.FieldKind := #[.text, .text, .text, .uint32, .bytes]
  have step1 := strictStep_string spec 0 rfl (by decide) s1 hs1
    ByteArray.empty (f2 ++ f3 ++ f4 ++ f5) (Array.replicate 5 false) rfl #[] label
  have step2 := strictStep_string spec 1 rfl (by decide) s2 hs2
    f1 (f3 ++ f4 ++ f5) #[true, false, false, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩] label
  have step3 := strictStep_string spec 2 rfl (by decide) s3 hs3
    (f1 ++ f2) (f4 ++ f5) #[true, true, false, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩] label
  have step4 := strictStep_uint32 spec 3 rfl (by decide) v4
    (f1 ++ f2 ++ f3) f5 #[true, true, true, false, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
      ⟨3, .lengthDelimited, s3.toUTF8⟩] label
  have step5 := strictStep_bytes spec 4 .bytes rfl b5 (.inl rfl) (by decide) hb5
    (f1 ++ f2 ++ f3 ++ f4) ByteArray.empty #[true, true, true, true, false] rfl
    #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
      ⟨3, .lengthDelimited, s3.toUTF8⟩,
      ⟨4, .varint, encodeVarint ByteArray.empty v4.toUInt64⟩] label
  have hb1 : bytes = ByteArray.empty ++ f1 ++ (f2 ++ f3 ++ f4 ++ f5) := by
    simp only [bytes, ByteArray.empty_append, ByteArray.append_assoc]
  have hb2 : bytes = f1 ++ f2 ++ (f3 ++ f4 ++ f5) := by
    simp only [bytes, ByteArray.append_assoc]
  have hb3 : bytes = (f1 ++ f2) ++ f3 ++ (f4 ++ f5) := by
    simp only [bytes, ByteArray.append_assoc]
  have hb4' : bytes = (f1 ++ f2 ++ f3) ++ f4 ++ f5 := by
    simp only [bytes, ByteArray.append_assoc]
  have hb5' : bytes = (f1 ++ f2 ++ f3 ++ f4) ++ f5 ++ ByteArray.empty := by
    simp only [bytes, ByteArray.append_empty, ByteArray.append_assoc]
  rw [← hb1] at step1; rw [show ByteArray.empty.size = 0 from rfl] at step1
  rw [← hb2] at step2; rw [← hb3] at step3
  rw [← hb4'] at step4; rw [← hb5'] at step5
  have hstep1' : strictStep bytes spec label (Array.replicate 5 false, #[], 0) =
      .ok (.yield (#[true, false, false, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩], f1.size)) := by
    rw [step1]; simp only [Nat.zero_add]; rfl
  have hstep2' : strictStep bytes spec label (#[true, false, false, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩], f1.size) =
      .ok (.yield (#[true, true, false, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩],
        (f1 ++ f2).size)) := by
    simpa [ByteArray.size_append] using step2
  have hstep3' : strictStep bytes spec label (#[true, true, false, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩],
      (f1 ++ f2).size) =
      .ok (.yield (#[true, true, true, false, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩],
        (f1 ++ f2 ++ f3).size)) := by
    simpa [ByteArray.size_append] using step3
  have hstep4' : strictStep bytes spec label (#[true, true, true, false, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
        ⟨3, .lengthDelimited, s3.toUTF8⟩],
      (f1 ++ f2 ++ f3).size) =
      .ok (.yield (#[true, true, true, true, false],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩,
          ⟨4, .varint, encodeVarint ByteArray.empty v4.toUInt64⟩],
        (f1 ++ f2 ++ f3 ++ f4).size)) := by
    simpa [ByteArray.size_append] using step4
  have hstep5' : strictStep bytes spec label (#[true, true, true, true, false],
      #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
        ⟨3, .lengthDelimited, s3.toUTF8⟩,
        ⟨4, .varint, encodeVarint ByteArray.empty v4.toUInt64⟩],
      (f1 ++ f2 ++ f3 ++ f4).size) =
      .ok (.yield (#[true, true, true, true, true],
        #[⟨1, .lengthDelimited, s1.toUTF8⟩, ⟨2, .lengthDelimited, s2.toUTF8⟩,
          ⟨3, .lengthDelimited, s3.toUTF8⟩,
          ⟨4, .varint, encodeVarint ByteArray.empty v4.toUInt64⟩,
          ⟨5, .lengthDelimited, b5⟩],
        bytes.size)) := by
    simpa [bytes, ByteArray.size_append] using step5
  rw [decodeStrict_false_eq bytes spec (· ≤ 4) maxBytes label hsize]
  have hspecsz : spec.size = 5 := rfl
  rw [hspecsz]
  simp only [forIn_range5, List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure,
    hstep1', hstep2', hstep3', hstep4', hstep5', beq_self_eq_true, ↓reduceIte]
  rfl

end Hydra.Transport.Proto.WireRoundtrip
