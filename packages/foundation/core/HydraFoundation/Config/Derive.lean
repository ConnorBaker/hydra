module

public import HydraFoundation.Config
public meta import Lean.Elab.Deriving.Basic

/-! Compile-time deriving handlers (`StrictFromJson`, `JsonEnum`), string/tag
enum bijection helper (`EnumBijection`), and order-preserving `UInt64 ↔ Int64`
bit-flip conversion (`UInt64.toOrderedInt64` / `UInt64.ofOrderedInt64`).

`Lean.Json.parse` already rejects duplicate object keys in Lean 4.37.1, so
pairing `Lean.Json.parse` with `StrictFromJson.fromJsonStrict` rejects
duplicate keys, missing required fields, type mismatches, and unknown fields
while accumulating field and unknown-key diagnostics in a single pass. -/

@[expose] public section

namespace Hydra.Config

/-- Error-accumulating strict JSON decoder that rejects unknown and missing object fields. -/
class StrictFromJson (α : Type u) where
  /-- Decode a `Lean.Json` value strictly, collecting all diagnostics. -/
  fromJsonStrict : Lean.Json → Except (Array String) α

/-- Lift a leaf `Lean.FromJson` instance into `StrictFromJson` (for scalars or external leaf types). -/
@[instance_reducible]
def StrictFromJson.ofFromJson {α : Type u} [Lean.FromJson α] : StrictFromJson α where
  fromJsonStrict j :=
    match Lean.FromJson.fromJson? (α := α) j with
    | .ok a => .ok a
    | .error e => .error #[e]

def strictJsonInt (j : Lean.Json) : Except (Array String) Int :=
  match j with
  | .num jn =>
    if jn.exponent == 0 then .ok jn.mantissa
    else .error #[s!"expected integer JSON number without exponent, got {j.compress}"]
  | _ => .error #[s!"expected integer JSON number, got {j.compress}"]

instance : StrictFromJson Bool := StrictFromJson.ofFromJson
instance : StrictFromJson Int := ⟨strictJsonInt⟩
instance : StrictFromJson Nat where
  fromJsonStrict j := do
    let i ← strictJsonInt j
    if 0 ≤ i then .ok i.toNat
    else .error #[s!"expected non-negative integer JSON number, got {j.compress}"]
instance : StrictFromJson Float := StrictFromJson.ofFromJson
instance : StrictFromJson String := StrictFromJson.ofFromJson
instance : StrictFromJson Lean.Json := ⟨fun j => .ok j⟩
instance : StrictFromJson UInt16 where
  fromJsonStrict j := do
    let n ← StrictFromJson.fromJsonStrict (α := Nat) j
    if n < UInt16.size then .ok (UInt16.ofNat n)
    else .error #[s!"value {n} out of range for UInt16"]
instance : StrictFromJson UInt32 where
  fromJsonStrict j := do
    let n ← StrictFromJson.fromJsonStrict (α := Nat) j
    if n < UInt32.size then .ok (UInt32.ofNat n)
    else .error #[s!"value {n} out of range for UInt32"]
instance : StrictFromJson UInt64 where
  fromJsonStrict j :=
    match j with
    | .str s =>
      if !s.isEmpty && (s == "0" || !s.startsWith "0") && s.all Char.isDigit then
        match s.toNat? with
        | some n =>
          if n < UInt64.size then .ok (UInt64.ofNat n)
          else .error #[s!"value {n} out of range for UInt64"]
        | none => .error #[s!"invalid UInt64 string `{s}`"]
      else .error #[s!"expected canonical decimal UInt64 string, got `{s}`"]
    | _ => .error #[s!"expected canonical decimal UInt64 string, got {j.compress}"]
instance : StrictFromJson System.FilePath where
  fromJsonStrict j := do
    let s ← StrictFromJson.fromJsonStrict (α := String) j
    if s.isEmpty || s.contains '\x00' then
      .error #["expected non-empty NUL-free file path"]
    else .ok ⟨s⟩
instance : StrictFromJson Hydra.Hex.HexBytes := StrictFromJson.ofFromJson
instance {n : Nat} : StrictFromJson (Hydra.Hex.HexDigest n) where
  fromJsonStrict j := do
    let s ← StrictFromJson.fromJsonStrict (α := String) j
    if h : Hydra.Hex.isLowerHex (2 * n) s = true then
      .ok ⟨s, h⟩
    else
      .error #[s!"expected {2 * n} lowercase hex characters"]

/-- Order-preserving bijection `UInt64 → Int64` (sign-bit flip `xor 2^63`) for
signed-integer SQLite `INTEGER` primary keys without ASCII `TEXT` sorting bugs. -/
def _root_.UInt64.toOrderedInt64 (x : UInt64) : Int64 :=
  Int64.ofBitVec (x.toBitVec ^^^ (0x8000000000000000 : BitVec 64))

/-- Inverse of `UInt64.toOrderedInt64`. -/
def _root_.UInt64.ofOrderedInt64 (y : Int64) : UInt64 :=
  UInt64.ofBitVec (y.toBitVec ^^^ (0x8000000000000000 : BitVec 64))

theorem _root_.UInt64.ofOrderedInt64_toOrderedInt64 (x : UInt64) :
    UInt64.ofOrderedInt64 (UInt64.toOrderedInt64 x) = x := by
  simp [UInt64.ofOrderedInt64, UInt64.toOrderedInt64, BitVec.xor_assoc]

theorem _root_.UInt64.toOrderedInt64_ofOrderedInt64 (y : Int64) :
    UInt64.toOrderedInt64 (UInt64.ofOrderedInt64 y) = y := by
  simp [UInt64.ofOrderedInt64, UInt64.toOrderedInt64, BitVec.xor_assoc]

private theorem xor_signBit_toInt (b : BitVec 64) :
    (b ^^^ (0x8000000000000000 : BitVec 64)).toInt = (b.toNat : Int) - 9223372036854775808 := by
  have hlt : (b ^^^ (0x8000000000000000 : BitVec 64)).toNat =
      if b.toNat < 2 ^ 63 then b.toNat + 2 ^ 63 else b.toNat - 2 ^ 63 := by
    have hb : b.toNat < 2 ^ 64 := b.isLt
    change b.toNat ^^^ 2 ^ 63 = _
    have hbit : ∀ k m : Nat, m < 2 ^ 63 → (m + 2 ^ 63).testBit k = (m.testBit k ^^ decide (63 = k)) := by
      intro k m hm
      by_cases hk : k < 63
      · have hne : 63 ≠ k := by omega
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hfac : 2 ^ 63 = 2 ^ k * 2 ^ (63 - k) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hdiv : (m + 2 ^ 63) / 2 ^ k = m / 2 ^ k + 2 ^ (63 - k) := by
          rw [hfac, Nat.add_mul_div_left m _ hpos]
        have heven : 2 ^ (63 - k) % 2 = 0 := by
          have hs : 63 - k = (63 - k - 1) + 1 := by omega
          rw [hs, Nat.pow_succ]; omega
        have hmod : (m / 2 ^ k + 2 ^ (63 - k)) % 2 = (m / 2 ^ k) % 2 := by omega
        simp [hne, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hmod]
      · by_cases heq : k = 63
        · subst heq
          have hlt0 : m / 2 ^ 63 = 0 := Nat.div_eq_of_lt hm
          have hsum : (m + 2 ^ 63) / 2 ^ 63 = 1 := by
            have h1 : (m + 2 ^ 63) / 2 ^ 63 = (m + 2 ^ 63 * 1) / 2 ^ 63 := by simp
            rw [h1, Nat.add_mul_div_left m 1 (Nat.two_pow_pos 63), hlt0]
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hlt0, hsum]
        · have hne : 63 ≠ k := by omega
          have hpow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          have hlt1 : m < 2 ^ k := by omega
          have hlt2 : m + 2 ^ 63 < 2 ^ k := by omega
          simp [hne, Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
    split <;> rename_i h
    · apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_xor, Nat.testBit_two_pow, hbit k b.toNat h]
    · apply Nat.eq_of_testBit_eq; intro k
      have hm : b.toNat - 2 ^ 63 < 2 ^ 63 := by omega
      have hnb : b.toNat.testBit k = ((b.toNat - 2 ^ 63).testBit k ^^ decide (63 = k)) := by
        have hstep := hbit k (b.toNat - 2 ^ 63) hm
        rwa [Nat.sub_add_cancel (by omega : 2 ^ 63 ≤ b.toNat)] at hstep
      rw [Nat.testBit_xor, Nat.testBit_two_pow, hnb]
      cases (b.toNat - 2 ^ 63).testBit k <;> cases decide (63 = k) <;> rfl
  rw [BitVec.toInt_eq_toNat_cond, hlt]
  have hb := b.isLt
  split <;> split <;> omega

theorem _root_.UInt64.lt_iff_toOrderedInt64_lt (a b : UInt64) :
    a < b ↔ a.toOrderedInt64 < b.toOrderedInt64 := by
  change a.toBitVec < b.toBitVec ↔
    (a.toBitVec ^^^ (0x8000000000000000 : BitVec 64)).slt
      (b.toBitVec ^^^ (0x8000000000000000 : BitVec 64))
  rw [BitVec.lt_def, BitVec.slt_iff_toInt_lt, xor_signBit_toInt, xor_signBit_toInt]
  omega

theorem _root_.UInt64.le_iff_toOrderedInt64_le (a b : UInt64) :
    a ≤ b ↔ a.toOrderedInt64 ≤ b.toOrderedInt64 := by
  change a.toBitVec ≤ b.toBitVec ↔
    (a.toBitVec ^^^ (0x8000000000000000 : BitVec 64)).sle
      (b.toBitVec ^^^ (0x8000000000000000 : BitVec 64))
  rw [BitVec.le_def, BitVec.sle_iff_toInt_le, xor_signBit_toInt, xor_signBit_toInt]
  omega

instance {α : Type u} [StrictFromJson α] : StrictFromJson (Option α) where
  fromJsonStrict
    | .null => .ok none
    | j => StrictFromJson.fromJsonStrict j |>.map some

instance {α : Type u} [StrictFromJson α] : StrictFromJson (Array α) where
  fromJsonStrict j :=
    match j.getArr? with
    | .error e => .error #[e]
    | .ok arr => Id.run do
      let mut out : Array α := Array.mkEmpty arr.size
      let mut errs : Array String := #[]
      for i in [:arr.size] do
        match StrictFromJson.fromJsonStrict (α := α) arr[i]! with
        | .ok v => out := out.push v
        | .error es => errs := errs ++ es.map (s!"[{i}]: {·}")
      if errs.isEmpty then .ok out else .error errs

instance {α : Type u} [StrictFromJson α] : StrictFromJson (List α) where
  fromJsonStrict j := StrictFromJson.fromJsonStrict (α := Array α) j |>.map Array.toList

/-- Field-level JSON encoding policy matching `StrictJsonField`:
- `Option (Option α)`: `none` omits the key, `some none` emits `null`, `some (some v)` emits `v`.
  *(Note: for `Option (Option Lean.Json)`, `some (some .null)` encodes to `null` and decodes as `some none`.)*
- `Option α`: `none` omits the key, `some v` emits `v`.
- Required `α`: always emits `(k, toJson v)`. -/
class StrictJsonFieldEnc (α : Type) where
  /-- Append zero or one encoded `(key, value)` pair for field `k`. -/
  encodeAt : List (String × Lean.Json) → String → α → List (String × Lean.Json)

instance (priority := high + 10) {α : Type} [Lean.ToJson α] :
    StrictJsonFieldEnc (Option (Option α)) where
  encodeAt acc k
    | none => acc
    | some none => (k, .null) :: acc
    | some (some v) => (k, Lean.toJson v) :: acc

instance (priority := high) {α : Type} [Lean.ToJson α] :
    StrictJsonFieldEnc (Option α) where
  encodeAt acc k
    | none => acc
    | some v => (k, Lean.toJson v) :: acc

instance (priority := default) {α : Type} [Lean.ToJson α] :
    StrictJsonFieldEnc α where
  encodeAt acc k v := (k, Lean.toJson v) :: acc

/-- Deriving marker for `Lean.ToJson` matching `StrictFromJson` optional-key omission. -/
class StrictToJson (α : Type) where
  /-- Encode `α` to `Lean.Json`, omitting absent `Option` fields. -/
  toJsonStrict : α → Lean.Json

/-- Typeclass storing a `SchemaObj` decoder for a structure, used by `deriving SchemaFromJson`. -/
class HasSchemaObj (α : Type) where
  /-- Strict unknown-key-rejecting `SchemaObj` decoder for `α`. -/
  schemaObj : SchemaObj α

/-- Deriving marker emitting `Lean.FromJson` via `Hydra.Config.decodeObj` (allows unknown keys). -/
class ConfigFromJson (α : Type) where

/-- Deriving marker emitting `HasSchemaObj` and `Lean.FromJson` via `SchemaObj.decode`
(rejects unknown keys and preserves `FromJson`-based field decoding and structure defaults). -/
class SchemaFromJson (α : Type) where

/-- Decode a tri-state `Option (Option α)` field preserving absent (`default`),
explicit `null` (`some none`), and value (`some (some v)`). -/
def optOptFieldD {α : Type} [Lean.FromJson α] (obj : JsonObj) (key : String)
    (default : Option (Option α)) : Validate String (Option (Option α)) :=
  match obj.get? key with
  | none => .ok default
  | some .null => .ok (some none)
  | some raw =>
    ((Validate.ofExcept (Lean.fromJson? (α := α) raw)).map (fun v => some (some v))).mapErrors
      fun err => s!"{key}: {err}"

/-- Parse raw JSON text (rejecting duplicate object keys) and run `StrictFromJson.fromJsonStrict`. -/
def parseStrict {α : Type u} [StrictFromJson α] (raw : String) :
    Except (Array String) α :=
  match Lean.Json.parse raw with
  | .error e => .error #[e]
  | .ok j => StrictFromJson.fromJsonStrict j

/-- Field-level decoding policy separating optional (`Option α`) from required fields
(so required `Lean.Json` fields still fail when omitted, and `Option (Option α)`
distinguishes absent keys from explicit `null`). -/
class StrictJsonField (α : Type) where
  /-- Decode field `k` from object `obj`. -/
  decodeAt : Std.TreeMap.Raw String Lean.Json compare → String → Except (Array String) α

instance (priority := high + 10) {α : Type} [StrictFromJson α] :
    StrictJsonField (Option (Option α)) where
  decodeAt obj k :=
    match obj.get? k with
    | none => .ok none
    | some .null => .ok (some none)
    | some v =>
      match StrictFromJson.fromJsonStrict (α := Option α) v with
      | .ok a => .ok (some a)
      | .error es => .error (es.map (s!"field `{k}`: {·}"))

instance (priority := high) {α : Type} [StrictFromJson α] : StrictJsonField (Option α) where
  decodeAt obj k :=
    match obj.get? k with
    | none => .ok none
    | some .null => .ok none
    | some v =>
      match StrictFromJson.fromJsonStrict (α := α) v with
      | .ok a => .ok (some a)
      | .error es => .error (es.map (s!"field `{k}`: {·}"))

instance (priority := default) {α : Type} [StrictFromJson α] : StrictJsonField α where
  decodeAt obj k :=
    match obj.get? k with
    | none => .error #[s!"missing required field `{k}`"]
    | some v =>
      match StrictFromJson.fromJsonStrict (α := α) v with
      | .ok a => .ok a
      | .error es => .error (es.map (s!"field `{k}`: {·}"))

/-- Decode a single JSON object field strictly, recursing into nested `StrictFromJson` values. -/
def decodeField (obj : Std.TreeMap.Raw String Lean.Json compare) (k : String)
    (α : Type) [StrictJsonField α] : Except (Array String) α :=
  StrictJsonField.decodeAt obj k

/-- Decode a JSON object field strictly when present, or use `default` when the key is absent. -/
def decodeFieldWithDefault (obj : Std.TreeMap.Raw String Lean.Json compare) (k : String)
    {α : Type} [StrictJsonField α] (default : α) : Except (Array String) α :=
  if obj.contains k then StrictJsonField.decodeAt obj k else .ok default

/-- Collect diagnostics for every key in `obj` not listed in `allowed`. -/
def checkOnlyKeys (obj : Std.TreeMap.Raw String Lean.Json compare) (allowed : Array String) :
    Array String :=
  obj.foldl (init := #[]) fun errs k _ =>
    if allowed.contains k then errs else errs.push s!"unknown field `{k}`"

/-- Error-accumulating applicative apply for `Except (Array String)`. -/
def apValidate {α β : Type} (ef : Except (Array String) (α → β))
    (ea : Except (Array String) α) : Except (Array String) β :=
  match ef, ea with
  | .ok f, .ok a => .ok (f a)
  | .error e1, .ok _ => .error e1
  | .ok _, .error e2 => .error e2
  | .error e1, .error e2 => .error (e1 ++ e2)

/-- Partial bijection between an enum type `α` and canonical tags `τ` (typically `String`).
Induces an `Equiv` between `α` and the valid-tag subtype `{ t : τ // (ofTag t).isSome }`. -/
structure EnumBijection (α : Type) (τ : Type := String) where
  /-- Encode an enum value to its canonical tag. -/
  toTag : α → τ
  /-- Decode a canonical tag back to an enum value. -/
  ofTag : τ → Option α
  /-- Decoding an encoded tag recovers the original value. -/
  left_inv : ∀ a, ofTag (toTag a) = some a
  /-- Any tag accepted by `ofTag` is the canonical encoding of its decoded value. -/
  right_inv : ∀ t a, ofTag t = some a → toTag a = t

namespace EnumBijection

/-- `toTag` is injective. -/
theorem toTag_injective {α τ : Type} (b : EnumBijection α τ) : Function.Injective b.toTag := by
  intro x y hxy
  have hx := b.left_inv x
  rw [hxy, b.left_inv y] at hx
  exact Option.some.inj hx.symm

/-- `ofTag t = some a` iff `b.toTag a = t`. -/
theorem ofTag_eq_some_iff {α τ : Type} (b : EnumBijection α τ) {t : τ} {a : α} :
    b.ofTag t = some a ↔ b.toTag a = t :=
  ⟨b.right_inv t a, fun h => h ▸ b.left_inv a⟩

/-- Encode an enum value to JSON via its tag representation. -/
def toJson {α τ : Type} [Lean.ToJson τ] (b : EnumBijection α τ) (a : α) : Lean.Json :=
  Lean.toJson (b.toTag a)

/-- Decode an enum value from JSON via its tag representation. -/
def fromJson? {α τ : Type} [Lean.FromJson τ] [ToString τ]
    (b : EnumBijection α τ) (label : String) (j : Lean.Json) : Except String α := do
  let tag ← Lean.fromJson? (α := τ) j
  match b.ofTag tag with
  | some a => .ok a
  | none => .error s!"invalid {label} `{tag}`"

/-- Build a `StrictFromJson` instance from an `EnumBijection`. -/
@[instance_reducible]
def strictFromJson {α τ : Type} [Lean.FromJson τ] [ToString τ]
    (b : EnumBijection α τ) (label : String) : StrictFromJson α where
  fromJsonStrict j :=
    match b.fromJson? label j with
    | .ok a => .ok a
    | .error e => .error #[e]

end EnumBijection

/-- Canonical string-tag bijection class for nullary enum inductives. -/
class JsonEnum (α : Type) where
  /-- Proven bijection between `α` and canonical lowercase/kebab-case JSON tags. -/
  bijection : EnumBijection α String

/-- Canonical string-tag bijection class for camelCase nullary enum inductives. -/
class JsonEnumCamel (α : Type) extends JsonEnum α

end Hydra.Config

meta section

open Lean Elab Command Meta Hydra.Config in
/-- Validate that `declName` is a monomorphic, non-`extends`, non-dependent, non-`Prop` structure
with accessible projections. -/
private def checkDerivableStructure (handler : String) (declName : Name) :
    CommandElabM (Option (StructureInfo × ConstructorVal)) := do
  let env ← getEnv
  let some info := getStructureInfo? env declName | return none
  let indInfo ← getConstInfoInduct declName
  if indInfo.numParams != 0 then
    throwError "cannot derive {handler} for parameterized structure `{declName}`"
  if info.fieldNames.any (fun fn => (isSubobjectField? env declName fn).isSome) then
    throwError "cannot derive {handler} for `extends` structure `{declName}` (flatten or derive manually)"
  let ctor := getStructureCtor env declName
  liftTermElabM do
    forallTelescopeReducing ctor.type fun xs _ => do
      for i in [:xs.size] do
        let ty ← inferType xs[i]!
        if ← isProp ty then
          throwError "cannot derive {handler} for structure `{declName}` with `Prop` field `{info.fieldNames[i]!}`"
        for j in [:i] do
          if ty.containsFVar xs[j]!.fvarId! then
            throwError "cannot derive {handler} for structure `{declName}` with dependent field `{info.fieldNames[i]!}`"
  for fn in info.fieldNames do
    if !env.contains (declName ++ fn) then
      throwError "cannot derive {handler} for structure `{declName}` with inaccessible/private field `{fn}`"
  return some (info, ctor)

open Lean Elab Command Meta Hydra.Config in
/-- Unwrap `id` inserted by structure field default elaboration to avoid
Lean 4.37.1 ExplicitBoxing IR panic on `id "literal"` and keep defaults exposed. -/
private def getFieldDefaultTerm? (env : Environment) (declName fn : Name) :
    CommandElabM (Option (Term × Bool)) := do
  let some defaultFn := getDefaultFnForField? env declName fn | return none
  let ci ← getConstInfo defaultFn
  if ci.type.getNumHeadForalls != 0 then
    throwError "cannot derive JSON decoder for structure `{declName}` with dependent default value for field `{fn}`"
  liftTermElabM do
    let raw := match ci.value? with
      | some val =>
        match val.getAppFn, val.getAppArgs with
        | .const ``id _, #[_, inner] => inner
        | _, _ => val
      | none => mkConst defaultFn
    let isNone := raw.getAppFn.isConstOf ``Option.none
    let term ← PrettyPrinter.delab raw
    return some (term, isNone)

open Lean Elab Command Meta Hydra.Config in
/-- Deriving handler for `Hydra.Config.StrictFromJson` on single-constructor structures.
Emits both `StrictFromJson` and `Lean.FromJson` delegating to it. -/
private def Hydra.Config.mkStrictFromJsonHandler (typeNames : Array Name) : CommandElabM Bool := do
  if typeNames.isEmpty then return false
  let env ← getEnv
  for declName in typeNames do
    let some (info, ctor) ← checkDerivableStructure "StrictFromJson" declName | return false
    let ctorName := ctor.name
    let allowedTerms : Array Term := info.fieldNames.map (Syntax.mkStrLit ·.toString)
    let objIdent := mkIdent `obj
    let mut appTerm : Term ← `(Except.ok $(mkIdent ctorName))
    for fn in info.fieldNames do
      let fieldDecode ← match ← getFieldDefaultTerm? env declName fn with
        | some (defaultTerm, _) =>
          `(decodeFieldWithDefault $objIdent $(Syntax.mkStrLit fn.toString) $defaultTerm)
        | none =>
          `(decodeField $objIdent $(Syntax.mkStrLit fn.toString) _)
      appTerm ← `(apValidate $appTerm $fieldDecode)
    let tyId := mkIdent declName
    elabCommand <| ← `(
      instance : StrictFromJson $tyId where
        fromJsonStrict j :=
          match j.getObj? with
          | .error e => .error #[e]
          | .ok $objIdent =>
            let unknownErrs := checkOnlyKeys $objIdent #[$allowedTerms,*]
            match ($appTerm) with
            | .ok val => if unknownErrs.isEmpty then .ok val else .error unknownErrs
            | .error fieldErrs => .error (fieldErrs ++ unknownErrs))
    elabCommand <| ← `(
      instance : Lean.FromJson $tyId where
        fromJson? j := (StrictFromJson.fromJsonStrict (α := $tyId) j).mapError
          (fun errs => String.intercalate "; " errs.toList))
  return true

initialize Lean.Elab.registerDerivingHandler ``Hydra.Config.StrictFromJson Hydra.Config.mkStrictFromJsonHandler

open Lean Elab Command Meta Hydra.Config in
/-- Shared deriving handler for `ConfigFromJson` (`strict := false`, `decodeObj`) and
`SchemaFromJson` (`strict := true`, `HasSchemaObj` + `SchemaObj.decode`). Uses `Lean.FromJson`
for field values so `UInt64`, `System.FilePath`, defaults, and `null` semantics match hand-written
`Hydra.Config` decoders identically. -/
private def Hydra.Config.mkObjFromJsonHandler (handlerName : String) (strict : Bool)
    (typeNames : Array Name) : CommandElabM Bool := do
  if typeNames.isEmpty then return false
  let env ← getEnv
  for declName in typeNames do
    let some (info, ctor) ← checkDerivableStructure handlerName declName | return false
    let objIdent := mkIdent `obj
    let mut fieldTerms : Array Term := #[]
    for fn in info.fieldNames do
      let keyLit := Syntax.mkStrLit fn.toString
      let (isOpt, isOptOpt) ← liftTermElabM do
        let (_, _, retTy) ← forallMetaTelescope (← getConstInfo (declName ++ fn)).type
        let ty ← whnf retTy
        if ty.isAppOfArity ``Option 1 then
          let inner ← whnf ty.appArg!
          return (true, inner.isAppOfArity ``Option 1)
        else
          return (false, false)
      let default? ← getFieldDefaultTerm? env declName fn
      let term ←
        if isOptOpt then
          let d ← match default? with
            | some (t, _) => pure t
            | none => `(none)
          if strict then `(⟨#[$keyLit], fun obj => Hydra.Config.optOptFieldD obj $keyLit $d⟩)
          else `(Hydra.Config.optOptFieldD $objIdent $keyLit $d)
        else if isOpt then
          match default? with
          | some (t, false) =>
            if strict then `(Hydra.Config.SchemaObj.fieldD $keyLit $t)
            else `(Hydra.Config.fieldD $objIdent $keyLit $t)
          | _ =>
            if strict then `(Hydra.Config.SchemaObj.optField $keyLit)
            else `(Hydra.Config.optField $objIdent $keyLit)
        else
          match default? with
          | some (t, _) =>
            if strict then `(Hydra.Config.SchemaObj.fieldD $keyLit $t)
            else `(Hydra.Config.fieldD $objIdent $keyLit $t)
          | none =>
            if strict then `(Hydra.Config.SchemaObj.field $keyLit)
            else `(Hydra.Config.field $objIdent $keyLit)
      fieldTerms := fieldTerms.push term
    let mut appTerm : Term ←
      if h : 0 < fieldTerms.size then
        `($(mkIdent ctor.name) <$> $(fieldTerms[0]))
      else
        `(pure $(mkIdent ctor.name))
    for i in [1:fieldTerms.size] do
      appTerm ← `($appTerm <*> $(fieldTerms[i]!))
    let tyId := mkIdent declName
    if strict then
      elabCommand <| ← `(
        instance : HasSchemaObj $tyId where
          schemaObj := $appTerm)
      elabCommand <| ← `(
        instance : Lean.FromJson $tyId where
          fromJson? json := (HasSchemaObj.schemaObj (α := $tyId)).decode json)
    else
      elabCommand <| ← `(
        instance : Lean.FromJson $tyId where
          fromJson? json := Hydra.Config.decodeObj json fun $objIdent => $appTerm)
  return true

open Lean Elab Command Meta Hydra.Config in
private def Hydra.Config.mkConfigFromJsonHandler (typeNames : Array Name) : CommandElabM Bool :=
  Hydra.Config.mkObjFromJsonHandler "ConfigFromJson" false typeNames

open Lean Elab Command Meta Hydra.Config in
private def Hydra.Config.mkSchemaFromJsonHandler (typeNames : Array Name) : CommandElabM Bool :=
  Hydra.Config.mkObjFromJsonHandler "SchemaFromJson" true typeNames

initialize Lean.Elab.registerDerivingHandler ``Hydra.Config.ConfigFromJson Hydra.Config.mkConfigFromJsonHandler
initialize Lean.Elab.registerDerivingHandler ``Hydra.Config.SchemaFromJson Hydra.Config.mkSchemaFromJsonHandler

open Lean Elab Command Meta Hydra.Config in
/-- Deriving handler for `Hydra.Config.StrictToJson`: emits `Lean.ToJson` using
`StrictJsonFieldEnc` (omitting `none` for `Option α` and preserving `Option (Option α)`),
plus `StrictToJson` delegating to it. -/
private def Hydra.Config.mkStrictToJsonHandler (typeNames : Array Name) : CommandElabM Bool := do
  if typeNames.isEmpty then return false
  for declName in typeNames do
    let some (info, _) ← checkDerivableStructure "StrictToJson" declName | return false
    let xIdent := mkIdent `x
    let mut accTerm : Term ← `(([] : List (String × Lean.Json)))
    for fn in info.fieldNames do
      let projTerm ← `($(mkIdent (declName ++ fn)) $xIdent)
      accTerm ← `(StrictJsonFieldEnc.encodeAt $accTerm $(Syntax.mkStrLit fn.toString) $projTerm)
    let tyId := mkIdent declName
    elabCommand <| ← `(
      instance : Lean.ToJson $tyId where
        toJson := fun $xIdent => Lean.Json.mkObj ($accTerm).reverse)
    elabCommand <| ← `(
      instance : StrictToJson $tyId where
        toJsonStrict := fun $xIdent => Lean.toJson $xIdent)
  return true

initialize Lean.Elab.registerDerivingHandler ``Hydra.Config.StrictToJson Hydra.Config.mkStrictToJsonHandler

open Lean Elab Command Meta Hydra.Config in
/-- Convert a camelCase, acronym, or snake_case constructor name to separated lowercase
(e.g. `sep = '-'` gives kebab-case, `sep = '_'` gives snake_case). -/
private def toSeparatedLower (sep : Char) (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  for i in [:cs.size] do
    let c := cs[i]!
    if c == '_' || c == '-' then
      if !out.isEmpty && !out.endsWith sep.toString then
        out := out.push sep
    else if c.isUpper then
      if i > 0 then
        let prev := cs[i - 1]!
        let nextIsLower :=
          match cs[i + 1]? with
          | some n => n.isLower
          | none => false
        if prev != '_' && prev != '-' && (prev.isLower || prev.isDigit || (prev.isUpper && nextIsLower)) then
          if !out.isEmpty && !out.endsWith sep.toString then
            out := out.push sep
      out := out.push c.toLower
    else
      out := out.push c
  return out

open Lean Elab Command Meta Hydra.Config in
private def toKebabCase (s : String) : String := toSeparatedLower '-' s

open Lean Elab Command Meta Hydra.Config in
/-- Lowercase only the leading character (no acronym normalization; intended for standard camelCase/PascalCase constructors). -/
private def toCamelCase (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toLower :: cs)

open Lean Elab Command Meta Hydra.Config in
/-- Deriving handler for nullary enum inductives parameterized by tag conversion `tagOf`.
Emits `JsonEnum`, `Lean.ToJson`, `Lean.FromJson`, and `StrictFromJson` with proved round-trips. -/
private def Hydra.Config.mkJsonEnumHandlerWith (handlerName : String) (tagOf : String → String)
    (extraClass? : Option Name := none) (typeNames : Array Name) : CommandElabM Bool := do
  if typeNames.isEmpty then return false
  for declName in typeNames do
    let indInfo ← getConstInfoInduct declName
    if indInfo.numParams != 0 || indInfo.numIndices != 0 then
      throwError "cannot derive {handlerName} for parameterized/indexed inductive `{declName}`"
    if indInfo.ctors.isEmpty then
      throwError "cannot derive {handlerName} for empty inductive `{declName}`"
    let mut tags : Array (Name × String) := #[]
    for ctor in indInfo.ctors do
      let cinfo ← getConstInfoCtor ctor
      if cinfo.numFields != 0 then
        throwError "cannot derive {handlerName} for `{declName}`: constructor `{ctor}` has fields"
      let tag := tagOf ctor.getString!
      if tags.any (·.2 == tag) then
        throwError "cannot derive {handlerName} for `{declName}`: duplicate tag `{tag}`"
      tags := tags.push (ctor, tag)
    let toAlts ← tags.mapM fun (ctor, tag) =>
      `(Lean.Parser.Term.matchAltExpr| | .$(mkIdent (.mkSimple ctor.getString!)) => $(Syntax.mkStrLit tag))
    let ofAlts ← tags.mapM fun (ctor, tag) =>
      `(Lean.Parser.Term.matchAltExpr| | $(Syntax.mkStrLit tag) => some .$(mkIdent (.mkSimple ctor.getString!)))
    let fallbackAlt ← `(Lean.Parser.Term.matchAltExpr| | _ => none)
    let allOfAlts := ofAlts.push fallbackAlt
    let tyId := mkIdent declName
    let label := Syntax.mkStrLit declName.getString!
    elabCommand <| ← `(
      instance : JsonEnum $tyId where
        bijection := {
          toTag := fun x => match x with $toAlts:matchAlt*
          ofTag := fun s => match s with $allOfAlts:matchAlt*
          left_inv := by intro a; cases a <;> rfl
          right_inv := by
            intro t a ha
            split at ha <;> cases ha <;> rfl
        })
    if let some extraCls := extraClass? then
      elabCommand <| ← `(
        instance : $(mkIdent extraCls) $tyId where
          bijection := (JsonEnum.bijection (α := $tyId)))
    elabCommand <| ← `(
      instance : Lean.ToJson $tyId where
        toJson a := (JsonEnum.bijection (α := $tyId)).toJson a)
    elabCommand <| ← `(
      instance : Lean.FromJson $tyId where
        fromJson? j := (JsonEnum.bijection (α := $tyId)).fromJson? $label j)
    elabCommand <| ← `(
      instance : StrictFromJson $tyId :=
        (JsonEnum.bijection (α := $tyId)).strictFromJson $label)
  return true

open Lean Elab Command Meta Hydra.Config in
private def Hydra.Config.mkJsonEnumKebabHandler (typeNames : Array Name) : CommandElabM Bool :=
  Hydra.Config.mkJsonEnumHandlerWith "JsonEnum" toKebabCase none typeNames

open Lean Elab Command Meta Hydra.Config in
private def Hydra.Config.mkJsonEnumCamelHandler (typeNames : Array Name) : CommandElabM Bool :=
  Hydra.Config.mkJsonEnumHandlerWith "JsonEnumCamel" toCamelCase (some ``Hydra.Config.JsonEnumCamel) typeNames

initialize Lean.Elab.registerDerivingHandler ``Hydra.Config.JsonEnum Hydra.Config.mkJsonEnumKebabHandler
initialize Lean.Elab.registerDerivingHandler ``Hydra.Config.JsonEnumCamel Hydra.Config.mkJsonEnumCamelHandler

end
