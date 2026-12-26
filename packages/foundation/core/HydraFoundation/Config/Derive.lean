module

public import Lean.Data.Json
public import Mathlib.Logic.Equiv.Defs
public meta import Lean.Elab.Deriving.Basic

/-! Compile-time deriving handlers (`StrictFromJson`, `HasTupleIso`), string/tag
enum bijection helper (`EnumBijection`), and decidable-proposition `Except`
refinement helpers (`decideExcept`, `refineExcept`).

`Lean.Json.parse` already rejects duplicate object keys in Lean 4.37.1, so
pairing `Lean.Json.parse` with `StrictFromJson.fromJsonStrict` rejects
duplicate keys, missing required fields, type mismatches, and unknown fields
while accumulating field and unknown-key diagnostics in a single pass. -/

@[expose] public section

namespace Hydra.Config

/-- Decide a proposition `p`, returning `PLift p` on success or `err` on failure. -/
def decideExcept {ε : Type u} (p : Prop) [Decidable p] (err : ε) : Except ε (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error err

/-- `decideExcept` succeeds iff the proposition holds. -/
theorem decideExcept_ok_iff {ε : Type u} {p : Prop} [Decidable p] {err : ε} {x : PLift p} :
    decideExcept p err = .ok x ↔ p := by
  unfold decideExcept
  by_cases h : p
  · simp [h]
  · simp [h]

/-- `decideExcept` fails iff the proposition is false and the error matches. -/
theorem decideExcept_error_iff {ε : Type u} {p : Prop} [Decidable p] {err e : ε} :
    decideExcept p err = .error e ↔ ¬p ∧ err = e := by
  unfold decideExcept
  by_cases h : p
  · simp [h]
  · simp [h]

/-- Refine `x : α` with a decidable predicate `p`, returning `{ a : α // p a }` or `err`. -/
def refineExcept {α : Type u} {ε : Type v} (p : α → Prop) [DecidablePred p]
    (x : α) (err : ε) : Except ε { a : α // p a } :=
  if h : p x then .ok ⟨x, h⟩ else .error err

/-- `refineExcept` succeeds with `y` iff `y.val = x` and `p x`. -/
theorem refineExcept_ok_iff {α : Type u} {ε : Type v} {p : α → Prop} [DecidablePred p]
    {x : α} {err : ε} {y : { a : α // p a }} :
    refineExcept p x err = .ok y ↔ y.val = x ∧ p x := by
  unfold refineExcept
  by_cases h : p x
  · simp only [h, ↓reduceDIte, Except.ok.injEq, and_true]
    exact ⟨fun hy => hy ▸ rfl, fun hy => Subtype.ext hy.symm⟩
  · simp [h]

/-- `refineExcept` fails with `e` iff `¬ p x` and `err = e`. -/
theorem refineExcept_error_iff {α : Type u} {ε : Type v} {p : α → Prop} [DecidablePred p]
    {x : α} {err e : ε} :
    refineExcept p x err = .error e ↔ ¬p x ∧ err = e := by
  unfold refineExcept
  by_cases h : p x
  · simp [h]
  · simp [h]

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

instance : StrictFromJson Bool := StrictFromJson.ofFromJson
instance : StrictFromJson Nat := StrictFromJson.ofFromJson
instance : StrictFromJson Int := StrictFromJson.ofFromJson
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
instance : StrictFromJson UInt64 := StrictFromJson.ofFromJson
instance : StrictFromJson System.FilePath := StrictFromJson.ofFromJson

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

/-- Parse raw JSON text (rejecting duplicate object keys) and run `StrictFromJson.fromJsonStrict`. -/
def parseStrict {α : Type u} [StrictFromJson α] (raw : String) :
    Except (Array String) α :=
  match Lean.Json.parse raw with
  | .error e => .error #[e]
  | .ok j => StrictFromJson.fromJsonStrict j

/-- Field-level decoding policy separating optional (`Option α`) from required fields
(so required `Lean.Json` fields still fail when omitted). -/
class StrictJsonField (α : Type) where
  /-- Decode field `k` from object `obj`. -/
  decodeAt : Std.TreeMap.Raw String Lean.Json compare → String → Except (Array String) α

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

scoped infixl:60 " <*>! " => apValidate

/-- Structural bijection between a record type `α` and a nested product representation `β`. -/
structure MessageIso (α β : Type) where
  /-- Project a record value into its nested product representation. -/
  toTuple : α → β
  /-- Reconstruct a record value from its nested product representation. -/
  ofTuple : β → α
  /-- Reconstructing after projecting recovers the original value. -/
  left_inv : ∀ x, ofTuple (toTuple x) = x
  /-- Projecting after reconstructing recovers the original tuple. -/
  right_inv : ∀ y, toTuple (ofTuple y) = y

/-- Convert a `MessageIso` to a Mathlib `Equiv`. -/
def MessageIso.toEquiv {α β : Type} (iso : MessageIso α β) : α ≃ β where
  toFun := iso.toTuple
  invFun := iso.ofTuple
  left_inv := iso.left_inv
  right_inv := iso.right_inv

/-- Typeclass witnessing a canonical nested-product isomorphism for a structure `α`. -/
class HasTupleIso (α : Type) where
  /-- Nested product type matching `α`'s field order. -/
  TupleRepr : Type
  /-- Proven bijection between `α` and `TupleRepr`. -/
  iso : MessageIso α TupleRepr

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

/-- Exact Mathlib equivalence between `α` and the subtype of valid tags. -/
def toEquiv {α τ : Type} (b : EnumBijection α τ) : α ≃ { t : τ // (b.ofTag t).isSome } where
  toFun a := ⟨b.toTag a, by simp [b.left_inv a]⟩
  invFun t := (b.ofTag t.val).get t.property
  left_inv a := by
    have h := b.left_inv a
    simp [h]
  right_inv t := by
    apply Subtype.ext
    dsimp only
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp t.property
    simpa [ha] using b.right_inv t.val a ha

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
/-- Deriving handler for `Hydra.Config.StrictFromJson` on single-constructor structures. -/
private def Hydra.Config.mkStrictFromJsonHandler (typeNames : Array Name) : CommandElabM Bool := do
  if h : typeNames.size = 1 then
    let declName := typeNames[0]
    let some (info, ctor) ← checkDerivableStructure "StrictFromJson" declName | return false
    let ctorName := ctor.name
    let allowedTerms : Array Term := info.fieldNames.map (Syntax.mkStrLit ·.toString)
    let objIdent := mkIdent `obj
    let mut appTerm : Term ← `(Except.ok $(mkIdent ctorName))
    for fn in info.fieldNames do
      appTerm ← `(apValidate $appTerm (decodeField $objIdent $(Syntax.mkStrLit fn.toString) _))
    elabCommand <| ← `(
      instance : StrictFromJson $(mkIdent declName) where
        fromJsonStrict j :=
          match j.getObj? with
          | .error e => .error #[e]
          | .ok $objIdent =>
            let unknownErrs := checkOnlyKeys $objIdent #[$allowedTerms,*]
            match ($appTerm) with
            | .ok val => if unknownErrs.isEmpty then .ok val else .error unknownErrs
            | .error fieldErrs => .error (fieldErrs ++ unknownErrs))
    return true
  else return false

initialize Lean.Elab.registerDerivingHandler ``Hydra.Config.StrictFromJson Hydra.Config.mkStrictFromJsonHandler

open Lean Elab Command Meta in
private partial def mkNestedProdType : List Term → MacroM Term
  | [] => `(Unit)
  | [t] => pure t
  | t :: ts => do `($t × $(← mkNestedProdType ts))

open Lean Elab Command Meta in
private partial def mkNestedProdVal : List Term → MacroM Term
  | [] => `(())
  | [v] => pure v
  | v :: vs => do `(($v, $(← mkNestedProdVal vs)))

open Lean Elab Command Meta in
private def mkTupleProj (root : Term) (idx total : Nat) : MacroM Term := do
  let mut cur := root
  for _ in [:idx] do cur ← `($(cur).2)
  if idx + 1 < total then cur ← `($(cur).1)
  return cur

open Lean Elab Command Meta Hydra.Config in
/-- Deriving handler for `Hydra.Config.HasTupleIso` on structures, proving both inverse laws. -/
private def Hydra.Config.mkHasTupleIsoHandler (typeNames : Array Name) : CommandElabM Bool := do
  if h : typeNames.size = 1 then
    let declName := typeNames[0]
    let some (info, ctor) ← checkDerivableStructure "HasTupleIso" declName | return false
    let ctorName := ctor.name
    let fieldNames := info.fieldNames.toList
    let fieldTypes ← liftTermElabM <| fieldNames.mapM fun fn => do
      let (_, _, retTy) ← forallMetaTelescope (← getConstInfo (declName ++ fn)).type
      PrettyPrinter.delab retTy
    let tupleTy ← liftMacroM <| mkNestedProdType fieldTypes
    let (xIdent, vIdent) := (mkIdent `x, mkIdent `v)
    let toVals ← fieldNames.mapM fun fn => liftMacroM `($(mkIdent (declName ++ fn)) $xIdent)
    let toTupleBody ← liftMacroM <| mkNestedProdVal toVals
    let n := fieldNames.length
    let ofArgs ← (List.range n).toArray.mapM fun i => liftMacroM <| mkTupleProj vIdent i n
    let rightInvTactic : TSyntax `Lean.Parser.Tactic.tacticSeq ←
      match n with
      | 0 => `(Lean.Parser.Tactic.tacticSeq| intro y; cases y; rfl)
      | 1 => `(Lean.Parser.Tactic.tacticSeq| intro y; rfl)
      | _ => `(Lean.Parser.Tactic.tacticSeq| intro y; simp only [Prod.eta])
    elabCommand <| ← `(
      instance : HasTupleIso $(mkIdent declName) where
        TupleRepr := $tupleTy
        iso := {
          toTuple   := fun $xIdent => $toTupleBody
          ofTuple   := fun $vIdent => $(Syntax.mkApp (mkIdent ctorName) ofArgs)
          left_inv  := by intro x; cases x; rfl
          right_inv := by $rightInvTactic
        })
    return true
  else return false

initialize Lean.Elab.registerDerivingHandler ``Hydra.Config.HasTupleIso Hydra.Config.mkHasTupleIsoHandler

end
