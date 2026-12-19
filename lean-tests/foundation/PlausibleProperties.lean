import Plausible
import Lean.Data.Json
import HydraFoundation.Hex
import HydraFoundation.Distinct
import HydraFoundation.Config

/-! Randomized `Plausible` property checks for `HydraFoundation` core primitives:
hex encoding/decoding, linear-time distinctness/deduplication, and error-accumulating
`Validate` applicative sequencing. -/

open Hydra.Config

private instance : Repr ByteArray where
  reprPrec bs n := reprPrec bs.toList n

private instance : Plausible.Arbitrary ByteArray where
  arbitrary := do
    let len ← Plausible.Gen.choose Nat 0 (← Plausible.Gen.getSize) (Nat.zero_le _)
    let mut out := ByteArray.emptyWithCapacity len
    for _ in [:len] do
      let b ← Plausible.Gen.choose Nat 0 255 (Nat.zero_le _)
      out := out.push (UInt8.ofNat b)
    return out

private instance : Plausible.Shrinkable ByteArray where
  shrink bs := (Plausible.Shrinkable.shrink bs.toList).map fun xs => ByteArray.mk xs.toArray

private instance {ε α : Type} [Repr ε] [Repr α] : Repr (Except ε α) where
  reprPrec
    | .ok a, n => Repr.addAppParen ("Except.ok " ++ reprArg a) n
    | .error e, n => Repr.addAppParen ("Except.error " ++ reprArg e) n

private instance {ε α : Type} [Plausible.Arbitrary ε] [Plausible.Arbitrary α] :
    Plausible.Arbitrary (Except ε α) where
  arbitrary := do
    if ← Plausible.Gen.chooseAny Bool then
      return .ok (← Plausible.Arbitrary.arbitrary)
    else
      return .error (← Plausible.Arbitrary.arbitrary)

private instance {ε α : Type} [Plausible.Shrinkable ε] [Plausible.Shrinkable α] :
    Plausible.Shrinkable (Except ε α) where
  shrink
    | .ok a => (Plausible.Shrinkable.shrink a).map .ok
    | .error e => (Plausible.Shrinkable.shrink e).map .error

private def expectedNBranches (branches : List (Except String Nat)) :
    Validate String (Array Nat) :=
  let errors := branches.filterMap fun
    | .error err => some err
    | .ok _ => none
  if errors.isEmpty then
    .ok (branches.filterMap fun
      | .ok val => some val
      | .error _ => none).toArray
  else
    .error errors.toArray

open Plausible.Decorations in
private def checkProp (name : String) (p : Prop)
    (cfg : Plausible.Configuration := { numInst := 200, quiet := true })
    (p' : DecorationsOf p := by mk_decorations)
    [Plausible.Testable p'] : IO Unit := do
  match ← Plausible.Testable.checkIO p' cfg with
  | .success _ => IO.println s!"PASS: {name}"
  | .gaveUp n =>
    throw (IO.userError s!"FAIL (gave up after {n} discarded samples): {name}")
  | .failure _ xs n =>
    throw (IO.userError
      s!"FAIL: {name}{Plausible.Testable.formatFailure "Found a counter-example!" xs n}")

public def main : IO Unit := do
  -- HydraFoundation.Hex
  checkProp "hex_roundtrip"
    (∀ bytes : ByteArray, Hydra.Hex.decode (Hydra.Hex.encode bytes) == some bytes)

  checkProp "hex_encode_lowercase_length"
    (∀ bytes : ByteArray,
      let encoded := Hydra.Hex.encode bytes
      encoded.length == 2 * bytes.size &&
      encoded.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

  checkProp "hex_injective_pairs"
    (∀ a b : ByteArray, (!(Hydra.Hex.encode a == Hydra.Hex.encode b) || (a == b)) = true)

  checkProp "hex_injective_single_byte_diff"
    (∀ (prefixBytes suffixBytes : ByteArray) (b1 b2 : UInt8),
      ((b1 == b2) ||
        (Hydra.Hex.encode (prefixBytes ++ ByteArray.mk #[b1] ++ suffixBytes) !=
         Hydra.Hex.encode (prefixBytes ++ ByteArray.mk #[b2] ++ suffixBytes))) = true)

  checkProp "hex_rejects_odd_length"
    (∀ bytes : ByteArray, Hydra.Hex.decode (Hydra.Hex.encode bytes ++ "a") == none)

  -- HydraFoundation.Distinct
  checkProp "list_allDistinct_iff_nodup_nat"
    (∀ xs : List Nat, xs.allDistinct == decide xs.Nodup)

  checkProp "list_allDistinct_iff_nodup_string"
    (∀ xs : List String, xs.allDistinct == decide xs.Nodup)

  checkProp "array_allDistinct_iff_nodup_uint8"
    (∀ xs : Array UInt8, xs.allDistinct == decide xs.toList.Nodup)

  checkProp "list_distinct_eq_eraseDups_nat"
    (∀ xs : List Nat, xs.distinct == xs.eraseDups)

  checkProp "list_distinct_eq_eraseDups_string"
    (∀ xs : List String, xs.distinct == xs.eraseDups)

  checkProp "array_distinct_toList_eq_eraseDups"
    (∀ xs : Array Nat, xs.distinct.toList == xs.toList.eraseDups)

  checkProp "list_distinct_produces_allDistinct"
    (∀ xs : List Nat, xs.distinct.allDistinct == true)

  checkProp "list_allDistinctBy_mod_iff_nodup_map"
    (∀ xs : List Nat, xs.allDistinctBy (· % 7) == decide (xs.map (· % 7)).Nodup)

  -- HydraFoundation.Config.Validate
  checkProp "validate_seq_accumulates_pair"
    (∀ e1 e2 : Array String,
      ((Validate.error e1 : Validate String (Nat → Nat)) <*> Validate.error e2) ==
        Validate.error (e1 ++ e2))

  checkProp "validate_n_branches_seq_accumulates_all_errors_in_order"
    (∀ branches : List (Except String Nat),
      (branches.foldl
        (fun acc br => Array.push <$> acc <*> Validate.ofExcept br)
        (pure #[] : Validate String (Array Nat))) == expectedNBranches branches)

  checkProp "validate_all_accumulates_all_errors_in_order"
    (∀ branches : List (Except String Nat),
      Validate.all (branches.toArray.map Validate.ofExcept) == expectedNBranches branches)

  checkProp "fieldD_absent_uses_default"
    (∀ d : Bool,
      ((match Hydra.Config.decodeObj (Lean.Json.mkObj []) (fun fields =>
          Hydra.Config.fieldD fields "flag" d) with
        | .ok v => v == d
        | .error _ => false) == true))

  checkProp "fieldD_rejects_null_bool"
    (∀ d : Bool,
      (!(Hydra.Config.decodeObj (Lean.Json.mkObj [("flag", Lean.Json.null)]) (fun fields =>
        Hydra.Config.fieldD fields "flag" d)).isOk) == true)
