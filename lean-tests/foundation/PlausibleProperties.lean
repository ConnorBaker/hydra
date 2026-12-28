import Plausible
import Lean.Data.Json
import HydraFoundation.Hex
import HydraFoundation.Distinct
import HydraFoundation.Config.Derive
import HydraFoundation.Cli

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

private instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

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

-- Skipping `<*` on a successful key check does not change the diagnostics.
example {α : Type} (obj : JsonObj) (keys : Array String) (fields : Validate String α) :
    checkClosed obj keys fields =
      (fields <* checkFields obj keys (fun key => s!"unknown field `{key}`")) := by
  unfold checkClosed
  cases checkFields obj keys (fun key => s!"unknown field `{key}`") <;> cases fields <;> rfl

-- Closed wire objects retain declaration-order errors before sorted unknown keys.
private structure WireInput where
  path : System.FilePath
  name : String
  flag : Bool := true
  deriving BEq, ClosedFromJson

private def wire := parseJson (α := WireInput)

#guard wire r#"{"path":"db","name":"n"}"# == .ok ⟨"db", "n", true⟩
#guard wire r#"{"flag":false,"path":"db","name":"n"}"# == .ok ⟨"db", "n", false⟩
#guard wire r#"{"flag":null,"z":0,"path":"","a":null}"# == .error
  ("field `path`: expected non-empty NUL-free file path; missing required field `name`; " ++
   "field `flag`: Bool expected; unknown field `a`; unknown field `z`")
#guard wire r#"{"path":"a\u0000b","name":"n"}"# == .error
  "field `path`: expected non-empty NUL-free file path"
#guard wire r#"{"path":"db","name":"n","name":"m"}"# == .error "offset 30: duplicate object key \"name\""
#guard wire "{" == .error "offset 1: unexpected end of input"

-- Never reduce a domain type to String and bypass its checks.
def DomainName := String
private instance : Lean.FromJson DomainName where
  fromJson? _ := .error "domain check required"

structure DomainWire where
  name : DomainName

/-- error: cannot derive ClosedFromJson for `DomainWire`: unsupported field `name` of type DomainName -/
#guard_msgs in
deriving instance ClosedFromJson for DomainWire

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

  checkProp "array_lookup_first_for_any_probe_count"
    (∀ (xs : Array Nat) (k : Nat),
      let bucket := fun x : Nat => x % 7
      [0, 1, 16, 17, xs.size].all fun count =>
        (xs.lookupByKey bucket count).get k == xs.find? (fun x => bucket x == k))

  -- A prefix hit wins after forcing the suffix, even with a duplicate on
  -- each side of the sparse boundary. Cover a suffix hit and a miss too.
  let rows := (Array.range 96).push 1
  let index := rows.lookupByKey (· % 87) 17
  unless index.get 80 == some 80 && index.get 1 == some 1 && (index.get 90).isNone do
    throw (IO.userError "sparse lookup lost first occurrence")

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

  -- HydraFoundation.Config port, host:port, strict fields, and Hydra.Cli
  checkProp "parsePort_canonical_iff_valid_range"
    (∀ n : Nat,
      (Hydra.Config.parsePort (toString n)).isOk == (0 < n && n < UInt16.size))

  let require (cond : Bool) (msg : String) : IO Unit :=
    unless cond do throw (IO.userError s!"FAIL: {msg}")
  let requireErr {α : Type} (r : Except String α) (msg : String) : IO Unit :=
    match r with
    | .ok _ => throw (IO.userError s!"FAIL (expected error): {msg}")
    | .error _ => pure ()

  for badPort in ["0", "65536", "0080", "01", "+80", "-1", "abc", ""] do
    requireErr (Hydra.Config.parsePort badPort) s!"parsePort {repr badPort}"
  for (raw, expectedHost, expectedPort) in
      [("127.0.0.1:8080", "127.0.0.1", (8080 : UInt16)),
       ("example.com:443", "example.com", (443 : UInt16)),
       ("[::1]:8080", "::1", (8080 : UInt16)),
       ("[2001:db8::1]:1", "2001:db8::1", (1 : UInt16))] do
    require (Hydra.Config.parseHostPort raw == .ok (expectedHost, expectedPort))
      s!"parseHostPort accepted valid {repr raw}"
  for badHp in [
      "[localhost]:8080", "[::1]]:8080", "[[::1]:8080", "foo[bar]:8080",
      "foo]bar:8080", "::1:8080", ":8080", "127.0.0.1:", "127.0.0.1:0080",
      "host\x00:8080", "host\n:8080", "host\x7f:8080",
      s!"host{Char.ofNat 133}:8080", s!"host{Char.ofNat 159}:8080"] do
    requireErr (Hydra.Config.parseHostPort badHp) s!"parseHostPort {repr badHp}"

  let allowed := #["a", "b"]
  let withNull := Lean.Json.mkObj [("a", .null), ("b", Lean.toJson (1 : Nat))]
  require (Hydra.Config.decodeObj withNull (Hydra.Config.checkFields · allowed (allowNull := true))).isOk
    "checkFields allowNull := true"
  requireErr (Hydra.Config.decodeObj withNull (Hydra.Config.checkFields · allowed (allowNull := false)))
    "checkFields allowNull := false"
  requireErr (Hydra.Config.decodeObj withNull (fun o => Hydra.Config.onlyFieldsJson (.obj o) #["a"]))
    "onlyFieldsJson rejects unknown key"
  requireErr (Hydra.Config.decodeStrictObj (.arr #[]) allowed (fun _ => .ok ()))
    "decodeStrictObj rejects non-object"
  require (Hydra.Config.decodeStrictObj (Lean.Json.mkObj [("a", Lean.toJson (1 : Nat))]) allowed
      (fun _ => .ok ()) == .ok ())
    "decodeStrictObj accepts allowed object"

  let pid ← IO.Process.getPID
  let now ← IO.monoMsNow
  let tmpDir : System.FilePath := s!".lake/tmp/plausible-cli-test-{pid}-{now}"
  IO.FS.createDirAll tmpDir
  let cfgPath := tmpDir / "config.json"
  try
    IO.FS.writeFile cfgPath "{\"a\": 1}"
    let parsed ← Hydra.Cli.readStrictJsonObject cfgPath allowed
    require (parsed == Lean.Json.mkObj [("a", Lean.toJson (1 : Nat))]) "readStrictJsonObject valid"
    IO.FS.writeFile cfgPath "[]"
    match ← (Hydra.Cli.readStrictJsonObject cfgPath allowed).toBaseIO with
    | .error _ => pure ()
    | .ok _ => throw (IO.userError "FAIL: readStrictJsonObject should reject non-object")
    IO.FS.writeFile cfgPath "{\"extra\": 1}"
    match ← (Hydra.Cli.readStrictJsonObject cfgPath allowed).toBaseIO with
    | .error _ => pure ()
    | .ok _ => throw (IO.userError "FAIL: readStrictJsonObject should reject unknown key")
  finally
    try IO.FS.removeFile cfgPath catch _ => pure ()
    try IO.FS.removeDir tmpDir catch _ => pure ()
  IO.println "PASS: config_host_port_strict_fields_and_cli"
