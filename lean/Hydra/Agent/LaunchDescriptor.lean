module

public import Hydra.Agent.ExecutionAuthority
import Lean.Data.Json

/-! A versioned launch description binds a profile alias to the selected
derivation and output before the worker is allowed to consume its grant. -/

namespace Hydra.Agent.LaunchDescriptor

open Lean Hydra.Agent.ExecutionAuthority

private def family := "hydra-realization:"
private def versionOne := family ++ "1:"

/-- Legacy profile aliases leave the versioned descriptor namespace reserved. -/
public def validProfile (value : String) : Bool :=
  !value.trimAscii.isEmpty && value.utf8ByteSize ≤ 256 && !value.startsWith family

/-- The exact realization the profile is expected to select. Store selectors
and a known output path are compared when they are part of the grant. -/
public structure Expected where
  /-- The alias used to find the worker's configured realization. -/
  profile : String
  /-- The exact derivation admitted by the controller. -/
  derivationPath : String
  /-- The selected output name in that derivation. -/
  outputName : String
  /-- The expected output path when the selection already supplies one. -/
  outputPath : Option String := none
  /-- The logical Nix store directory required by the request, when specified. -/
  storeDir : Option String := none
  /-- The exact origin store selector when the dispatch restricts staging. -/
  originStore : Option String := none
  /-- The exact target store selector when the dispatch restricts realization. -/
  targetStore : Option String := none
  deriving FromJson, ToJson

/-- Both forms of a dispatch descriptor. New native Web grants carry an
exact selection. Existing non-Web clients can still send a profile alias. -/
public inductive Descriptor where
  | legacy (profile : String)
  | exact (expected : Expected)

private def Expected.valid (expected : Expected) : Bool :=
  validProfile expected.profile && !expected.derivationPath.isEmpty && !expected.outputName.isEmpty &&
    [expected.outputPath, expected.storeDir, expected.originStore, expected.targetStore].all
      (·.all (fun value => !value.trimAscii.isEmpty))

/-- Encode the exact versioned descriptor retained by the grant authority. -/
public def encode (expected : Expected) : Except String String := do
  let encoded := versionOne ++ (toJson expected).compress
  unless expected.valid && encoded.utf8ByteSize ≤ 8192 do
    throw "invalid or oversized exact worker launch descriptor"
  return encoded

/-- Decode the canonical versioned representation, or a legacy untagged
profile. Malformed descriptors and unknown tagged versions are refused. -/
public def decode (value : String) : Except String Descriptor := do
  if !value.startsWith family then
    unless validProfile value do throw "invalid legacy worker profile"
    return .legacy value
  unless value.startsWith versionOne && value.utf8ByteSize ≤ 8192 do
    throw "unsupported or oversized worker launch descriptor"
  let expected : Expected ← (Json.parse (value.drop versionOne.length).toString).bind fromJson?
  unless (← encode expected) == value do throw "noncanonical worker launch descriptor"
  return .exact expected

private def Expected.matches (expected : Expected) (selection : NixSelection) : Bool :=
  expected.derivationPath == selection.job.drvPath && expected.outputName == selection.output &&
    expected.storeDir.all (· == selection.storeDir.toString) &&
    expected.originStore.all (· == selection.origin.store) &&
    expected.targetStore.all (· == selection.target.store) &&
    expected.outputPath.all (fun path =>
      (selection.job.outputs.find? (·.1 == expected.outputName)).bind Prod.snd == some path)

/-- Resolve the immutable label and reject a mismatched profile before
allowing any binding or launch claim. -/
public def resolve (lookup : String → Option NixSelection) (value : String) : Option NixSelection := do
  match (decode value).toOption with
  | some (.legacy profile) => lookup profile
  | some (.exact expected) => (lookup expected.profile).filter expected.matches
  | none => none

/-- An exact descriptor can select only the configured realization at its
bound alias and only when every specified part of the request agrees. -/
public theorem resolve_exact {lookup : String → Option NixSelection} {value : String}
    {expected : Expected} {selection : NixSelection}
    (decoded : decode value = .ok (.exact expected)) (accepted : resolve lookup value = some selection) :
    lookup expected.profile = some selection ∧
      expected.derivationPath = selection.job.drvPath ∧ expected.outputName = selection.output ∧
      (∀ path, expected.storeDir = some path → path = selection.storeDir.toString) ∧
      (∀ store, expected.originStore = some store → store = selection.origin.store) ∧
      (∀ store, expected.targetStore = some store → store = selection.target.store) ∧
      (∀ path, expected.outputPath = some path →
        (selection.job.outputs.find? (·.1 == expected.outputName)).bind Prod.snd = some path) := by
  have filtered : (lookup expected.profile).filter expected.matches = some selection := by
    simpa only [resolve, decoded, Except.toOption] using accepted
  obtain ⟨found, agrees⟩ := Option.filter_eq_some_iff.mp filtered
  simp only [Expected.matches, Bool.and_eq_true, Option.all_eq_true, beq_iff_eq, and_assoc] at agrees
  exact ⟨found, agrees⟩

end Hydra.Agent.LaunchDescriptor
