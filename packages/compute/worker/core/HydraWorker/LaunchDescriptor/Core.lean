module

public import HydraWorker.Control
public import Lean.Data.Json
import HydraFoundation.Config

/-! A versioned launch description binds a profile alias to the selected
derivation and output before the worker is allowed to consume its grant. -/

namespace Hydra.Agent.LaunchDescriptor

open Lean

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

/-- Decode the canonical versioned representation. Legacy untagged profiles,
malformed descriptors, and unknown tagged versions are refused. -/
public def decode (value : String) : Except String Expected := do
  if !value.startsWith family then
    throw "named realization requires an exact launch descriptor"
  unless value.startsWith versionOne && value.utf8ByteSize ≤ 8192 do
    throw "unsupported or oversized worker launch descriptor"
  Hydra.Config.decodeCanonical
    (fun raw => (Json.parse (raw.drop versionOne.length).toString).bind fromJson?)
    (fun expected => (encode expected).toOption.getD "")
    value "noncanonical worker launch descriptor"

/-- Verify that worker-reported realization evidence satisfies this expected launch descriptor. -/
@[expose] public def Expected.acceptsEvidence (expected : Expected)
    (evidence : Hydra.Agent.Control.Evidence) : Bool :=
  evidence.derivationPath == expected.derivationPath &&
    evidence.outputName == expected.outputName &&
    expected.outputPath.all (· == evidence.outputPath)

end Hydra.Agent.LaunchDescriptor
