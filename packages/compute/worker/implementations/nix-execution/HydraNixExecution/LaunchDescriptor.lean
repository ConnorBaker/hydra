module

public import HydraNixExecution.ExecutionAuthority
public import HydraWorker.LaunchDescriptor.Core

/-! Compare a retained dispatch with the Nix selection offered by its profile. -/

namespace Hydra.Agent.LaunchDescriptor

open Hydra.Agent.ExecutionAuthority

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

end Hydra.Agent.LaunchDescriptor
