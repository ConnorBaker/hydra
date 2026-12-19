module

public import HydraQueueNixLaws.ReportMaterialization.Derivation
public import HydraNix.Direct

namespace Hydra.Controller.PositiveDiscovery

open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)
open ReportMaterialization (State)

variable {Source Id Key Provenance : Type}
variable {state : State Source Id Key Provenance} {attempt : Attempt} {binding : Source}
variable {ordinal : Nat} {name : List String}

/-- Query the provisioned origin using the exact reported derivation and
selected output. The caller supplies the origin bound to this journal. -/
public def Citation.queryDerivation (citation : Citation state attempt binding ordinal name)
    (nix : System.FilePath) (origin : Hydra.Store.Nix.Client) (storeDir : System.FilePath)
    (output : String) : IO (Σ selected : DerivationEvidence.Request storeDir citation.job output,
      Agent.ObservedDerivation origin selected) := do
  let selected ← IO.ofExcept
    ((DerivationEvidence.request storeDir citation.job output).mapError IO.userError)
  return ⟨selected, ← Agent.observeDerivation nix origin selected⟩

end Hydra.Controller.PositiveDiscovery
