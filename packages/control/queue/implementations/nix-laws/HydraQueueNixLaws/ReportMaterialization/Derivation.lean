module

public import HydraQueueLaws.Registry.PositiveDiscovery
public import HydraNixApi.DerivationEvidence

namespace Hydra.Controller.PositiveDiscovery

open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)
open ReportMaterialization (State)

variable {Source Id Key Provenance : Type}
variable {state : State Source Id Key Provenance} {attempt : Attempt} {binding : Source}
variable {ordinal : Nat} {name : List String}

/-- Project the requested output from the same immutable job. When the caller
supplies a graph from its provisioned store, the checker attaches the specific
entry and the exact output declaration. -/
public def Citation.observeDerivation (citation : Citation state attempt binding ordinal name)
    (storeDir : System.FilePath) (output : String) (document : DerivationJson.Document) :
    Except String (Σ selected : DerivationEvidence.Request storeDir citation.job output,
      DerivationEvidence.Observation selected document) := do
  let selected ← DerivationEvidence.request storeDir citation.job output
  return ⟨selected, ← DerivationEvidence.observe selected document⟩

end Hydra.Controller.PositiveDiscovery
