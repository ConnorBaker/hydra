module

public import Hydra.Agent.Direct
public import Hydra.Store.DerivationReplica
import all Hydra.Agent.Direct

/-! A worker can also stage the admitted derivation from a provisioned
replica before running the same selected build at its own store. -/

namespace Hydra.Agent

open Hydra.Evaluator Hydra.Store

/-- Stage the pre-observed derivation through provisioned candidates, then
realize the selected output using only the worker store. The worker must keep
the verified closure available between receipt and build. Transfer failures
are returned with their candidate observations. Build failures propagate to
the caller that owns the attempt. -/
public def realizeFromReplicas (nix : System.FilePath)
    {storeDir : System.FilePath} {job : Iets.Job} {output : String}
    (selected : DerivationEvidence.Request storeDir job output)
    (origin : DerivationReplica.Origin selected) (sources : Array DerivationReplica.Endpoint)
    (worker : DerivationReplica.Endpoint) :
    IO (Except (Array DerivationReplica.Failure)
      (DerivationReplica.Receipt origin × Array DerivationReplica.Failure × Realization.Bundle)) := do
  match ← DerivationReplica.stage origin nix sources worker with
  | .error failures => return .error failures
  | .ok (receipt, failures) =>
    let bundle ← buildSelected nix worker.client worker.client selected
    return .ok (receipt, failures, bundle)

end Hydra.Agent
