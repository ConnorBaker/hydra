module

public import Hydra.Agent
public import Hydra.Agent.ExecutionAuthority.Core
import all Hydra.Agent.ExecutionAuthority.Core

/-! Direct Nix realization for the worker execution interface. -/

namespace Hydra.Agent.ExecutionAuthority

open Hydra.Completion

variable {OperationId Claimant Descriptor Decision Read : Type}

/-- The selected executable work for one Nix realization. The controller
supplies this selection from the immutable dispatch descriptor. -/
public structure NixSelection where
  /-- The selected origin store. -/
  origin : Store.Nix.Client
  /-- The selected build store. -/
  target : Store.Nix.Client
  /-- The store directory shared by origin and target. -/
  storeDir : System.FilePath
  /-- The admitted evaluation report for this output. -/
  job : Evaluator.Iets.Job
  /-- The requested named output. -/
  output : String

/-- Run typed external Nix realization in one live worker scope. Whole-attempt
quiescence is supplied independently of the checked realization bundle.
Only a deployment that guarantees successful return joins all physical
work may explicitly enable direct success as its attestation. -/
public def openNix (ledger : ReservedStore OperationId Claimant Descriptor Decision Read)
    (nix : System.FilePath)
    (resolve : Descriptor → IO NixSelection)
    (attestQuiescence : Handle OperationId Claimant Descriptor → IO Bool)
    (launches : Option (Recovery.Journal OperationId Claimant Descriptor) := none)
    (trustDirectSuccess := false) :
    IO (Worker OperationId Claimant Descriptor Store.Realization.Bundle Decision) := do
  let worker ← openWorker ledger (fun handle => do
    let selected ← resolve handle.dispatch.descriptor
    Hydra.Agent.realizeFrom nix selected.origin selected.target selected.storeDir selected.job selected.output)
    attestQuiescence launches
  return { worker with attestQuiescence := fun handle succeeded =>
    if trustDirectSuccess && succeeded then pure true else attestQuiescence handle }

end Hydra.Agent.ExecutionAuthority
