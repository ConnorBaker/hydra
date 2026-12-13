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

/-- Observe diagnostics only on the same direct call as a successful
selected bundle. This callback has no say in completion or settlement. -/
public abbrev NixObserver (OperationId Claimant Descriptor : Type) :=
  Handle OperationId Claimant Descriptor → Store.Realization.Bundle →
    Array Store.Realization.Activity → BaseIO Unit

/-- Keep a separate observer for each invocation. No capture leaves the
worker's original result unchanged. -/
public def NixSelection.run (job : NixSelection) (nix : System.FilePath)
    (handle : Handle OperationId Claimant Descriptor)
    (observe : Option (NixObserver OperationId Claimant Descriptor)) :
    IO Store.Realization.Bundle := do
  let run := fun observer => Hydra.Agent.realizeFrom nix job.origin job.target job.storeDir job.job job.output
    observer
  let some publish := observe | return ← run none
  let seen ← IO.mkRef none
  let result ← run (some fun rows => seen.set (some rows))
  if let some rows ← seen.get then publish handle result rows
  return result

/-- Run typed external Nix realization in one live worker scope. Whole-attempt
quiescence is supplied independently of the checked realization bundle.
Only a deployment that guarantees successful return joins all physical
work may explicitly enable direct success as its attestation. -/
public def openNix (ledger : ReservedStore OperationId Claimant Descriptor Decision Read)
    (nix : System.FilePath)
    (resolve : Descriptor → IO NixSelection)
    (attestQuiescence : Handle OperationId Claimant Descriptor → IO Bool)
    (launches : Option (Recovery.Journal OperationId Claimant Descriptor) := none)
    (trustDirectSuccess := false)
    (observe : Option (NixObserver OperationId Claimant Descriptor) := none) :
    IO (Worker OperationId Claimant Descriptor Store.Realization.Bundle Decision) := do
  let worker ← openWorker ledger (fun handle => do
    let selected ← resolve handle.dispatch.descriptor
    selected.run nix handle observe)
    attestQuiescence launches
  return { worker with attestQuiescence := fun handle succeeded =>
    if trustDirectSuccess && succeeded then pure true else attestQuiescence handle }

end Hydra.Agent.ExecutionAuthority
