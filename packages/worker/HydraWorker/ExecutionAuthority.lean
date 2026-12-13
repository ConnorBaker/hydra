module

public import HydraWorker.Agent
public import HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Core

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

/-- Record a successful result even if the invocation supplied no trace.
An empty observed trace and a missing trace are distinct. -/
public abbrev NixRecorder (OperationId Claimant Descriptor : Type) :=
  Handle OperationId Claimant Descriptor → Store.Realization.Bundle →
    Option (Array Store.Realization.Activity) → IO Unit

/-- Use only the trace from this invocation. Recording is optional and
does not by itself enable diagnostic capture. Its I/O failures cannot
change the realized bundle or turn a failed command into a success. -/
public def NixSelection.runObserved
    (run : Option Store.Realization.Observer → IO Store.Realization.Bundle)
    (handle : Handle OperationId Claimant Descriptor)
    (observe : Option (NixObserver OperationId Claimant Descriptor))
    (retain : Option (NixRecorder OperationId Claimant Descriptor)) :
    IO Store.Realization.Bundle := do
  let (result, rows) ← match observe with
    | none => do pure (← run none, none)
    | some publish => do
      let seen ← IO.mkRef none
      let result ← run (some fun rows => seen.set (some rows))
      let rows ← seen.get
      if let some trace := rows then publish handle result trace
      pure (result, rows)
  if let some record := retain then discard (record handle result rows).toBaseIO
  return result

/-- Keep a separate observer for each invocation. -/
public def NixSelection.run (job : NixSelection) (nix : System.FilePath)
    (handle : Handle OperationId Claimant Descriptor)
    (observe : Option (NixObserver OperationId Claimant Descriptor))
    (retain : Option (NixRecorder OperationId Claimant Descriptor) := none) :
    IO Store.Realization.Bundle :=
  runObserved (fun observer => Hydra.Agent.realizeFrom nix job.origin job.target job.storeDir job.job job.output observer)
    handle observe retain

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
    (observe : Option (NixObserver OperationId Claimant Descriptor) := none)
    (retain : Option (NixRecorder OperationId Claimant Descriptor) := none) :
    IO (Worker OperationId Claimant Descriptor Store.Realization.Bundle Decision) := do
  let worker ← openWorker ledger (fun handle => do
    let selected ← resolve handle.dispatch.descriptor
    selected.run nix handle observe retain)
    attestQuiescence launches
  return { worker with attestQuiescence := fun handle succeeded =>
    if trustDirectSuccess && succeeded then pure true else attestQuiescence handle }

end Hydra.Agent.ExecutionAuthority
