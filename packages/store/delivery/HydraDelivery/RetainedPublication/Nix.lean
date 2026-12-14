module

public import HydraDelivery.RetainedPublication
public import HydraStore.Retention

namespace Hydra.Controller.RetainedPublication

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)

/-- Exact Nix binding name for a dispatch in a configured authority namespace. -/
public def nixKey (authority : UInt64) (key : Key) (operation : UInt64) : String :=
  s!"publication-{authority}-{key.request}-{key.generation}-{operation}"

/-- Retain the verified receiving closure in a colocated Nix registry. A
verified transfer supplies its destination receipt here. The completion
store must bind each operation identifier to one immutable dispatch for the
generation. Deployments allocate a distinct, persistent authority namespace
for each such store sharing the registry and keep it stable during recovery.
The observation action supplies an identifier for each live verification.
The registry's release authority must be withheld while this completion can
resolve or promises retention. -/
public def nixRetention (registry : Store.Retention.Registry) (authority : UInt64)
    (observation : IO String) :
    Retention (Dispatch UInt64 Claimant Descriptor) Store.PublicationEvidence.Receipt
      ByteArray Store.Retention.Retained where
  prepared key dispatch := do
    let some reference ← registry.lookupReference (nixKey authority key dispatch.operation)
      | return none
    let _ ← registry.resumeReference reference (← observation)
    return some reference
  prepare key dispatch publication := do
    let retained ← registry.ensure (nixKey authority key dispatch.operation) publication
    return retained.handle.reference
  observe reference := do
    match ← registry.observeReference reference (← observation) with
    | .retained receipt => return some receipt
    | .missing | .pending | .released => return none

end Hydra.Controller.RetainedPublication
