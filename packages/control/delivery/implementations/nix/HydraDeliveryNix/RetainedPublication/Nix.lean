module

public import HydraDelivery.RetainedPublication
public import HydraDeliveryNix.ManagedPublication
public import HydraStore.Retention

namespace Hydra.Controller.RetainedPublication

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
    Retention UInt64 Claimant Descriptor Store.PublicationEvidence.Receipt
      ByteArray Store.Retention.Retained :=
  let prep := ManagedPublication.nixPreparation registry authority observation
  { prepared := fun handle => (do
      let reference ← OptionT.mk (prep.lookup handle)
      discard <| prep.retain handle reference
      return reference : OptionT IO ByteArray).run
    prepare := fun handle publication => do
      let reference ← prep.reserve handle publication
      unless ← prep.retain handle reference do
        throw (IO.userError "retained publication reference is unavailable")
      return reference
    observe := fun reference => do
      match ← registry.observeReference reference (← observation) with
      | .retained receipt => return some receipt
      | .missing | .pending | .released => return none }

end Hydra.Controller.RetainedPublication
