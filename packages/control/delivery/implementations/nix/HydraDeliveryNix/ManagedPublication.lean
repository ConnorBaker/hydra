module

public import HydraDelivery.ManagedPublication
public import HydraDeliveryNix.RetainedPublication.Nix

namespace Hydra.Controller.ManagedPublication

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Completion.ManagedRetention

/-- Prepare and retain a verified publication in a dedicated Nix registry
namespace. Give this exact namespace to its corresponding reclaimer. -/
public def nixPreparation (registry : Store.Retention.Registry) (namespaceId : UInt64)
    (observation : IO String) :
    Preparation (Dispatch UInt64 Claimant Descriptor) Store.PublicationEvidence.Receipt
      ByteArray Store.Retention.Retained where
  lookup key dispatch :=
    registry.lookupReference (RetainedPublication.nixKey namespaceId key dispatch.operation)
  reserve key dispatch publication := do
    let handle ← registry.reserve (RetainedPublication.nixKey namespaceId key dispatch.operation) publication
    return handle.reference
  retain key dispatch reference := do
    let handle ← IO.ofExcept (checkOwner namespaceId ⟨key, dispatch.operation⟩ reference)
    match ← registry.resumeReference handle.val.reference (← observation) with
    | .retained _ => return true
    | .missing | .pending | .released => return false
  observe key dispatch reference := do
    let handle ← IO.ofExcept (checkOwner namespaceId ⟨key, dispatch.operation⟩ reference)
    match ← registry.observe handle.val (← observation) with
    | .retained receipt => return some receipt
    | .missing | .pending | .released => return none

/-- Run one synchronous consumer under the exact publication's use lock.
Use the same trusted staging authority and namespace as the producer. Give
each independent use its own ID. Retrying an ID can repeat the action.

The caller remains responsible for ending the durable hold after all use
stops, including after an error or lost reply. The shared lock covers only
the callback and requires cooperating releasers and stable lock files. -/
public def withNixUse (authority : Authority UInt64 Claimant Descriptor ByteArray)
    (registry : Store.Retention.Registry) (namespaceId : UInt64) (owner : Owner UInt64)
    (reference : ByteArray) (id : HoldId) (tag : String)
    (action : Store.Retention.Retained → IO Unit) : IO Unit := do
  let handle ← IO.ofExcept (checkOwner namespaceId owner reference)
  let .terminal (.succeeded accepted) ← authority.completion.read owner.key
    | throw (IO.userError "missing successful completion for Nix use")
  unless accepted = reference do
    throw (IO.userError "Nix use differs from the accepted reference")
  let .held ← authority.acquire reference id
    | throw (IO.userError "Nix use is not held")
  let .retained current ← registry.observeReference reference tag
    | throw (IO.userError "Nix use requires active retention")
  registry.withUse handle.val.key current (action current)

/-- Provision physical release for a dedicated Nix registry namespace. Check
that the confirmed authority owner is the exact physical binding's owner
before releasing the opaque reference. -/
public def nixReleaser (release : Store.Retention.ReleaseAuthority) (namespaceId : UInt64) :
    Releaser UInt64 ByteArray where
  release owner reference := do
    let handle ← IO.ofExcept (checkOwner namespaceId owner reference)
    unless ← release.release handle.val do
      throw (IO.userError "Nix release reference is missing from its authority")

end Hydra.Controller.ManagedPublication
