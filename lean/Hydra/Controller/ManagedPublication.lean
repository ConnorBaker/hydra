module

public import Hydra.Completion.ManagedRetention
public import Hydra.Controller.RetainedPublication

/-!
A managed publication records its immutable reference before any pin can be
installed. Its completion authority registers that exact preparation before
the backend retains it. The same authority can later reclaim its retention
once the dispatch and all admitted consumers are finished.
-/

namespace Hydra.Controller.ManagedPublication

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Completion.ManagedRetention

/-- An immutable reference may be prepared and recovered independently of
the effect that establishes live retention. -/
public structure Preparation (Work Publication Reference Current : Type) where
  /-- Recover the same immutable reference after a lost preparation reply. -/
  lookup : Key → Work → IO (Option Reference)
  /-- Record the exact binding without installing its retention. -/
  reserve : Key → Work → Publication → IO Reference
  /-- Install or recover retention for a registered reference. -/
  retain : Reference → IO Bool
  /-- Observe current retained evidence. -/
  observe : Reference → IO (Option Current)

/-- The guarded history can resolve only the open, staged reference owned
by this exact dispatch. If staging or retention is uncertain, the runner
withholds resolution and the next attempt retries the immutable reference.
Every possible physical pin already has an authority record. -/
public def run (authority : Authority OperationId Claimant Descriptor Reference)
    (preparation : Preparation (Dispatch OperationId Claimant Descriptor) Publication Reference Current)
    (key : Key) (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Publication)) :=
  let activate := fun key dispatch reference => do
    let .staged ← authority.stage key dispatch reference |
      throw (IO.userError "publication reference cannot be staged under this dispatch")
    unless ← preparation.retain reference do
      throw (IO.userError "staged publication reference is unavailable")
    return reference
  RetainedPublication.run authority.completion {
    prepared := fun key dispatch => do
      let some reference ← preparation.lookup key dispatch | return none
      return some (← activate key dispatch reference)
    prepare := fun key dispatch publication => do
      activate key dispatch (← preparation.reserve key dispatch publication)
    observe := fun reference => do
      let some observed ← preparation.observe reference | return none
      return if ← authority.confirm reference then some observed else none
  } key work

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
  retain reference := do
    match ← registry.resumeReference reference (← observation) with
    | .retained _ => return true
    | .missing | .pending | .released => return false
  observe := (RetainedPublication.nixRetention (Claimant := Claimant) (Descriptor := Descriptor)
    registry namespaceId observation).observe

/-- Provision physical release for a dedicated Nix registry namespace. Check
that the confirmed authority owner is the exact physical binding's owner
before releasing the opaque reference. -/
public def nixReleaser (release : Store.Retention.ReleaseAuthority) (namespaceId : UInt64) :
    Releaser UInt64 ByteArray where
  release owner reference := do
    let handle ← IO.ofExcept (Store.Retention.Handle.decodeReference reference)
    unless handle.key == RetainedPublication.nixKey namespaceId owner.key owner.operation do
      throw (IO.userError "Nix release reference does not match its completion owner")
    unless ← release.release handle do
      throw (IO.userError "Nix release reference is missing from its authority")

end Hydra.Controller.ManagedPublication
