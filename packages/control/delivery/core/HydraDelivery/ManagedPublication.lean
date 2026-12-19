module

public import HydraCompletionApi.ManagedRetention
public import HydraDelivery.RetainedPublication
public import HydraStoreApi.Retention.Handle

/-!
A managed publication records its immutable reference before any pin can be
installed. Its completion authority registers that exact preparation before
the backend retains it. The same authority can later reclaim its retention
once the dispatch and all admitted consumers are finished.
-/

public section

namespace Hydra.Controller.ManagedPublication

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Completion.ManagedRetention

/-- An immutable reference may be prepared and recovered independently of
the effect that establishes live retention. -/
structure Preparation (Work Publication Reference Current : Type) where
  /-- Recover the same immutable reference after a lost preparation reply. -/
  lookup : Key → Work → IO (Option Reference)
  /-- Record the exact binding without installing its retention. -/
  reserve : Key → Work → Publication → IO Reference
  /-- Install or recover retention for a registered reference. -/
  retain : Key → Work → Reference → IO Bool
  /-- Observe current retained evidence. -/
  observe : Key → Work → Reference → IO (Option Current)

/-- The guarded history can resolve only the open, staged reference owned
by this exact dispatch. If staging or retention is uncertain, the runner
withholds resolution and the next attempt retries the immutable reference.
Every possible physical pin already has an authority record. -/
def run (authority : Authority OperationId Claimant Descriptor Reference)
    (preparation : Preparation (Dispatch OperationId Claimant Descriptor) Publication Reference Current)
    (key : Key) (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Publication)) :=
  Recoverable.runEvidenced authority.completion key
    (fun key dispatch => do
      let reference ← match ← preparation.lookup key dispatch with
        | some saved => pure saved
        | none => do
          let some publication ← work key dispatch | return none
          preparation.reserve key dispatch publication
      let .staged ← authority.stage key dispatch reference |
        throw (IO.userError "publication reference cannot be staged under this dispatch")
      unless ← preparation.retain key dispatch reference do
        throw (IO.userError "staged publication reference is unavailable")
      return some reference)
    (fun key dispatch reference => do
      let some _ ← preparation.observe key dispatch reference | return none
      return if ← authority.confirm reference then some (.succeeded reference) else none)

/-- The SQLite authority distinguishes byte strings. A decoder accepting
several encodings of the same handle cannot establish reference identity. -/
abbrev Owned (namespaceId : UInt64) (owner : Owner UInt64) (reference : ByteArray) :=
  {handle : Store.Retention.Handle //
    Store.Retention.Handle.decodeReference reference = .ok handle ∧
    handle.reference = reference ∧
    handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation}

/-- Validate the exact reference under its dispatch before any registry effect. -/
@[expose] def checkOwner (namespaceId : UInt64) (owner : Owner UInt64) (reference : ByteArray) :
    Except String (Owned namespaceId owner reference) :=
  match h : Store.Retention.Handle.decodeReference reference with
  | .error e => .error e
  | .ok handle =>
    if ok : handle.reference = reference ∧
        handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation then
      .ok ⟨handle, h, ok⟩
    else .error "Nix publication reference does not match its completion owner"


end Hydra.Controller.ManagedPublication
