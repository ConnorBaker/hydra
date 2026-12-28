module

public import HydraAdmission.Recoverable
public import HydraCompletionApi.ManagedRetention
public import HydraStoreApi.Retention.Handle

/-!
A managed publication records its immutable reference before any pin can be
installed. Its completion authority registers that exact preparation before
the backend retains it. The same authority can later reclaim its retention
once the dispatch and all admitted consumers are finished.
-/

public section

namespace Hydra.Controller.RetainedPublication

/-- Exact Nix binding name for a dispatch in a configured authority namespace. -/
@[expose] def nixKey (authority : UInt64) (key : Hydra.Completion.Key) (operation : UInt64) : String :=
  s!"publication-{authority}-{key.request}-{key.generation}-{operation}"

end Hydra.Controller.RetainedPublication

namespace Hydra.Controller.ManagedPublication

open Hydra.Completion
open Hydra.Agent.ExecutionAuthority (Handle)
open Hydra.Completion.ManagedRetention

/-- Trivial lifecycle authority for unmanaged retained publications: references
are treated as staged and confirmable, while consumer holds and retirement fail
closed as unsupported. -/
def unmanagedAuthority (completion : RecoverableStore OperationId Claimant Descriptor (Evidenced.Decision Reference)) :
    Authority OperationId Claimant Descriptor Reference where
  completion := completion
  stage _ _ := pure .staged
  confirm _ := pure true
  acquire _ _ := pure .unavailable
  endUse _ _ := pure false
  retire _ := pure .unknown

/-- An immutable reference may be prepared and recovered independently of
the effect that establishes live retention. -/
structure Preparation (OperationId Claimant Descriptor Publication Reference Current : Type) where
  /-- Recover the same immutable reference after a lost preparation reply. -/
  lookup : Handle OperationId Claimant Descriptor → IO (Option Reference)
  /-- Record the exact binding without installing its retention. -/
  reserve : Handle OperationId Claimant Descriptor → Publication → IO Reference
  /-- Install or recover retention for a registered reference. -/
  retain : Handle OperationId Claimant Descriptor → Reference → IO Bool
  /-- Observe current retained evidence. -/
  observe : Handle OperationId Claimant Descriptor → Reference → IO (Option Current)

/-- A replay uses its saved reference without repeating the publication. -/
def Preparation.prepare (preparation : Preparation Op Claimant Descriptor Publication Reference Current)
    (handle : Handle Op Claimant Descriptor) (work : IO (Option Publication)) : IO (Option Reference) := do
  if let some saved ← preparation.lookup handle then return some saved
  let some publication ← work | return none
  return some (← preparation.reserve handle publication)

/-- The guarded history can resolve only the open, staged reference owned
by this exact dispatch. If staging or retention is uncertain, the runner
withholds resolution and the next attempt retries the immutable reference.
Every possible physical pin already has an authority record. -/
def run (authority : Authority OperationId Claimant Descriptor Reference)
    (preparation : Preparation OperationId Claimant Descriptor Publication Reference Current)
    (key : Key) (work : Handle OperationId Claimant Descriptor → IO (Option Publication)) :=
  Recoverable.runClassified authority.completion.execution key
    (fun handle => do
      let some reference ← preparation.prepare handle (work handle) | return none
      let .staged ← authority.stage handle reference |
        throw (IO.userError "publication reference cannot be staged under this dispatch")
      unless ← preparation.retain handle reference do
        throw (IO.userError "staged publication reference is unavailable")
      return some reference)
    (fun handle reference => do
      let some _ ← preparation.observe handle reference | return none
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
