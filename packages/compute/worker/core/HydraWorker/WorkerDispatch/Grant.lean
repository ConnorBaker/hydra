module

public import HydraWorker.Control
public import HydraCompletionApi.Reserved
public import HydraAuthority.GrantProposal

/-! Recover an exact dispatch from a current observation or a winning
receipt. Keep the grant representation private to this module. -/

namespace Hydra.Controller.WorkerDispatch

open Hydra.Agent.Control (DispatchHandle)

open Hydra.Completion (Key ReservedStore)

open Hydra.Completion.GrantRecovery (Result)

-- A private structure constructor would still allow clients to fill
-- the fields by type with the constructor tactic.

private opaque representation : Σ carrier : Type, DispatchHandle ≃ carrier :=
  ⟨_, Equiv.refl _⟩

/-- The public API obtains a grant from a dispatch observation or a
winning receipt. The caller supplies the store and must pair it with
the correct worker scope. A historical observation supplies identity
only. The worker checks current permission before launch. -/
public def Grant := representation.1

private def observed (handle : DispatchHandle) : Grant :=
  representation.2 handle

/-- The exact dispatch obtained from the supplied store. -/
public def Grant.handle (grant : Grant) : DispatchHandle :=
  representation.2.symm grant

/-- Read the currently runnable grant for one known generation. -/
public def current (authority : ReservedStore UInt64 UInt64 String Decision Read) (key : Key) :
    IO (Option Grant) := do
  return (← authority.dispatch key).map fun dispatch => observed ⟨key, dispatch⟩

/-- The result of recovering a particular original grant proposal. -/
public inductive Recovery where
  /-- The authority has no visible receipt for this call. -/
  | unobserved
  /-- The authority responded without a successful receipt for the exact call. -/
  | refused (receipt : Result)
  /-- The recorded comparison granted this exact dispatch. -/
  | granted (grant : Grant)

/-- Rebuild the original handle from an exact read-only receipt lookup.
This works after logical completion or takeover, when the old dispatch no
longer appears in the current runnable inventory. -/
public def recover (authority : ReservedStore UInt64 UInt64 String Decision Read)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    IO Recovery := do
  match ← authority.lookupGrantReceipt call.key call.operation call.request with
  | none => return .unobserved
  | some (.recorded (.granted assignment)) =>
    return .granted (observed ⟨call.key,
      ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩)
  | some receipt => return .refused receipt

end Hydra.Controller.WorkerDispatch
