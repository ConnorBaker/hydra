module

public import HydraWorker.Control
public import HydraCompletionApi.Reserved
public import HydraAuthority.GrantProposal
import all Init.System.ST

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

private theorem observed_eq (handle : DispatchHandle) (grant : Grant) :
    observed handle = grant ↔ grant.handle = handle := by
  exact representation.2.eq_symm_apply.symm.trans eq_comm

private theorem read_bind {α β : Type} (act : IO α) (next : α → IO β) (s : ST.Internal.Void IO.RealWorld) :
    (act >>= next) s = match act s with
      | .ok value u => next value u
      | .error cause u => .error cause u := by
  change EST.bind act next s = _
  unfold EST.bind
  cases act s <;> rfl

private theorem read_pure {α : Type} (a : α) (s : ST.Internal.Void IO.RealWorld) :
    (pure a : IO α) s = .ok a s := rfl

variable {s t : ST.Internal.Void IO.RealWorld}

/-- A positive current observation recovers exactly the dispatch and key
from the supplied store, with no additional IO effects. -/
public theorem current_iff (authority : ReservedStore UInt64 UInt64 String Decision Read)
    (key : Key) (grant : Grant) :
    current authority key s = .ok (some grant) t ↔
      ∃ dispatch, authority.dispatch key s = .ok (some dispatch) t ∧ grant.handle = ⟨key, dispatch⟩ := by
  unfold current
  rw [read_bind]
  cases authority.dispatch key s with
  | error => simp
  | ok result => cases result <;> simp [read_pure, observed_eq, and_comm]

/-- A positive recovery is exactly a winning receipt for the full proposal.
The recovered handle carries its original claimant, assignment and work.
This observation says nothing about whether the hold remains current. -/
public theorem recover_iff (authority : ReservedStore UInt64 UInt64 String Decision Read)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (grant : Grant) :
    recover authority call s = .ok (.granted grant) t ↔
      ∃ assignment, authority.lookupGrantReceipt call.key call.operation call.request s =
          .ok (some (.recorded (.granted assignment))) t ∧
        grant.handle = ⟨call.key, ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩ := by
  unfold recover
  rw [read_bind]
  cases authority.lookupGrantReceipt call.key call.operation call.request s with
  | error => simp
  | ok result =>
    rcases result with _ | ⟨(_ | _)⟩ | _ | _ <;> simp [read_pure, observed_eq, and_comm]

end Hydra.Controller.WorkerDispatch
