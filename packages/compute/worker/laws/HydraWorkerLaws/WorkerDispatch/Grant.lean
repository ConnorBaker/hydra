module

public import HydraWorker.WorkerDispatch.Grant
public import HydraWorker.Control
public import HydraCompletionApi.Reserved
public import HydraAuthority.GrantProposal
import all HydraWorker.WorkerDispatch.Grant
import HydraFoundationProof.WP

namespace Hydra.Controller.WorkerDispatch

open Hydra.WP Std.WP

open Hydra.Agent.Control (DispatchHandle)

open Hydra.Completion (Key ReservedStore)

open Hydra.Completion.GrantRecovery (Result)

-- A private structure constructor would still allow clients to fill
-- the fields by type with the constructor tactic.

private theorem observed_eq (handle : DispatchHandle) (grant : Grant) :
    observed handle = grant ↔ grant.handle = handle := by
  exact representation.2.eq_symm_apply.symm.trans eq_comm

/-- Every dispatch handle determines a matching grant witness. -/
public theorem exists_grant (handle : DispatchHandle) : ∃ grant : Grant, grant.handle = handle :=
  ⟨observed handle, (observed_eq handle (observed handle)).mp rfl⟩

private theorem read_bind {α β : Type} (act : IO α) (next : α → IO β) (s : ST.Internal.Void IO.RealWorld) :
    (act >>= next) s = match act s with
      | .ok value u => next value u
      | .error cause u => .error cause u := by
  cases h : act s with
  | ok value u => exact EIO.bind_of_ok next h
  | error cause u => exact EIO.bind_of_error next h

private theorem read_pure {α : Type} (a : α) (s : ST.Internal.Void IO.RealWorld) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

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
