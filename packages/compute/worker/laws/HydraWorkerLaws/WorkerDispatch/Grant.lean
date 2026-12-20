module

public import HydraWorker.WorkerDispatch.Grant
public import HydraWorker.Control
public import HydraCompletionApi.Reserved
public import HydraAuthority.GrantProposal
import all HydraWorker.WorkerDispatch.Grant
public import HydraFoundationProof.WP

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

variable {s t : World}

/-- A positive current observation recovers exactly the dispatch and key
from the supplied store, with no additional IO effects. -/
public theorem current_iff (authority : ReservedStore UInt64 UInt64 String Decision Read)
    (key : Key) (grant : Grant) :
    current authority key s = .ok (some grant) t ↔
      ∃ dispatch, authority.dispatch key s = .ok (some dispatch) t ∧ grant.handle = ⟨key, dispatch⟩ := by
  unfold current
  rw [EIO.bind_eq]
  cases authority.dispatch key s with
  | error => simp
  | ok result => cases result <;> simp [EIO.pure_eq, observed_eq, and_comm]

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
  rw [EIO.bind_eq]
  cases authority.lookupGrantReceipt call.key call.operation call.request s with
  | error => simp
  | ok result =>
    rcases result with _ | ⟨(_ | _)⟩ | _ | _ <;> simp [EIO.pure_eq, observed_eq, and_comm]

end Hydra.Controller.WorkerDispatch
