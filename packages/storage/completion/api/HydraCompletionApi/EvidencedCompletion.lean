module

public import HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all HydraCompletionApi.GrantRecovery

/-!
# Evidenced completion

An evidenced request records the identity of its accepted success evidence in
the guarded terminal transition. A reference denotes an immutable record of
the accepted claim and its observation. The caller validates that claim for
the request. Availability at a later observation, retention over an interval,
and publication authority at a mutable destination have their own evidence.

The status history forgets the accepted reference. This projection preserves
state transitions and reads. Two successful proposals with different references
have the same status but are different decisions under exact replay.
-/

namespace Hydra.Completion.Evidenced

/-- The decision whose successful case includes the accepted evidence identity. -/
public inductive Decision (Reference : Type*) where
  /-- Accept this immutable evidence reference. -/
  | succeeded (evidence : Reference)
  /-- Record terminal failure. -/
  | failed
  /-- Record terminal cancellation. -/
  | cancelled
  deriving DecidableEq, Repr

/-- Functorial action on the accepted evidence reference of a decision. -/
@[expose] public def Decision.map {α β : Type*} (f : α → β) : Decision α → Decision β
  | .succeeded evidence => .succeeded (f evidence)
  | .failed => .failed
  | .cancelled => .cancelled

/-- The status visible to a caller that forgets the accepted evidence. -/
@[expose] public def Decision.status : Decision Reference → Outcome
  | .succeeded _ => .succeeded
  | .failed => .failed
  | .cancelled => .cancelled

@[expose] public def Decision.evidence (decision : Decision Reference)
    (succeeded : decision.status = .succeeded) : Reference :=
  match decision with
  | .succeeded evidence => evidence
  | .failed | .cancelled => nomatch succeeded

end Hydra.Completion.Evidenced

namespace Hydra.Completion

open Authorized (Assignment)
open Evidenced (Decision)

/-- Forget the evidence in a read while preserving its completion status. -/
@[expose] public def Observation.status (observed : Observation (Decision Reference)) : Observation :=
  observed.map Decision.status

namespace GrantRecovery.State

variable {OperationId Claimant Descriptor Reference : Type*} [DecidableEq Claimant] [DecidableEq Reference]

/-- If the status-only history would commit, the richer history commits the
whole decision, not just the status. Distinctions matter on subsequent replay. -/
public theorem resolve_committed (state : State OperationId Claimant Descriptor (Decision Reference))
    (key : Key) (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference)
    (committed : ((state.map Decision.status).resolve key claimant assignment decision.status).1 = .committed) :
    let result := state.resolve key claimant assignment decision
    result.1 = .committed ∧ result.2.read key = .terminal decision := by
  have first := (state.resolve_committed_map_iff Decision.status key claimant assignment decision).mp committed
  exact ⟨first, positive_read (.inl first)⟩

private theorem resolve_terminal_of_alreadyCommitted
    (state : State OperationId Claimant Descriptor (Decision Reference)) (key : Key)
    (claimant : Claimant) (assignment : Assignment) {prev proposed : Decision Reference}
    (authorized : ((state.map Decision.status).resolve key claimant assignment proposed.status).1 = .alreadyCommitted)
    (recorded : state.read key = .terminal prev) :
    state.resolve key claimant assignment proposed =
      (if proposed = prev then .alreadyCommitted else .conflict, state) := by
  obtain ⟨op, req, latest, stored, same⟩ := positive_grant (.inr authorized)
  change state.latest key = _ at latest
  change state.records (key, op) = _ at stored
  change (state.authority key).observe = _ at recorded
  cases entry : state.authority key with
  | unknown | pending => simp [entry, Authorized.Entry.observe] at recorded
  | terminal assigned d =>
    simp [entry, Authorized.Entry.observe] at recorded
    subst d
    by_cases active : assignment = assigned
    · simp [resolve, currentRecord, entry, latest, stored, same, Authorized.State.resolve, active]
    · simp [resolve, currentRecord, map, Authorized.State.map, entry, latest, stored, same,
        Authorized.Entry.map, Authorized.State.resolve, active] at authorized

/-- An exact retry receives the earlier commit classification and changes no evidence. -/
public theorem resolve_replay (state : State OperationId Claimant Descriptor (Decision Reference)) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference)
    (authorized : ((state.map Decision.status).resolve key claimant assignment decision.status).1 = .alreadyCommitted)
    (recorded : state.read key = .terminal decision) :
    state.resolve key claimant assignment decision = (.alreadyCommitted, state) := by
  simpa using resolve_terminal_of_alreadyCommitted state key claimant assignment authorized recorded

/-- A different evidence reference conflicts even when status-only replay agrees. -/
public theorem resolve_conflicting_evidence (state : State OperationId Claimant Descriptor (Decision Reference))
    (key : Key) (claimant : Claimant) (assignment : Assignment) {recorded proposed : Reference}
    (authorized : ((state.map Decision.status).resolve key claimant assignment .succeeded).1 = .alreadyCommitted)
    (accepted : state.read key = .terminal (.succeeded recorded)) (different : proposed ≠ recorded) :
    state.resolve key claimant assignment (.succeeded proposed) = (.conflict, state) := by
  simpa [different] using resolve_terminal_of_alreadyCommitted state key claimant assignment
    (proposed := .succeeded proposed) authorized accepted

/-- After a first success, a different reference has the same rich receipt as
a different status. The status history distinguishes those two proposals. -/
public theorem status_erasure_receipt_counterexample :
    let key : Key := ⟨0, 0⟩
    let initial : State Unit Unit Unit (Decision Bool) := empty
    let pending := (initial.reserve key).grant key () ⟨(), none, ()⟩
    let committed := pending.2.resolve key () 0 (.succeeded false)
    committed.1 = .committed ∧
      committed.2.read key = .terminal (.succeeded false) ∧
      (committed.2.resolve key () 0 (.succeeded false)).1 = .alreadyCommitted ∧
      (committed.2.resolve key () 0 (.succeeded true)).1 = .conflict ∧
      (committed.2.resolve key () 0 .failed).1 = .conflict ∧
      ((committed.2.map Decision.status).resolve key () 0 .succeeded).1 = .alreadyCommitted ∧
      ((committed.2.map Decision.status).resolve key () 0 .failed).1 = .conflict := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end GrantRecovery.State
end Hydra.Completion
