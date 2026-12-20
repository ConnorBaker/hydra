module

public import HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.GrantRecovery
import all HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion

/-! Recover a generation's current assignment from the winning operation,
including after a terminal decision. Historical grants remain available for
replay even after a different operation wins. -/

namespace Hydra.Completion.GrantRecovery.State

open Authorized (Assignment)

variable {Op Worker Work : Type*}

variable [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]
  {s : State Op Worker Work}

private theorem linked (steps : Relation.ReflTransGen State.Step .empty s) (k : Key)
    (op : Op) (req : Request Worker Work) (a : Assignment)
    (latest : s.latest k = some op)
    (won : s.records (k, op) = some ⟨req, .granted a⟩) :
    (s.authority k).assignment = some a := by
  induction steps with
  | refl => simp [State.empty] at latest
  | @tail prev next _ step ih =>
    cases step with
    | reserve target =>
      rw [State.reserve, State.authority_reserve_assignment]
      exact ih latest won
    | resolve target who n outcome =>
      revert latest won
      unfold State.resolve
      split
      · exact ih
      · split
        · simp only [Prod.map, id_eq, State.authority_resolve_assignment]
          exact ih
        · exact ih
    | grant target fresh request =>
      cases old : prev.records (target, fresh) with
      | some record =>
        simp [State.grant, old] at latest won ⊢
        exact ih latest won
      | none =>
        have entry := State.authority_assign_entry prev.authority target k request.expected
        simp only [State.grant, old, State.remember, Prod.map, id_eq, entry] at latest won ⊢
        by_cases same : k = target
        · subst k
          cases assigned : (prev.authority.assign target request.expected).1 with
          | some n =>
            simp [assigned] at latest
            subst fresh
            simp [assigned, Semantics.WithReceipts.updateKey] at won
            simp [Authorized.Entry.assignment, won]
          | none =>
            simp [assigned] at latest
            by_cases eq : op = fresh
            · subst op
              simp [assigned, Semantics.WithReceipts.updateKey] at won
            · simp [Semantics.WithReceipts.updateKey, eq] at won
              simpa using ih latest won
        · rw [ite_eq_right same]
          simp [Semantics.WithReceipts.updateKey, same] at won
          cases assigned : (prev.authority.assign target request.expected).1 <;>
            simp [assigned, same] at latest <;>
            exact ih latest won

/-- The latest grant recovers precisely the current assignment, including
after resolution. An earlier grant by the same claimant need not agree. -/
public theorem assigned_iff (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) (a : Assignment) :
    (s.authority k).assignment = some a ↔ ∃ op req,
      s.latest k = some op ∧ s.records (k, op) = some ⟨req, .granted a⟩ := by
  constructor
  · exact State.recoverable_of_steps steps k a
  · rintro ⟨op, req, latest, won⟩
    exact linked steps k op req a latest won

end Hydra.Completion.GrantRecovery.State
