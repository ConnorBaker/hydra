module

public import HydraWorkerLaws.ExecutionAuthority.Report
public import HydraWorkerLaws.Protocol.NamedAuthority
public import HydraFoundationProof.WP
import all HydraWorkerLaws.ExecutionAuthority.Report
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import HydraAuthorityLaws.Execution.AuthorizedCompletion

/-! Ordinary completion reports after an interruption. The installed worker
call, the named server call and the ordered ledger interpretation are separate
obligations. A lost response alone supplies no evidence of a commitment. -/

namespace Hydra.Agent.ExecutionAuthority.Worker.Report

open Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
open GrantRecovery (State)
open Authorized.State (assignmentCount assignmentCount_le_of_steps)
local notation "Ledger" => State UInt64 UInt64 String

variable {Output : Type} {worker : Worker UInt64 UInt64 String Output}
  {h : DispatchHandle} {d : Outcome} {r : Authorized.ResolveResult} {s t : Ledger}

-- Without a newer assignment, the original grant still binds the claimant,
-- even when a terminal decision has removed the pending dispatch.
private theorem original (issued : s.pendingDispatch h.key = some h.dispatch)
    (steps : Relation.ReflTransGen State.Step s t)
    (current : (t.authority h.key).assignment = some h.dispatch.assignment) :
    winner t h := by
  have latest := CompletionHistory.same_latest steps (k := h.key) (by
    simp only [assignmentCount, current, State.pending_dispatch_authority _ _ issued]
    simp [Authorized.Entry.assignment])
  unfold winner GrantRecovery.State.currentRecord
  rw [latest]
  unfold State.pendingDispatch at issued
  split at issued
  · rename_i a op row pending found
    split at issued
    · rename_i granted
      unfold GrantRecovery.State.currentRecord at found
      split at found
      · contradiction
      · rename_i number eq
        simp at found
        obtain ⟨record, rfl⟩ := found
        simp [State.records_survive_steps steps record, granted, ← Option.some.inj issued]
    · contradiction
  · contradiction

/-- A report for an issued handle either finds a replacement, commits the
pending assignment, or compares against its terminal decision. Intervening
steps can include guard calls whose replies never reached the worker. -/
public theorem after_dispatch (issued : s.pendingDispatch h.key = some h.dispatch)
    (steps : Relation.ReflTransGen State.Step s t) (later : worker.Report h d r t) :
    (r = .stale ∧ ∃ a, (t.authority h.key).assignment = some a ∧ h.dispatch.assignment < a) ∨
    (r = .committed ∧ t.authority h.key = .pending (some h.dispatch.assignment)) ∨
    (∃ e, t.authority h.key = .terminal h.dispatch.assignment e ∧
      r = if d = e then .alreadyCommitted else .conflict) := by
  have bound := assignmentCount_le_of_steps (State.authority_steps steps) h.key
  unfold assignmentCount at bound
  rw [State.pending_dispatch_authority _ _ issued] at bound
  change h.dispatch.assignment + 1 ≤ _ at bound
  cases found : (t.authority h.key).assignment with
  | none => simp [found] at bound
  | some a =>
    simp [found] at bound
    rcases Nat.lt_or_eq_of_le bound with older | same
    · exact .inl ⟨(later.superseded .refl found older).1, a, rfl, older⟩
    subst a
    have won := original issued steps found
    unfold winner at won
    rw [← later.guarded]
    cases entry : t.authority h.key <;> simp [entry, Authorized.Entry.assignment] at found
    · simp [State.resolve, entry, won, found, Authorized.State.resolve]
    · simp [State.resolve, entry, won, found, Authorized.State.resolve]

/-- For the exact dispatch in the same history, staleness detects
replacement even if the successor has already resolved. -/
public theorem stale_iff_replaced (issued : s.pendingDispatch h.key = some h.dispatch)
    (steps : Relation.ReflTransGen State.Step s t) (later : worker.Report h d r t) :
    r = .stale ↔ ∃ a, (t.authority h.key).assignment = some a ∧ h.dispatch.assignment < a := by
  constructor
  · rintro rfl
    rcases after_dispatch issued steps later with stale | first | ⟨e, _, answer⟩
    · exact stale.2
    · cases first.1
    · split at answer <;> contradiction
  · rintro ⟨a, observed, older⟩
    exact (later.superseded .refl observed older).1

/-- If an earlier call committed without returning a receipt to the caller,
a later report can only replay that decision or conflict with it. A stale
reply thus excludes this hidden commitment in the specified history. -/
public theorem after_hidden_commit {u : Ledger} {e : Outcome}
    (issued : s.pendingDispatch h.key = some h.dispatch)
    (before : Relation.ReflTransGen State.Step s u)
    (committed : (u.resolve h.key h.dispatch.claimant h.dispatch.assignment e).1 = .committed)
    (after : Relation.ReflTransGen State.Step
      (u.resolve h.key h.dispatch.claimant h.dispatch.assignment e).2 t)
    (later : worker.Report h d r t) :
    r = if d = e then .alreadyCommitted else .conflict := by
  have terminal : (u.resolve h.key h.dispatch.claimant h.dispatch.assignment e).2.authority h.key =
      .terminal h.dispatch.assignment e := by
    unfold State.resolve at committed ⊢
    split at committed
    · contradiction
    split at committed
    case isFalse => contradiction
    rename_i won
    have active := (Authorized.State.resolve_commits_iff u.authority h.key h.dispatch.assignment e).mp committed
    simp [Authorized.State.resolve, active, won]
  have last := (keep terminal after).1
  have steps := (before.tail (.resolve u h.key h.dispatch.claimant h.dispatch.assignment e)).trans after
  rcases after_dispatch issued steps later with ⟨_, a, assigned, older⟩ | ⟨_, pending⟩ | ⟨_, entry, answer⟩
  · simp [last, Authorized.Entry.assignment] at assigned
    exact False.elim (Nat.lt_irrefl _ (assigned ▸ older))
  · rw [last] at pending
    contradiction
  · rw [last] at entry
    cases entry
    exact answer

open Hydra.Agent.NamedAuthority Hydra.Protocol.NamedAuthority Hydra.WP

/-- Pair this worker call with an exact named server invocation. The adapter
must justify transport correlation and interpret the guard at the chosen
state, including the pinned observation and claim read. IO tokens alone
cannot order calls or establish that two servers share a history. -/
public theorem of_served {route : Route} {call : Call} {observe : IO (String × Option String)}
    {ledger : ReservedStore} {direct : Hydra.Agent.Recovery.DirectJournal}
    {policy : Except IO.Error Output → IO (Option Outcome)} {a b x y : World}
    (uses : worker.UsesExecutionAt h (route.execution call h))
    (completed : worker.complete h policy a = .ok (.proposed d (.ok r)) b)
    (transport : ∀ u, call route (.resolve h d) u = .ok (.resolve r) b →
      Delivered (serve route observe ledger direct) x y (route, .resolve h d) (.resolve r))
    (interpret : ∀ u v p, observe x = .ok (route.history, some route.scope) u →
      direct.journal.read h.key h.dispatch u = .ok p v →
      (p = .claimed ∨ p = .retiredClaimed) →
      ledger.resolve h.key h.dispatch.claimant h.dispatch.assignment d v = .ok r y →
      (t.resolve h.key h.dispatch.claimant h.dispatch.assignment d).1 = r) :
    worker.Report h d r t ∧ h.dispatch.claimant = route.claimant ∧
      ∃ v, ledger.resolve h.key h.dispatch.claimant h.dispatch.assignment d v = .ok r y := by
  obtain ⟨u, called⟩ := complete_resolve uses completed
  obtain ⟨_, _, who, _, v, _, seen, read, claimed, resolved⟩ := served_resolve (transport u called)
  exact ⟨⟨_, _, _, _, completed, uses, fun _ _ => interpret _ _ _ seen read claimed resolved⟩,
    who, v, resolved⟩

/-- Separate histories can issue the same assignment to different claimants.
A report can then be stale without any assignment increment. -/
public theorem split_history :
    let h : DispatchHandle := ⟨⟨7, 3⟩, ⟨10, 21, 0, "work"⟩⟩
    let grant := fun who => (((State.empty : Ledger).reserve h.key).grant h.key 10
      ⟨who, none, "work"⟩).2
    (grant 21).pendingDispatch h.key = some h.dispatch ∧
      (grant 22).authority h.key = .pending (some h.dispatch.assignment) ∧
      (grant 22).resolve h.key h.dispatch.claimant h.dispatch.assignment .succeeded =
        (.stale, grant 22) := by
  exact ⟨rfl, rfl, rfl⟩

end Hydra.Agent.ExecutionAuthority.Worker.Report
