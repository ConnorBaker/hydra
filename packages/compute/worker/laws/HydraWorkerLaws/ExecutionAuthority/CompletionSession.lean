module

public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorker.ExecutionAuthority.CompletionHistory
public import HydraAuthoritySession.Execution.Protocol.CompletionSession
public import HydraCompletionApi.Execution
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraWorkerLaws.Protocol.NamedAuthority
public import HydraFoundationProof.WP
import all HydraCompletionApi.Execution
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all HydraWorkerLaws.ExecutionAuthority.Observation
import all HydraWorkerLaws.Protocol.NamedAuthority

/-! Ordinary worker reports, cuts across an interruption, and evidenced
completion sessions. Only the guard's key, claimant and assignment identify
a report; the operation and descriptor are recovered from the dispatch observed
in the same history. -/

namespace Hydra.Agent.ExecutionAuthority.Worker
open Hydra.Completion Hydra.Protocol.CompletionSession
open Hydra.Agent.Control (DispatchHandle)
open GrantRecovery (State)
local notation "Ledger" => State UInt64 UInt64 String

/-- A worker proposal whose actual guard call is interpreted at one specified
ledger state. The adapter supplies the call attribution and operation equation.
There is no receipt here for an IO error or an unclassified observation. -/
@[expose] public def Report {Output : Type} (worker : Worker UInt64 UInt64 String Output)
    (handle : DispatchHandle) (decision : Outcome) (receipt : Authorized.ResolveResult)
    (ledger : Ledger) : Prop :=
  ∃ classify s t authority,
    worker.complete handle classify s = .ok (.proposed decision (.ok receipt)) t ∧
    worker.UsesExecutionAt handle authority ∧
    ∀ u, authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision u =
      .ok receipt t →
      (ledger.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision).1 = receipt

namespace Report

variable {Output Other : Type} {worker : Worker UInt64 UInt64 String Output}
  {other : Worker UInt64 UInt64 String Other} {h g : DispatchHandle} {d e : Outcome}
  {r : Authorized.ResolveResult} {s t : Ledger}

private theorem guarded (observed : worker.Report h d r s) :
    (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).1 = r := by
  obtain ⟨_, _, _, _, called, installed, interpret⟩ := observed
  obtain ⟨_, _, _, _, _, _, _, _, guard⟩ := complete_proposed called; exact interpret _ (guard.call_at installed)

open Authorized.State (assignmentCount_le_of_steps)

private def winner (s : Ledger) (h : DispatchHandle) : Prop :=
  (s.currentRecord h.key).map (fun (_, row) => (row.request.claimant, row.receipt)) =
    some (h.dispatch.claimant, .granted h.dispatch.assignment)

private theorem committed_authority {s : Ledger} {h : DispatchHandle} {d : Outcome}
    (ok : (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).1 = .committed) :
    s.authority h.key = .pending (some h.dispatch.assignment) ∧ winner s h ∧
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2.authority h.key =
        .terminal h.dispatch.assignment d ∧
      winner (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2 h := by
  unfold GrantRecovery.State.resolve at ok ⊢; unfold winner at *
  cases known : s.authority h.key <;> simp [known] at ok ⊢
  · split at ok
    · rename_i won; simp only [won, ↓reduceIte, Authorized.State.resolve, known] at ok ⊢
      split at ok
      · subst_vars; simp [GrantRecovery.State.currentRecord] at *
        exact won
      · cases ok
    · cases ok
  · split at ok <;> simp_all [Authorized.State.resolve]
    split at ok <;> simp_all; split_ifs at ok

private theorem pending (first : worker.Report h d .committed s) :
    s.authority h.key = .pending (some h.dispatch.assignment) ∧ winner s h :=
  let ⟨a, w, _⟩ := committed_authority first.guarded; ⟨a, w⟩

private theorem retained (first : worker.Report h d .committed s)
    (steps : Relation.ReflTransGen State.Step
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2 t) :
    t.authority h.key = .terminal h.dispatch.assignment d ∧ winner t h := by
  obtain ⟨terminal, bound⟩ := (committed_authority first.guarded).2.2
  obtain ⟨last, latest⟩ := State.terminal_and_latest terminal steps; refine ⟨last, ?_⟩
  unfold winner GrantRecovery.State.currentRecord at bound ⊢; rw [latest]; split at bound; · contradiction
  cases stored : (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2.records (h.key, ‹_›) <;>
    simp_all [State.records_survive_steps steps]

/-- The guard checks these three fields. The dispatch operation and descriptor
must be checked before the report reaches this interface. -/
@[expose] public def identity (h : DispatchHandle) : Key × UInt64 × Authorized.Assignment :=
  (h.key, h.dispatch.claimant, h.dispatch.assignment)

/-- The first decision requires a pending dispatch with this session
identity. Its operation and descriptor need not have been passed to the guard. -/
public theorem pending_dispatch (first : worker.Report h d .committed s) :
    ∃ dispatch, s.pendingDispatch h.key = some dispatch ∧
      identity ⟨h.key, dispatch⟩ = identity h := by
  obtain ⟨before, won⟩ := first.pending; unfold winner at won
  cases current : s.currentRecord h.key <;> simp_all [GrantRecovery.State.pendingDispatch, identity]

/-- Once a successor assignment has been observed, an older worker report
must be stale, even if the successor has since committed the same outcome. -/
public theorem superseded {assignment : Authorized.Assignment}
    (later : worker.Report h d r t) (steps : Relation.ReflTransGen State.Step s t)
    (observed : (s.authority h.key).assignment = some assignment)
    (older : h.dispatch.assignment < assignment) :
    r = .stale ∧ t.resolve h.key h.dispatch.claimant h.dispatch.assignment d = (.stale, t) := by
  have stale := Authorized.State.stale_through_steps (State.authority_steps steps) _ observed older d
  rw [← later.guarded]; cases known : t.authority h.key with
  | unknown => simp [Authorized.State.resolve, known] at stale
  | _ => simp [GrantRecovery.State.resolve, known, stale]

/-- A successful first call fixes the assignment and outcome through all
later reservations, grants and reports. A subsequent call cannot commit again.
Another claimant or assignment is stale, even when the outcome agrees. -/
public theorem retry (first : worker.Report h d .committed s)
    (later : other.Report g e r t) (same : g.key = h.key)
    (steps : Relation.ReflTransGen State.Step
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2 t) :
    t.authority h.key = .terminal h.dispatch.assignment d ∧
    t.resolve g.key g.dispatch.claimant g.dispatch.assignment e = (r, t) ∧
    r = if identity g = identity h then
      if e = d then .alreadyCommitted else .conflict
    else .stale := by
  obtain ⟨last, bound⟩ := first.retained steps; refine ⟨last, ?_⟩
  unfold winner at bound; rw [← later.guarded]
  by_cases claimant : g.dispatch.claimant = h.dispatch.claimant <;>
    by_cases assignment : g.dispatch.assignment = h.dispatch.assignment <;>
    simp [identity, same, GrantRecovery.State.resolve, last, bound, Authorized.State.resolve, claimant, assignment,
      eq_comm (a := h.dispatch.claimant), eq_comm (a := h.dispatch.assignment)]

/-- Replaying agreement identifies a message for the issued session. It
observes the terminal phase, with no new transition from that phase. -/
public theorem session (first : worker.Report h d .committed s)
    (later : other.Report g e r t) (same : g.key = h.key)
    (steps : Relation.ReflTransGen State.Step (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2 t) :
    t.authority.read h.key = .terminal d ∧ t.pendingDispatch h.key = none ∧
    ∃ dispatch, s.pendingDispatch h.key = some dispatch ∧
      (r = .alreadyCommitted ↔ Step (.assigned (identity ⟨h.key, dispatch⟩)) (.completed (identity g) e) ∧ e = d) ∧
      ¬ Path (.completed (identity h) d) (.completed (identity g) e) := by
  obtain ⟨dispatch, issued, matched⟩ := first.pending_dispatch
  obtain ⟨recorded, _, receipt⟩ := first.retry later same steps
  refine ⟨by simp [Authorized.State.read, Authorized.State.history, History.read, recorded, Authorized.Entry.observe],
    by simp [GrantRecovery.State.pendingDispatch, recorded], dispatch, issued, ?_, terminal_has_no_path _ _ _⟩
  rw [matched, receipt]
  exact ⟨fun a => by split_ifs at a; rename_i eq1 eq2; exact ⟨eq1 ▸ ⟨.complete ..⟩, eq2⟩,
    fun ⟨⟨msg⟩, h⟩ => by subst h; simp [completion_keeps_identity msg]⟩

-- Without a newer assignment, the original grant still binds the claimant,
-- even when a terminal decision has removed the pending dispatch.
private theorem original (issued : s.pendingDispatch h.key = some h.dispatch)
    (steps : Relation.ReflTransGen State.Step s t) (current : (t.authority h.key).assignment = some h.dispatch.assignment) :
    winner t h := by
  obtain ⟨pending, latest_s, _, stored⟩ := GrantRecovery.State.pending_iff_record.mp issued
  have latest := GrantRecovery.State.same_latest steps (k := h.key) (by
    dsimp only [Authorized.Entry.assignment] at current; simp [Authorized.State.assignmentCount, current, pending, Authorized.Entry.assignment])
  simp [winner, GrantRecovery.State.currentRecord, latest, latest_s, State.records_survive_steps steps stored]

/-- A report for an issued handle either finds a replacement, commits the
pending assignment, or compares against its terminal decision. Intervening
steps can include guard calls whose replies never reached the worker. -/
public theorem after_dispatch (issued : s.pendingDispatch h.key = some h.dispatch)
    (steps : Relation.ReflTransGen State.Step s t) (later : worker.Report h d r t) :
    (r = .stale ∧ ∃ a, (t.authority h.key).assignment = some a ∧ h.dispatch.assignment < a) ∨
    (r = .committed ∧ t.authority h.key = .pending (some h.dispatch.assignment)) ∨
    (∃ e, t.authority h.key = .terminal h.dispatch.assignment e ∧ r = if d = e then .alreadyCommitted else .conflict) := by
  have bound := assignmentCount_le_of_steps (State.authority_steps steps) h.key
  unfold Authorized.State.assignmentCount at bound; rw [State.pending_dispatch_authority _ _ issued] at bound
  change h.dispatch.assignment + 1 ≤ _ at bound
  cases found : (t.authority h.key).assignment with
  | none => simp [found] at bound
  | some a =>
    simp [found] at bound; rcases Nat.lt_or_eq_of_le bound with older | same
    · exact .inl ⟨(later.superseded .refl found older).1, a, rfl, older⟩
    subst a; have won := original issued steps found; unfold winner at won; rw [← later.guarded]
    cases entry : t.authority h.key <;> simp [entry, Authorized.Entry.assignment] at found <;>
      simp [GrantRecovery.State.resolve, entry, won, found, Authorized.State.resolve]

/-- For the exact dispatch in the same history, staleness detects
replacement even if the successor has already resolved. -/
public theorem stale_iff_replaced (issued : s.pendingDispatch h.key = some h.dispatch)
    (steps : Relation.ReflTransGen State.Step s t) (later : worker.Report h d r t) :
    r = .stale ↔ ∃ a, (t.authority h.key).assignment = some a ∧ h.dispatch.assignment < a := by
  constructor
  · rintro rfl; rcases after_dispatch issued steps later with stale | first | ⟨_, _, answer⟩
    · exact stale.2
    · cases first.1
    · split at answer <;> contradiction
  · rintro ⟨a, observed, older⟩; exact (later.superseded .refl observed older).1

open Hydra.Agent.NamedAuthority Hydra.Protocol.NamedAuthority Hydra.WP

end Report
end Hydra.Agent.ExecutionAuthority.Worker

namespace Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Completion Hydra.WP
open Control (DispatchHandle)
open GrantRecovery.State (Step retained positive_read positive_terminal)
variable {s t : Ledger} {h : DispatchHandle} {bytes : ByteArray}

/-- Recover the terminal session from the authority's winning grant and
decision. Physical retention and execution are outside this projection. -/
public def completed (state : Ledger) (key : Key) :
    Option (Protocol.CompletionSession.Phase DispatchHandle (Evidenced.Decision ByteArray)) := do
  let .terminal decision := state.read key | none
  let op ← state.latest key
  let record ← state.records (key, op)
  let .granted assignment := record.receipt | none
  guard (state.authority key = .terminal assignment decision)
  return .completed ⟨key, GrantRecovery.Dispatch.mk op record.request.claimant assignment record.request.descriptor⟩ decision

/-- A pending dispatch and a successful guard in the same history fix the
entire terminal session. The same guarded retry confirms without mutation. -/
public theorem confirmed {first : Ledger}
    (pending : first.pendingDispatch h.key = some h.dispatch)
    (prefixSteps : Relation.ReflTransGen Step first s)
    (positive : (s.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).1 = .committed ∨
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).1 = .alreadyCommitted)
    (suffix : Relation.ReflTransGen Step (s.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).2 t) :
    completed t h.key = some (.completed h (.succeeded bytes)) ∧ t.read h.key = .terminal (.succeeded bytes) ∧
      t.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) = (.alreadyCommitted, t) := by
  have assigned := first.pending_dispatch_authority h.key pending
  obtain ⟨decided, _⟩ := GrantRecovery.State.terminal_and_latest (positive_terminal positive) suffix
  have history := prefixSteps.trans (suffix.head (.resolve s h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)))
  have latest := GrantRecovery.State.same_latest history (k := h.key) (by simp [Authorized.State.assignmentCount, assigned, decided, Authorized.Entry.assignment])
  have seen := retained suffix (positive_read positive)
  obtain ⟨_, original, _, stored⟩ := GrantRecovery.State.pending_iff_record.mp pending
  have kept := GrantRecovery.State.records_survive_steps history stored; rw [original] at latest
  exact ⟨by simp [completed, seen, latest, kept, decided, guard], seen,
    by simp [GrantRecovery.State.resolve, decided, GrantRecovery.State.currentRecord,
      latest, kept, Authorized.State.resolve]⟩

end Hydra.Agent.ExecutionAuthority.CompletionHistory
