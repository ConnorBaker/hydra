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

/-- The guard checks these three fields. The dispatch operation and descriptor
must be checked before the report reaches this interface. -/
@[expose] public def identity (h : DispatchHandle) : Key × UInt64 × Authorized.Assignment :=
  (h.key, h.dispatch.claimant, h.dispatch.assignment)

/-- The first decision requires a pending dispatch with this session
identity. Its operation and descriptor need not have been passed to the guard. -/
public theorem pending_dispatch (first : worker.Report h d .committed s) :
    ∃ dispatch, s.pendingDispatch h.key = some dispatch ∧
      identity ⟨h.key, dispatch⟩ = identity h := by
  have committed := first.guarded
  obtain ⟨op, req, latest, stored, who⟩ := State.positive_grant (.inl committed)
  exact ⟨⟨op, req.claimant, h.dispatch.assignment, req.descriptor⟩,
    State.pending_iff_record.mpr ⟨State.commit_pending committed, latest, req.expected, stored⟩,
    by simp [identity, who]⟩

/-- With a dispatch issued in this history, the first guard receipt
identifies the complete operation and descriptor, even though the guard
takes only the generation, claimant and assignment. -/
public theorem committed_iff (report : worker.Report h d r t)
    (issued : s.pendingDispatch h.key = some h.dispatch) (steps : Relation.ReflTransGen State.Step s t) :
    r = .committed ↔ t.pendingDispatch h.key = some h.dispatch := by
  rw [← report.guarded]
  refine ⟨fun commit => ?_, fun live => (State.resolve_pending live d).1⟩
  have pending := State.commit_pending commit
  exact State.pending_iff_record.mpr ⟨pending, State.issued_at issued steps (by rw [pending]; rfl)⟩

/-- Once a successor assignment has been observed, an older worker report
must be stale, even if the successor has since committed the same outcome. -/
public theorem superseded {assignment : Authorized.Assignment}
    (later : worker.Report h d r t) (steps : Relation.ReflTransGen State.Step s t)
    (observed : (s.authority h.key).assignment = some assignment)
    (older : h.dispatch.assignment < assignment) :
    r = .stale ∧ t.resolve h.key h.dispatch.claimant h.dispatch.assignment d = (.stale, t) := by
  rw [← later.guarded, State.superseded steps observed older]
  exact ⟨rfl, rfl⟩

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
  obtain ⟨dispatch, issued, matched⟩ := first.pending_dispatch
  have ⟨who, stamp⟩ : dispatch.claimant = h.dispatch.claimant ∧ dispatch.assignment = h.dispatch.assignment :=
    Prod.mk.inj (Prod.mk.inj matched).2
  have last := (State.terminal_and_latest (State.positive_terminal (.inl first.guarded)) steps).1
  obtain ⟨latest, _, stored⟩ := State.issued_at issued (steps.head (.resolve ..)) (by rw [last, stamp]; rfl)
  refine ⟨last, ?_⟩
  rw [← stamp] at last
  rw [← later.guarded, same, State.resolve_terminal last latest stored]
  simp [identity, same, who, stamp]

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
  refine ⟨congrArg Authorized.Entry.observe recorded,
    by simp [GrantRecovery.State.pendingDispatch, recorded], dispatch, issued, ?_, terminal_has_no_path _ _ _⟩
  rw [matched, receipt]
  exact ⟨fun a => by split_ifs at a; rename_i eq1 eq2; exact ⟨eq1 ▸ ⟨.complete ..⟩, eq2⟩,
    fun ⟨⟨msg⟩, h⟩ => by subst h; simp [completion_keeps_identity msg]⟩

/-- A report for an issued handle either finds a replacement, commits the
pending assignment, or compares against its terminal decision. Intervening
steps can include guard calls whose replies never reached the worker. -/
public theorem after_dispatch (issued : s.pendingDispatch h.key = some h.dispatch)
    (steps : Relation.ReflTransGen State.Step s t) (later : worker.Report h d r t) :
    (r = .stale ∧ ∃ a, (t.authority h.key).assignment = some a ∧ h.dispatch.assignment < a) ∨
    (r = .committed ∧ t.authority h.key = .pending (some h.dispatch.assignment)) ∨
    (∃ e, t.authority h.key = .terminal h.dispatch.assignment e ∧ r = if d = e then .alreadyCommitted else .conflict) := by
  have active := s.pending_dispatch_authority _ issued
  obtain ⟨a, found, older | ⟨rfl, _⟩⟩ := State.assignment_change steps (key := h.key)
    (a := h.dispatch.assignment) (by rw [active]; rfl)
  · exact .inl ⟨(later.superseded .refl found older).1, a, found, older⟩
  have current := State.issued_at issued steps found
  rw [← later.guarded]
  cases entry : t.authority h.key <;> simp [entry, Authorized.Entry.assignment] at found
  · have live := State.pending_iff_record.mpr ⟨entry.trans (congrArg _ found), current⟩
    exact .inr (.inl ⟨(State.resolve_pending live d).1, congrArg _ found⟩)
  · subst_vars
    obtain ⟨latest, _, stored⟩ := current
    exact .inr (.inr ⟨_, rfl, by simp [State.resolve_terminal entry latest stored]⟩)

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

end Report
end Hydra.Agent.ExecutionAuthority.Worker

namespace Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Completion Hydra.WP
open Control (DispatchHandle)
open GrantRecovery.State (Step issued_at resolve_terminal terminal_and_latest positive_terminal)
variable {s t : Ledger} {h : DispatchHandle} {bytes : ByteArray}

/-- Recover the terminal session from the authority's winning grant and
decision. Physical retention and execution are outside this projection. -/
public def completed (state : Ledger) (key : Key) :
    Option (Protocol.CompletionSession.Phase DispatchHandle (Evidenced.Decision ByteArray)) := do
  let .terminal a decision := state.authority key | none
  let dispatch ← GrantRecovery.State.dispatchAt a (state.currentRecord key)
  return .completed ⟨key, dispatch⟩ decision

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
  have decided := (terminal_and_latest (positive_terminal positive) suffix).1
  have history := prefixSteps.trans (suffix.head (.resolve ..))
  obtain ⟨latest, _, stored⟩ := issued_at pending history (by rw [decided]; rfl)
  exact ⟨by simp [completed, decided, GrantRecovery.State.currentRecord, latest, stored],
    congrArg Authorized.Entry.observe decided, by simp [resolve_terminal decided latest stored]⟩

end Hydra.Agent.ExecutionAuthority.CompletionHistory
