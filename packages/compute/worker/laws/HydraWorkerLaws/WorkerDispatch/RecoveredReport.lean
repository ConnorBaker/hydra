module

public import HydraWorker.WorkerDispatch.Grant
public import HydraWorkerLaws.ExecutionAuthority.ReportCut
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraCompletionApi.ReservedEvidence
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorkerLaws.WorkerDispatch.Interval
import all HydraCompletionApi.Reserved
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.AuthorizedCompletion
import all HydraCompletionApi.AuthorizedCompletion
public import HydraWorkerLaws.WorkerDispatch.Grant
public import HydraFoundationProof.WP

/-! Recovery can happen after the dispatch is gone. Interpret the exact
lookup in a history from empty and the later report in an extension of
that history. A physical provider must supply the common order, including
unanswered effects, and authenticate the worker and its observation. -/

namespace Hydra.Completion.GrantRecovery.State

open Relation

variable {Op Claimant Descriptor : Type*} [DecidableEq Op] [DecidableEq Claimant]
  [DecidableEq Descriptor] {state : State Op Claimant Descriptor} {key : Key}
  {op : Op} {req : Request Claimant Descriptor} {a : Authorized.Assignment}

/-- A successful original comparison in a history from empty passed
through a state with that exact dispatch. It may since have been replaced
or resolved. The later state need no longer expose a pending dispatch. -/
public theorem issued_of_record (steps : ReflTransGen Step empty state)
    (record : state.records (key, op) = some ⟨req, .granted a⟩) :
    ∃ earlier, ReflTransGen Step empty earlier ∧
      earlier.records (key, op) = some ⟨req, .granted a⟩ ∧
      earlier.pendingDispatch key = some ⟨op, req.claimant, a, req.descriptor⟩ ∧
      ReflTransGen Step earlier state := by
  induction steps with
  | refl => contradiction
  | @tail before after path step ih =>
    cases prior : before.records (key, op) with
    | some old =>
      have kept := records_survive_steps (.single step) prior
      obtain ⟨earlier, lead, exactRecord, issued, middle⟩ := ih (prior.trans (kept.symm.trans record))
      exact ⟨earlier, lead, exactRecord, issued, middle.tail step⟩
    | none =>
      refine ⟨after, path.tail step, record, ?_, .refl⟩
      cases step with
      | reserve k => exact absurd record (by simp [reserve, prior])
      | resolve k who assignment outcome =>
        unfold resolve at record
        split at record
        · simp [prior] at record
        · split at record <;> simp [prior] at record
      | grant k operation request =>
        by_cases same : (key, op) = (k, operation)
        · cases Prod.mk.inj same with
          | intro keyEq opEq =>
            subst k operation
            have stored := before.fresh_grant_record key op request prior
            cases granted : (before.authority.assign key request.expected).1 with
            | none => simp [granted, record] at stored
            | some assignment =>
              simp [granted, record] at stored
              obtain ⟨rfl, rfl⟩ := stored
              exact before.fresh_grant_dispatch key op _ _ prior granted
        · unfold grant at record
          split at record <;> simp [remember, Semantics.WithReceipts.updateKey, same, prior] at record

omit [DecidableEq Op] in
private theorem record_of_lookup
    (seen : state.lookupGrantReceipt key op req = some (.recorded (.granted a))) :
    state.records (key, op) = some ⟨req, .granted a⟩ := by
  unfold lookupGrantReceipt at seen
  obtain ⟨⟨request, receipt⟩, found, classified⟩ := Option.map_eq_some_iff.mp seen
  unfold Record.classify at classified
  split at classified
  · contradiction
  · split at classified
    · rename_i equal
      cases classified
      exact equal ▸ found
    · contradiction

end Hydra.Completion.GrantRecovery.State

namespace Hydra.Controller.WorkerDispatch

open Hydra.Completion Hydra.Agent.ExecutionAuthority Hydra.WP
open GrantRecovery (State)
open Relation
open Authorized.State (assignmentCount)
local notation "Ledger" => State UInt64 UInt64 String

variable {s t : Ledger} {call : GrantProposal.Call UInt64 UInt64 String}
  {store : ReservedStore} {g : Grant} {x y : World}

/-- Interpret a successful read-only recovery at a supplied reachable cut.
The original dispatch can be explained in the past. The exact grant can
still replay in every extension, even if it no longer permits a decision. -/
public theorem recovered_issue {Decision Read : Type}
    {store : ReservedStore UInt64 UInt64 String Decision Read}
    (recovered : recover store call x = .ok (.granted g) y)
    (reflects : ∀ answer, store.lookupGrantReceipt call.key call.operation call.request x =
      .ok answer y → s.lookupGrantReceipt call.key call.operation call.request = answer)
    (reachable : ReflTransGen State.Step State.empty s) :
    (∃ earlier, ReflTransGen State.Step State.empty earlier ∧
      earlier.records (call.key, call.operation) =
        some ⟨call.request, .granted g.handle.dispatch.assignment⟩ ∧
      earlier.pendingDispatch g.handle.key = some g.handle.dispatch ∧
      ReflTransGen State.Step earlier s) ∧
    ∀ later, ReflTransGen State.Step s later →
      later.grant call.key call.operation call.request =
        (.recorded (.granted g.handle.dispatch.assignment), later) := by
  obtain ⟨a, read, handle⟩ := (recover_iff ..).mp recovered
  have record := GrantRecovery.State.record_of_lookup (reflects _ read)
  rw [handle]
  exact ⟨State.issued_of_record reachable record, fun _ path =>
    State.replay _ _ _ _ _ (State.records_survive_steps path record)⟩

variable {Output : Type} {worker : Worker UInt64 UInt64 String Output}
  {outcome : Outcome} {r : Authorized.ResolveResult}

/-- With a dispatch issued in this history, the first guard receipt
identifies the complete operation and descriptor, even though the guard
takes only the generation, claimant and assignment. -/
private theorem committed_iff {h : Hydra.Agent.Control.DispatchHandle}
    (issued : s.pendingDispatch h.key = some h.dispatch)
    (steps : ReflTransGen State.Step s t) (report : worker.Report h outcome r t) :
    r = .committed ↔ t.pendingDispatch h.key = some h.dispatch := by
  constructor
  · rintro rfl
    obtain ⟨dispatch, found, same⟩ := report.pending_dispatch
    have equal : dispatch.assignment = h.dispatch.assignment :=
      congrArg (fun id => id.2.2) same
    have latest := CompletionHistory.same_latest steps (k := h.key) (by
      simp [assignmentCount, State.pending_dispatch_authority _ _ issued,
        State.pending_dispatch_authority _ _ found, Authorized.Entry.assignment, equal])
    obtain ⟨_, op, expected, stored⟩ := GrantRecovery.State.pending_iff_record.mp issued
    exact GrantRecovery.State.pending_iff_record.mpr ⟨by rw [← equal]; exact t.pending_dispatch_authority _ found,
      latest.trans op, expected, State.records_survive_steps steps stored⟩
  · intro found
    have pending := t.pending_dispatch_authority _ found
    rcases Worker.Report.after_dispatch issued steps report with
      ⟨_, _, newer, older⟩ | ⟨committed, _⟩ | ⟨_, terminal, _⟩
    · simp [pending, Authorized.Entry.assignment] at newer
      exact False.elim (Nat.lt_irrefl _ (newer ▸ older))
    · exact committed
    · rw [pending] at terminal
      contradiction

/-- A report on a recovered grant can commit exactly while this same
dispatch is pending at the guard. Staleness instead means that assignment
has advanced, even if the new assignment has already resolved. The grant
itself still replays. This assumes the worker reported this handle and
does not justify its classification of the outcome. -/
public theorem recovered_report
    (recovered : recover store call x = .ok (.granted g) y)
    (reflects : ∀ answer, store.lookupGrantReceipt call.key call.operation call.request x =
      .ok answer y → s.lookupGrantReceipt call.key call.operation call.request = answer)
    (reachable : ReflTransGen State.Step State.empty s)
    (later : ReflTransGen State.Step s t)
    (report : worker.Report g.handle outcome r t) :
    t.grant call.key call.operation call.request =
      (.recorded (.granted g.handle.dispatch.assignment), t) ∧
    (r = .committed ↔ t.pendingDispatch g.handle.key = some g.handle.dispatch) ∧
    (r = .stale ↔ ∃ a, (t.authority g.handle.key).assignment = some a ∧
      g.handle.dispatch.assignment < a) := by
  obtain ⟨⟨_, _, _, issued, rest⟩, replay⟩ := recovered_issue recovered reflects reachable
  exact ⟨replay t later, committed_iff issued (rest.trans later) report,
    Worker.Report.stale_iff_replaced issued (rest.trans later) report⟩

/-- Two histories can agree on the entire guard input, yet assign unrelated
work. A successful grant lookup in one and guard in the other would permit
a commit for the wrong dispatch. Both histories start empty. -/
public theorem same_guard_different_dispatch :
    let k : Key := ⟨7, 3⟩
    let pending := (State.empty : Ledger).reserve k
    let before := (pending.grant k 10 ⟨21, none, "first"⟩).2
    let other := (pending.grant k 11 ⟨21, none, "second"⟩).2
    let h : Hydra.Agent.Control.DispatchHandle := ⟨k, ⟨10, 21, 0, "first"⟩⟩
    ReflTransGen State.Step State.empty before ∧
      ReflTransGen State.Step State.empty other ∧
      before.lookupGrantReceipt k h.dispatch.operation ⟨21, none, "first"⟩ =
        some (.recorded (.granted h.dispatch.assignment)) ∧
      before.pendingDispatch k = some h.dispatch ∧
      other.pendingDispatch k = some ⟨11, 21, 0, "second"⟩ ∧
      other.pendingDispatch k ≠ some h.dispatch ∧
      (other.resolve k h.dispatch.claimant h.dispatch.assignment .succeeded).1 = .committed ∧
      ¬ ReflTransGen State.Step before other := by
  intro k pending before other h
  have reserve : ReflTransGen State.Step State.empty pending := .single (.reserve _ _)
  refine ⟨reserve.tail (.grant _ k 10 ⟨21, none, "first"⟩),
    reserve.tail (.grant _ k 11 ⟨21, none, "second"⟩), rfl, rfl, rfl, ?_, rfl, ?_⟩
  · intro eq
    have bad : (11 : UInt64) = 10 := congrArg GrantRecovery.Dispatch.operation (Option.some.inj eq)
    contradiction
  · intro steps
    have recorded : before.records (k, 10) = some ⟨⟨21, none, "first"⟩, .granted 0⟩ := rfl
    have kept := State.records_survive_steps steps recorded
    have absent : other.records (k, 10) = none := rfl
    rw [absent] at kept
    contradiction

end Hydra.Controller.WorkerDispatch

namespace Hydra.Agent.ExecutionAuthority.CompletionHistory

open Hydra.Completion Hydra.Controller.WorkerDispatch Relation Hydra.WP

/-- Recover from the receipt alone, including after a hidden commit.
The adapter places the lookup, the installed worker guard and the read
in order in one evidenced history. The guard may confirm a prior decision.
There is no requirement that dispatch be pending at lookup time. -/
public theorem recovered_session {Output : Type}
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {worker : Worker UInt64 UInt64 String Output (Evidenced.Decision ByteArray)}
    {call : GrantProposal.Call UInt64 UInt64 String} {g : Grant}
    {classify : Except IO.Error Output → IO (Option (Evidenced.Decision ByteArray))}
    {bytes : ByteArray} {result : Authorized.ResolveResult}
    {answer : Evidenced.Observation ByteArray} {a b c d e f : World} {lookup cut : Ledger}
    (uses : worker.UsesExecutionAt g.handle store.execution)
    (recovered : recover store call a = .ok (.granted g) b)
    (proposal : worker.complete g.handle classify c = .ok (.proposed (.succeeded bytes) (.ok result)) d)
    (positive : result = .committed ∨ result = .alreadyCommitted)
    (read : store.read g.handle.key e = .ok answer f)
    (reachable : ReflTransGen Step Evidenced.State.empty lookup)
    (reflects : ∀ reply, store.lookupGrantReceipt call.key call.operation call.request a =
      .ok reply b → lookup.authority.lookupGrantReceipt call.key call.operation call.request = reply)
    (aligned : ∀ u, store.resolve g.handle.key g.handle.dispatch.claimant
      g.handle.dispatch.assignment (.succeeded bytes) u = .ok result d →
      store.read g.handle.key e = .ok answer f →
      ∃ before : Ledger,
        let guard := before.resolve g.handle.key g.handle.dispatch.claimant
          g.handle.dispatch.assignment (.succeeded bytes)
        ReflTransGen Step lookup before ∧ guard.1 = result ∧
        ReflTransGen Step guard.2 cut ∧ cut.read g.handle.key = answer) :
    answer = .terminal (.succeeded bytes) ∧
    completed cut g.handle.key = some (.completed g.handle (.succeeded bytes)) ∧
    cut.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment
      (.succeeded bytes) = (.alreadyCommitted, cut) ∧
    cut.authority.grant call.key call.operation call.request =
      (.recorded (.granted g.handle.dispatch.assignment), cut.authority) := by
  obtain ⟨⟨_, _, _, pending, prior⟩, replay⟩ :=
    recovered_issue recovered reflects (grants reachable)
  obtain ⟨_, _, _, u, _, _, _, _, guard⟩ := Worker.complete_proposed proposal
  obtain ⟨before, path, receipt, suffix, observed⟩ := aligned u (guard.call_at uses) read
  rw [← receipt] at positive
  obtain ⟨phase, recorded, retry⟩ :=
    confirmed_from_grant pending (prior.trans (grants path)) positive suffix
  have history := (path.tail (.resolve before g.handle.key g.handle.dispatch.claimant
    g.handle.dispatch.assignment (.succeeded bytes))).trans suffix
  exact ⟨observed.symm.trans recorded, phase, retry, replay _ (grants history)⟩

/-- The original grant and success bytes can both be visible with no
pending dispatch even when a successor committed the decision. Only the
first history confirms the original assignment on retry. -/
public theorem same_receipt_after_takeover (bytes : ByteArray) :
    let k : Key := ⟨5, 1⟩
    let request : GrantRecovery.Request UInt64 String := ⟨2, none, "compile"⟩
    let initial := (((Evidenced.State.empty : Ledger).reserve k).grant k 13 request).2
    let original := (initial.resolve k 2 0 (.succeeded bytes)).2
    let successor := (initial.grant k 14 ⟨2, some 0, "compile"⟩).2
    let later := (successor.resolve k 2 1 (.succeeded bytes)).2
    original.authority.lookupGrantReceipt k 13 request = some (.recorded (.granted 0)) ∧
    later.authority.lookupGrantReceipt k 13 request = some (.recorded (.granted 0)) ∧
    original.authority.pendingDispatch k = none ∧ later.authority.pendingDispatch k = none ∧
    original.read k = .terminal (.succeeded bytes) ∧ later.read k = .terminal (.succeeded bytes) ∧
    (original.resolve k 2 0 (.succeeded bytes)).1 = .alreadyCommitted ∧
    (later.resolve k 2 0 (.succeeded bytes)).1 = .stale ∧
    completed original k ≠ completed later k := by
  intro k request initial original successor later
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · rw [original.resolve_replay k 2 0 (.succeeded bytes) rfl rfl]
  · intro same
    change some (Hydra.Protocol.CompletionSession.Phase.completed
      (⟨k, ⟨13, 2, 0, "compile"⟩⟩ : Control.DispatchHandle) (Evidenced.Decision.succeeded bytes)) =
      some (.completed ⟨k, ⟨14, 2, 1, "compile"⟩⟩ (.succeeded bytes)) at same
    cases same

end Hydra.Agent.ExecutionAuthority.CompletionHistory
