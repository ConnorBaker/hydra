module

public import HydraWorker.WorkerDispatch
public import HydraWorker.WorkerDispatch.Grant
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraCompletionApi.ResourceReservation
public import HydraCompletionApi.ReservedEvidence
public import HydraAuthorityLaws.Execution.ExecutionSettlement
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.AuthorizedCompletion
public import HydraFoundationProof.WP
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraCompletionApi.Reserved
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraCompletionApi.Capacity
import all HydraAuthority.WorkerExecution

/-! Recovering an old grant and observing or reporting on it constrains the
history from empty and the interval between reads. A physical provider must
supply the common order, including unanswered effects, and authenticate the
worker and its observation. -/

namespace Hydra.Completion.GrantRecovery.State
open Relation
variable {Op Claimant Descriptor Work : Type*} [DecidableEq Op] [DecidableEq Claimant]
  [DecidableEq Work] [DecidableEq Descriptor] {s t state : State Op Claimant Work} {k key : Key}
  {d : Dispatch Op Claimant Work} {r : Record Claimant Work} {op : Op} {req : Request Claimant Descriptor}
  {a : Authorized.Assignment}

private theorem current_before (step : Step s t)
    (known : s.records (k, d.operation) = some r)
    (current : t.pendingDispatch k = some d) : s.pendingDispatch k = some d := by
  obtain ⟨pending, latest, expected, win⟩ := pending_iff_record.mp current
  suffices s.authority k = .pending (some d.assignment) ∧ s.latest k = some d.operation from
    pending_iff_record.mpr ⟨this.1, this.2, expected, known.trans ((records_survive_steps (.single step) known).symm.trans win)⟩
  cases step with
  | reserve key =>
    refine ⟨?_, latest⟩; cases h : s.authority key
    · by_cases eq : k = key <;> simp_all [State.reserve, Authorized.State.reserve]
    all_goals simpa [State.reserve, Authorized.State.reserve, h] using pending
  | resolve key _ _ _ =>
    unfold State.resolve at pending latest
    refine ⟨?_, by split at latest <;> (try split at latest) <;> exact latest⟩
    split at pending; · exact pending
    split at pending; swap; exact pending
    simp only [Prod.map, Authorized.State.resolve] at pending
    split at pending; · exact pending
    · split at pending; swap; exact pending
      by_cases same : k = key <;> simp_all
    · split at pending <;> exact pending
  | grant key op request =>
    cases h : s.records (key, op) with
    | some _ => simpa [grant, h] using And.intro pending latest
    | none =>
      simp only [grant, h, remember, Prod.map, id_eq, authority_assign_entry s.authority key k request.expected] at pending latest
      by_cases same : k = key
      · subst key; cases issued : (s.authority.assign k request.expected).1 with
        | none => simpa [issued] using And.intro pending latest
        | some _ => simp [issued] at latest; simp [← latest, h] at known
      · simpa [same, ite_apply] using And.intro pending latest

/-- Once this operation has a record, a later current dispatch for it
was already current. A competing grant cannot restore an old operation. -/
public theorem pending_of_later (path : ReflTransGen Step s t)
    (known : s.records (k, d.operation) = some r)
    (current : t.pendingDispatch k = some d) : s.pendingDispatch k = some d := by
  induction path with
  | refl => exact current
  | tail init step ih => exact ih (current_before step (records_survive_steps init known) current)

/-- A successful original comparison in a history from empty passed
through a state with that exact dispatch. It may since have been replaced
or resolved. The later state need no longer expose a pending dispatch. -/
public theorem issued_of_record {state : State Op Claimant Descriptor}
    (steps : ReflTransGen Step empty state)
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
      obtain ⟨earlier, lead, exactRecord, issued, middle⟩ := ih (prior.trans ((records_survive_steps (.single step) prior).symm.trans record))
      exact ⟨earlier, lead, exactRecord, issued, middle.tail step⟩
    | none =>
      refine ⟨after, path.tail step, record, ?_, .refl⟩
      cases step with
      | reserve => simp [reserve, prior] at record
      | resolve => unfold resolve at record; split at record <;> (try split at record) <;> simp [prior] at record
      | grant k operation request =>
        by_cases same : (key, op) = (k, operation)
        · cases Prod.mk.inj same; subst k operation
          have stored := before.fresh_grant_record key op request prior
          cases granted : (before.authority.assign key request.expected).1 with
          | none => simp [granted, record] at stored
          | some _ =>
            simp [granted, record] at stored; obtain ⟨rfl, rfl⟩ := stored
            exact before.fresh_grant_dispatch key op _ _ prior granted
        · unfold grant at record
          split at record <;> simp [remember, Semantics.WithReceipts.updateKey, same, prior] at record

omit [DecidableEq Op] [DecidableEq Work] in
private theorem record_of_lookup {state : State Op Claimant Descriptor}
    (seen : state.lookupGrantReceipt key op req = some (.recorded (.granted a))) :
    state.records (key, op) = some ⟨req, .granted a⟩ := by
  obtain ⟨⟨_, _⟩, found, classified⟩ := Option.map_eq_some_iff.mp seen
  unfold Record.classify at classified; split at classified; · contradiction
  split at classified; · cases classified; exact ‹req = _› ▸ found
  · contradiction

end Hydra.Completion.GrantRecovery.State

namespace Hydra.Controller.WorkerDispatch
open Completion ExecutionAuthority Hydra.Agent.ExecutionAuthority Relation Hydra.WP
open Completion.GrantRecovery (Dispatch State)
open Authorized.State (assignmentCount)
local notation "Ledger" => State UInt64 UInt64 String

section
variable {Context Principal Worker_ Work Resource : Type*} {p : Policy Context Principal Worker_ Work Resource}
  {first middle last s t : Ledger} {x y z : ExecutionAuthority.State Context}
  {call : GrantProposal.Call UInt64 UInt64 String} {g : Grant}

/-- The three successful reads on the current-dispatch branch of the named
consumer. At any intermediate cut a read of the winning operation and its
record must return the recovered dispatch. This uses the old receipt, the
later current held dispatch, and two histories sharing the initial assignment.
No conclusion about permission at launch follows. -/
public theorem recovered_interval (store : ResourceReservation.Store)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (g : Grant)
    (winner : Dispatch UInt64 UInt64 String)
    {s t a b u v : World}
    (recovered : recover store.authority call s = .ok (.granted g) t)
    (read : store.winnerWhileHeld g.handle.key g.handle.dispatch a = .ok (some winner) b)
    (dispatch : store.authority.dispatch g.handle.key u = .ok (some g.handle.dispatch) v)
    (lookup : ∀ answer, store.authority.lookupGrantReceipt call.key call.operation call.request s =
        .ok answer t → first.lookupGrantReceipt call.key call.operation call.request = answer)
    (joined : ∀ w, store.winnerWhileHeld g.handle.key g.handle.dispatch a = .ok (some w) b →
      middle.latest g.handle.key = some w.operation ∧
      ∃ expected, middle.records (g.handle.key, w.operation) =
        some ⟨⟨w.claimant, expected, w.descriptor⟩, .granted w.assignment⟩)
    (runnable : ∀ d, store.authority.dispatch g.handle.key u = .ok (some d) v →
      last.pendingDispatch g.handle.key = some d ∧
      (g.handle.key, d.assignment) ∈ z.reservation.held)
    (earlier : ReflTransGen State.Step first middle)
    (later : ReflTransGen State.Step middle last)
    (same : (x.authority g.handle.key).assignment = (first.authority g.handle.key).assignment)
    (before : ReflTransGen (ExecutionAuthority.Step p) x y)
    (after : ReflTransGen (ExecutionAuthority.Step p) y z) :
    winner = g.handle.dispatch ∧
    middle.pendingDispatch g.handle.key = some g.handle.dispatch ∧
    (g.handle.key, g.handle.dispatch.assignment) ∈ y.reservation.held := by
  obtain ⟨_, receipt, handle⟩ := (recover_iff ..).mp recovered
  obtain ⟨current, held⟩ := runnable _ dispatch
  have known : first.records (g.handle.key, g.handle.dispatch.operation) ≠ none := by
    rw [handle]; intro missing
    cases ((first.lookupGrantReceipt_eq_none_iff ..).mpr missing).symm.trans (lookup _ receipt)
  obtain ⟨_, stored⟩ := Option.ne_none_iff_exists'.mp known
  have atRead := State.pending_of_later later (State.records_survive_steps earlier stored) current
  have atStart := State.pending_of_later earlier stored atRead
  refine ⟨?_, atRead, by
    by_contra gone
    apply no_regrant p (g.handle.key, g.handle.dispatch.assignment) _ before gone after held
    exact same.trans (by rw [first.pending_dispatch_authority _ atStart]; rfl)⟩
  obtain ⟨_, latest, _, record⟩ := State.pending_iff_record.mp atRead
  obtain ⟨op, _, win⟩ := joined _ read
  rw [Option.some.inj (op.symm.trans latest), record] at win; cases winner; simp_all

/-- Without alignment, a grant ledger can already show the dispatch
while the execution history is still one grant behind. The hold at the
end then says nothing about the earlier cut, even with safe accounting. -/
public theorem lagging_assignment :
    let k : Key := ⟨101, 7⟩
    let request : GrantRecovery.Request UInt64 String := ⟨9, none, "out"⟩
    let d : Dispatch UInt64 UInt64 String := ⟨42, 9, 0, "out"⟩
    let pending : Ledger := State.empty.reserve k
    let granted := (pending.grant k d.operation request).2
    let policy : Policy Unit UInt64 UInt64 String Unit :=
      ⟨fun _ => (9, "out"), fun _ => 9, fun _ _ _ => True, fun _ _ _ => True,
       fun _ _ _ => True, fun _ _ => 1, fun _ _ => 1⟩
    let early : ExecutionAuthority.State Unit := ⟨⟨∅, ()⟩, pending.authority, fun _ => .settled⟩
    let attempt := (k, d.assignment)
    let late := early.install attempt none
    granted.lookupGrantReceipt k d.operation request = some (.recorded (.granted d.assignment)) ∧
      granted.pendingDispatch k = some d ∧ Safe policy early ∧ ExecutionAuthority.Step policy early late ∧
      (early.authority k).assignment ≠ (granted.authority k).assignment ∧
      attempt ∉ early.reservation.held ∧ attempt ∈ late.reservation.held := by
  intro k request d pending granted policy early attempt late
  refine ⟨rfl, rfl, ⟨fun r => by simp [early, Capacity.load, policy], fun a => by simp [early, WorkerExecution.Phase.holds]⟩,
    .grant _ _ _ rfl ((Admissible.iff ..).mpr ⟨by simp [early], trivial, trivial, fun r => by simp [early, Capacity.load, policy]⟩),
    by decide +revert, by simp [early], Finset.mem_insert_self ..⟩

end

variable {s t : Ledger} {call : GrantProposal.Call UInt64 UInt64 String} {g : Grant}

/-- Interpret a successful read-only recovery at a supplied reachable cut.
The original dispatch can be explained in the past. The exact grant can
still replay in every extension, even if it no longer permits a decision. -/
public theorem recovered_issue {Decision Read : Type}
    {store : ReservedStore UInt64 UInt64 String Decision Read} {x y : World}
    (recovered : recover store call x = .ok (.granted g) y)
    (reflects : ∀ answer, store.lookupGrantReceipt call.key call.operation call.request x =
      .ok answer y → s.lookupGrantReceipt call.key call.operation call.request = answer)
    (reachable : ReflTransGen State.Step State.empty s) :
    (∃ earlier, ReflTransGen State.Step State.empty earlier ∧
      earlier.records (call.key, call.operation) = some ⟨call.request, .granted g.handle.dispatch.assignment⟩ ∧
      earlier.pendingDispatch g.handle.key = some g.handle.dispatch ∧ ReflTransGen State.Step earlier s) ∧
    ∀ later, ReflTransGen State.Step s later →
      later.grant call.key call.operation call.request = (.recorded (.granted g.handle.dispatch.assignment), later) := by
  obtain ⟨a, read, handle⟩ := (recover_iff ..).mp recovered
  have record := GrantRecovery.State.record_of_lookup (reflects _ read); rw [handle]
  exact ⟨GrantRecovery.State.issued_of_record reachable record,
    fun _ path => GrantRecovery.State.replay _ _ _ _ _ (GrantRecovery.State.records_survive_steps path record)⟩

variable {Output : Type} {worker : Worker UInt64 UInt64 String Output} {outcome : Outcome} {r : Authorized.ResolveResult}

/-- With a dispatch issued in this history, the first guard receipt
identifies the complete operation and descriptor, even though the guard
takes only the generation, claimant and assignment. -/
private theorem committed_iff {h : Hydra.Agent.Control.DispatchHandle}
    (issued : s.pendingDispatch h.key = some h.dispatch) (steps : ReflTransGen State.Step s t) (report : worker.Report h outcome r t) :
    r = .committed ↔ t.pendingDispatch h.key = some h.dispatch := by
  constructor
  · rintro rfl; obtain ⟨dispatch, found, same⟩ := report.pending_dispatch
    have equal : dispatch.assignment = h.dispatch.assignment := congrArg (·.2.2) same
    have latest := CompletionHistory.same_latest steps (k := h.key) (by
      simp [assignmentCount, State.pending_dispatch_authority _ _ issued,
        State.pending_dispatch_authority _ _ found, Authorized.Entry.assignment, equal])
    obtain ⟨_, op, expected, stored⟩ := State.pending_iff_record.mp issued
    exact State.pending_iff_record.mpr ⟨equal ▸ t.pending_dispatch_authority _ found, latest.trans op, expected,
      State.records_survive_steps steps stored⟩
  · intro found; have pending := t.pending_dispatch_authority _ found
    rcases Worker.Report.after_dispatch issued steps report with ⟨_, _, newer, older⟩ | ⟨committed, _⟩ | ⟨_, terminal, _⟩
    · simp [pending, Authorized.Entry.assignment] at newer; exact False.elim (Nat.lt_irrefl _ (newer ▸ older))
    · exact committed
    · rw [pending] at terminal; contradiction

/-- A report on a recovered grant can commit exactly while this same
dispatch is pending at the guard. Staleness instead means that assignment
has advanced, even if the new assignment has already resolved. The grant
itself still replays. This assumes the worker reported this handle and
does not justify its classification of the outcome. -/
public theorem recovered_report {Decision Read : Type}
    {store : ReservedStore UInt64 UInt64 String Decision Read} {x y : World}
    (recovered : recover store call x = .ok (.granted g) y)
    (reflects : ∀ answer, store.lookupGrantReceipt call.key call.operation call.request x =
      .ok answer y → s.lookupGrantReceipt call.key call.operation call.request = answer)
    (reachable : ReflTransGen State.Step State.empty s) (later : ReflTransGen State.Step s t)
    (report : worker.Report g.handle outcome r t) :
    t.grant call.key call.operation call.request = (.recorded (.granted g.handle.dispatch.assignment), t) ∧
    (r = .committed ↔ t.pendingDispatch g.handle.key = some g.handle.dispatch) ∧
    (r = .stale ↔ ∃ a, (t.authority g.handle.key).assignment = some a ∧ g.handle.dispatch.assignment < a) := by
  obtain ⟨⟨_, _, _, issued, rest⟩, replay⟩ := recovered_issue recovered reflects reachable
  exact ⟨replay t later, committed_iff issued (rest.trans later) report, Worker.Report.stale_iff_replaced issued (rest.trans later) report⟩

/-- Two histories can agree on the entire guard input, yet assign unrelated
work. A successful grant lookup in one and guard in the other would permit
a commit for the wrong dispatch. Both histories start empty. -/
public theorem same_guard_different_dispatch :
    let k : Key := ⟨7, 3⟩
    let pending := (State.empty : Ledger).reserve k
    let before := (pending.grant k 10 ⟨21, none, "first"⟩).2
    let other := (pending.grant k 11 ⟨21, none, "second"⟩).2
    let h : Hydra.Agent.Control.DispatchHandle := ⟨k, ⟨10, 21, 0, "first"⟩⟩
    ReflTransGen State.Step State.empty before ∧ ReflTransGen State.Step State.empty other ∧
      before.lookupGrantReceipt k h.dispatch.operation ⟨21, none, "first"⟩ = some (.recorded (.granted h.dispatch.assignment)) ∧
      before.pendingDispatch k = some h.dispatch ∧ other.pendingDispatch k = some ⟨11, 21, 0, "second"⟩ ∧
      other.pendingDispatch k ≠ some h.dispatch ∧ (other.resolve k h.dispatch.claimant h.dispatch.assignment .succeeded).1 = .committed ∧
      ¬ ReflTransGen State.Step before other := by
  intro k pending before other h; have reserve : ReflTransGen State.Step State.empty pending := .single (.reserve _ _)
  refine ⟨reserve.tail (.grant _ k 10 ⟨21, none, "first"⟩), reserve.tail (.grant _ k 11 ⟨21, none, "second"⟩), rfl, rfl, rfl, by decide, rfl, fun steps => ?_⟩
  have kept := State.records_survive_steps steps (rfl : before.records (k, 10) = some ⟨⟨21, none, "first"⟩, .granted 0⟩)
  rw [show other.records (k, 10) = none from rfl] at kept; contradiction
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
    {bytes : ByteArray} {result : Authorized.ResolveResult} {answer : Evidenced.Observation ByteArray}
    {a b c d e f : World} {lookup cut : Ledger}
    (uses : worker.UsesExecutionAt g.handle store.execution) (recovered : recover store call a = .ok (.granted g) b)
    (proposal : worker.complete g.handle classify c = .ok (.proposed (.succeeded bytes) (.ok result)) d)
    (positive : result = .committed ∨ result = .alreadyCommitted) (read : store.read g.handle.key e = .ok answer f)
    (reachable : ReflTransGen Step Evidenced.State.empty lookup)
    (reflects : ∀ reply, store.lookupGrantReceipt call.key call.operation call.request a =
      .ok reply b → lookup.authority.lookupGrantReceipt call.key call.operation call.request = reply)
    (aligned : ∀ u, store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded bytes) u = .ok result d →
      store.read g.handle.key e = .ok answer f → ∃ before : Ledger,
        let guard := before.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded bytes)
        ReflTransGen Step lookup before ∧ guard.1 = result ∧ ReflTransGen Step guard.2 cut ∧ cut.read g.handle.key = answer) :
    answer = .terminal (.succeeded bytes) ∧ completed cut g.handle.key = some (.completed g.handle (.succeeded bytes)) ∧
    cut.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment (.succeeded bytes) = (.alreadyCommitted, cut) ∧
    cut.authority.grant call.key call.operation call.request = (.recorded (.granted g.handle.dispatch.assignment), cut.authority) := by
  obtain ⟨⟨_, _, _, pending, prior⟩, replay⟩ := recovered_issue recovered reflects (grants reachable)
  obtain ⟨_, _, _, u, _, _, _, _, guard⟩ := Worker.complete_proposed proposal
  obtain ⟨before, path, receipt, suffix, observed⟩ := aligned u (guard.call_at uses) read
  obtain ⟨phase, recorded, retry⟩ := confirmed_from_grant pending (prior.trans (grants path)) (receipt ▸ positive) suffix
  exact ⟨observed.symm.trans recorded, phase, retry, replay _ (grants ((path.tail (.resolve ..)).trans suffix))⟩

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
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, original.resolve_replay k 2 0 (.succeeded bytes) rfl rfl ▸ rfl, rfl, fun same => by cases same⟩
end Hydra.Agent.ExecutionAuthority.CompletionHistory
