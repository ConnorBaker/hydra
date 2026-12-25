module

public import HydraWorker.WorkerDispatch
public import HydraWorker.WorkerDispatch.Grant
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraCompletionApi.ResourceReservation
public import HydraCompletionApi.ReservedEvidence
public import HydraAuthorityLaws.Execution.ExecutionAuthority
public import HydraAuthorityLaws.Execution.GrantRecovery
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
    · by_cases eq : k = key <;> simp_all [StateOf.reserve, Authorized.StateOf.reserve]
    all_goals simpa [StateOf.reserve, Authorized.StateOf.reserve, h] using pending
  | resolve key _ _ _ =>
    unfold State.resolve StateOf.resolve at pending latest
    refine ⟨?_, by split at latest <;> (try split at latest) <;> exact latest⟩
    split at pending; · exact pending
    split at pending; swap; exact pending
    simp only [Prod.map, Authorized.StateOf.resolve] at pending
    split at pending; · exact pending
    · split at pending; swap; exact pending
      by_cases same : k = key <;> simp_all
    · split at pending <;> exact pending
  | grant key op request =>
    cases h : s.records (key, op) with
    | some _ => simpa [StateOf.grant, h] using And.intro pending latest
    | none =>
      simp only [StateOf.grant, h, StateOf.remember, Prod.map, id_eq, authority_assign_entry s.authority key k request.expected] at pending latest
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
      | reserve => simp [StateOf.reserve, prior] at record
      | resolve => unfold State.resolve StateOf.resolve at record; split at record <;> (try split at record) <;> simp [prior] at record
      | grant k operation request =>
        by_cases same : (key, op) = (k, operation)
        · cases Prod.mk.inj same; subst k operation
          have stored := before.fresh_grant_record key op request prior
          cases granted : (before.authority.assign key request.expected).1 with
          | none => simp [granted, record] at stored
          | some _ =>
            simp [granted, record] at stored; obtain ⟨rfl, rfl⟩ := stored
            exact before.fresh_grant_dispatch key op _ _ prior granted
        · unfold State.grant StateOf.grant at record
          split at record <;> simp [StateOf.remember, Semantics.WithReceipts.updateKey, same, prior] at record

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
      simp [Authorized.StateOf.assignmentCount, State.pending_dispatch_authority _ _ issued,
        State.pending_dispatch_authority _ _ found, Authorized.EntryOf.assignment, equal])
    obtain ⟨_, op, expected, stored⟩ := State.pending_iff_record.mp issued
    exact State.pending_iff_record.mpr ⟨equal ▸ t.pending_dispatch_authority _ found, latest.trans op, expected,
      State.records_survive_steps steps stored⟩
  · intro found; have pending := t.pending_dispatch_authority _ found
    rcases Worker.Report.after_dispatch issued steps report with ⟨_, _, newer, older⟩ | ⟨committed, _⟩ | ⟨_, terminal, _⟩
    · simp [pending, Authorized.EntryOf.assignment] at newer; exact False.elim (Nat.lt_irrefl _ (newer ▸ older))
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

end Hydra.Controller.WorkerDispatch

namespace Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Completion Hydra.Controller.WorkerDispatch Relation Hydra.WP

end Hydra.Agent.ExecutionAuthority.CompletionHistory
