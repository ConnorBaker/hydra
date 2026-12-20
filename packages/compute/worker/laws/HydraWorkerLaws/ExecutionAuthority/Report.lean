module

public import HydraWorker.ExecutionAuthority.Completion
public import HydraAuthoritySession.Execution.Protocol.CompletionSession
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.AuthorizedCompletion
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion
public import HydraWorkerLaws.ExecutionAuthority.Completion

/-! One ordinary worker report, and a later proposal for the same generation.
Only the guard's key, claimant and assignment identify a report here. -/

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
  obtain ⟨_, _, _, _, _, _, _, _, guard⟩ := complete_proposed called
  exact interpret _ (guard.call_at installed)

public theorem keep {k : Key} {a : Authorized.Assignment}
    (terminal : s.authority k = .terminal a d) (steps : Relation.ReflTransGen State.Step s t) :
    t.authority k = .terminal a d ∧ t.latest k = s.latest k := by
  induction steps with
  | refl => exact ⟨terminal, rfl⟩
  | @tail mid _ _ step ih =>
    obtain ⟨atKey, latest⟩ := ih
    cases step with
    | reserve key =>
      by_cases eq : k = key
      · subst key; simp [State.reserve, Authorized.State.reserve, atKey, latest]
      · cases found : mid.authority key <;> simp [State.reserve, Authorized.State.reserve, found, atKey, latest, eq]
    | grant key op request =>
      unfold State.grant; split
      · by_cases eq : k = key
        · subst key; simp [GrantRecovery.State.remember, Authorized.State.assign, atKey, latest]
        · simp only [Prod.map_snd, id_eq, GrantRecovery.State.remember]
          refine ⟨by rw [GrantRecovery.State.authority_assign_entry]; simp [eq, atKey], ?_⟩
          split <;> simp [eq, latest]
      · exact ⟨atKey, latest⟩
    | resolve key who assignment result =>
      have unchanged : (mid.authority.resolve key assignment result).2 k = .terminal a d := by
        by_cases eq : k = key
        · subst key; simp [Authorized.State.resolve, atKey]; split <;> exact atKey
        · unfold Authorized.State.resolve; split <;> (try split) <;> simp [atKey, Function.update_of_ne eq]
      unfold State.resolve; split <;> (try split) <;> simp [unchanged, atKey, latest]

private def winner (s : Ledger) (h : DispatchHandle) : Prop :=
  (s.currentRecord h.key).map (fun (_, row) => (row.request.claimant, row.receipt)) =
    some (h.dispatch.claimant, .granted h.dispatch.assignment)

private theorem committed_authority {s : Ledger} {h : DispatchHandle} {d : Outcome}
    (ok : (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).1 = .committed) :
    s.authority h.key = .pending (some h.dispatch.assignment) ∧ winner s h ∧
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2.authority h.key =
        .terminal h.dispatch.assignment d ∧
      winner (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2 h := by
  have won : winner s h := by
    by_contra absent; unfold winner at absent
    cases known : s.authority h.key <;> simp [State.resolve, known, absent] at ok
  unfold winner at won
  have active : s.authority h.key = .pending (some h.dispatch.assignment) := by
    cases known : s.authority h.key with
    | unknown => simp [State.resolve, known] at ok
    | pending assigned =>
      by_cases same : some h.dispatch.assignment = assigned
      · exact same ▸ rfl
      · simp [State.resolve, known, won, Authorized.State.resolve, same] at ok
    | terminal _ _ => simp [State.resolve, known, won, Authorized.State.resolve] at ok; split_ifs at ok
  have eqRes : (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2 =
      { s with authority := Function.update s.authority h.key (.terminal h.dispatch.assignment d) } := by
    unfold State.resolve; rw [ite_eq_left won]; simp [Authorized.State.resolve, active]
  exact ⟨active, won, by simp [eqRes], by rw [eqRes]; exact won⟩

private theorem pending (first : worker.Report h d .committed s) :
    s.authority h.key = .pending (some h.dispatch.assignment) ∧ winner s h :=
  let ⟨a, w, _⟩ := committed_authority first.guarded; ⟨a, w⟩

private theorem retained (first : worker.Report h d .committed s)
    (steps : Relation.ReflTransGen State.Step
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2 t) :
    t.authority h.key = .terminal h.dispatch.assignment d ∧ winner t h := by
  obtain ⟨terminal, bound⟩ := (committed_authority first.guarded).2.2
  obtain ⟨last, latest⟩ := keep terminal steps
  refine ⟨last, ?_⟩
  unfold winner GrantRecovery.State.currentRecord at bound ⊢
  rw [latest]
  split at bound
  · contradiction
  · rename_i operation _
    cases stored : (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2.records
        (h.key, operation) with
    | none => simp [stored] at bound
    | some row =>
      rw [State.records_survive_steps steps stored]
      rwa [stored] at bound

/-- The guard checks these three fields. The dispatch operation and descriptor
must be checked before the report reaches this interface. -/
@[expose] public def identity (h : DispatchHandle) : Key × UInt64 × Authorized.Assignment :=
  (h.key, h.dispatch.claimant, h.dispatch.assignment)

/-- The first decision requires a pending dispatch with this session
identity. Its operation and descriptor need not have been passed to the guard. -/
public theorem pending_dispatch (first : worker.Report h d .committed s) :
    ∃ dispatch, s.pendingDispatch h.key = some dispatch ∧
      identity ⟨h.key, dispatch⟩ = identity h := by
  obtain ⟨before, won⟩ := first.pending
  unfold winner at won
  cases current : s.currentRecord h.key with
  | none => simp [current] at won
  | some pair =>
    obtain ⟨op, row⟩ := pair
    simp [current] at won
    simp [State.pendingDispatch, before, current, identity, won.1, won.2]

/-- Once a successor assignment has been observed, an older worker report
must be stale, even if the successor has since committed the same outcome. -/
public theorem superseded {assignment : Authorized.Assignment}
    (later : worker.Report h d r t) (steps : Relation.ReflTransGen State.Step s t)
    (observed : (s.authority h.key).assignment = some assignment)
    (older : h.dispatch.assignment < assignment) :
    r = .stale ∧ t.resolve h.key h.dispatch.claimant h.dispatch.assignment d = (.stale, t) := by
  have stale := Authorized.State.stale_through_steps
    (State.authority_steps steps) _ observed older d
  rw [← later.guarded]
  cases known : t.authority h.key with
  | unknown => simp [Authorized.State.resolve, known] at stale
  | _ =>
    simp [State.resolve, known, stale]

/-- A successful first call fixes the assignment and outcome through all
later reservations, grants and reports. A subsequent call cannot commit again.
Another claimant or assignment is stale, even when the outcome agrees. -/
public theorem retry (first : worker.Report h d .committed s)
    (later : other.Report g e r t) (same : g.key = h.key)
    (steps : Relation.ReflTransGen State.Step
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2 t) :
    t.authority h.key = .terminal h.dispatch.assignment d ∧
    t.resolve g.key g.dispatch.claimant g.dispatch.assignment e =
      (r, t) ∧
    r = if identity g = identity h then
      if e = d then .alreadyCommitted else .conflict
    else .stale := by
  obtain ⟨last, bound⟩ := first.retained steps
  refine ⟨last, ?_⟩
  unfold winner at bound
  rw [← later.guarded]
  by_cases claimant : g.dispatch.claimant = h.dispatch.claimant <;>
    by_cases assignment : g.dispatch.assignment = h.dispatch.assignment <;>
    simp [identity, same, State.resolve, last, bound, Authorized.State.resolve, claimant, assignment,
      eq_comm (a := h.dispatch.claimant), eq_comm (a := h.dispatch.assignment)]

/-- Replaying agreement identifies a message for the issued session. It
observes the terminal phase, with no new transition from that phase. -/
public theorem session (first : worker.Report h d .committed s)
    (later : other.Report g e r t) (same : g.key = h.key)
    (steps : Relation.ReflTransGen State.Step
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2 t) :
    t.authority.read h.key = .terminal d ∧ t.pendingDispatch h.key = none ∧
    ∃ dispatch, s.pendingDispatch h.key = some dispatch ∧
      (r = .alreadyCommitted ↔
        Step (.assigned (identity ⟨h.key, dispatch⟩)) (.completed (identity g) e) ∧ e = d) ∧
      ¬ Path (.completed (identity h) d) (.completed (identity g) e) := by
  obtain ⟨dispatch, issued, matched⟩ := first.pending_dispatch
  obtain ⟨recorded, _, receipt⟩ := first.retry later same steps
  refine ⟨?_, ?_, dispatch, issued, ?_, terminal_has_no_path _ _ _⟩
  · simp [Authorized.State.read, Authorized.State.history, History.read, recorded, Authorized.Entry.observe]
  · simp [State.pendingDispatch, recorded]
  rw [matched, receipt]
  constructor
  · intro accepted
    split_ifs at accepted
    rename_i agreed equal
    exact ⟨by rw [agreed]; exact ⟨.complete ..⟩, equal⟩
  · rintro ⟨⟨msg⟩, rfl⟩
    simp [completion_keeps_identity msg]

/-- A guard identity does not identify the operation or descriptor, even
when comparing with a pending dispatch in a reachable history. -/
public theorem other_work :
    let h : DispatchHandle := ⟨⟨7, 3⟩, ⟨10, 21, 0, "first"⟩⟩
    let g : DispatchHandle := ⟨h.key, ⟨11, 21, 0, "other"⟩⟩
    let ledger := ((State.empty : Ledger).reserve h.key).grant h.key 10 ⟨21, none, "first"⟩
    ledger.2.pendingDispatch h.key = some h.dispatch ∧
      h.dispatch.operation ≠ g.dispatch.operation ∧ h.dispatch.descriptor ≠ g.dispatch.descriptor ∧
      identity h = identity g ∧
      (ledger.2.resolve g.key g.dispatch.claimant g.dispatch.assignment .succeeded).1 = .committed := by
  exact ⟨rfl, by decide, by decide, rfl, rfl⟩

end Report
end Hydra.Agent.ExecutionAuthority.Worker
