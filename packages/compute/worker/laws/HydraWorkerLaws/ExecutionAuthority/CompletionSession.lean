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

namespace Hydra.Completion.GrantRecovery.State
variable {Op Claimant Work : Type*} {s : State Op Claimant Work} {k : Key} {d : Dispatch Op Claimant Work}

public theorem pending_iff_record :
    s.pendingDispatch k = some d ↔ s.authority k = .pending (some d.assignment) ∧
      s.latest k = some d.operation ∧ ∃ expected, s.records (k, d.operation) =
        some ⟨⟨d.claimant, expected, d.descriptor⟩, .granted d.assignment⟩ := by
  constructor
  · intro current; unfold GrantRecovery.State.pendingDispatch GrantRecovery.StateOf.pendingDispatch at current
    split at current; swap; contradiction
    rename_i _ _ record auth latest; split at current; swap; contradiction
    rename_i win; cases current; refine ⟨auth, ?_⟩; unfold GrantRecovery.StateOf.currentRecord at latest
    split at latest; contradiction
    rename_i h; simp at latest; obtain ⟨found, rfl⟩ := latest; exact ⟨h, record.request.expected, by simp [found, ← win]⟩
  · rintro ⟨pending, latest, _, stored⟩; simp [GrantRecovery.StateOf.pendingDispatch, GrantRecovery.StateOf.currentRecord, pending, latest, stored]
end Hydra.Completion.GrantRecovery.State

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

open Authorized.State (assignmentCount assignmentCount_le_of_steps)

private theorem same_latest {p q : Ledger}
    (steps : Relation.ReflTransGen State.Step p q)
    (same : assignmentCount p.authority k = assignmentCount q.authority k) :
    q.latest k = p.latest k := by
  induction steps with
  | refl => rfl
  | @tail before after prior step ih =>
  have eq := Nat.le_antisymm (assignmentCount_le_of_steps (GrantRecovery.State.authority_steps prior) k)
    ((assignmentCount_le_of_steps (GrantRecovery.State.authority_steps (.single step)) k).trans_eq same.symm)
  rw [← ih eq]; have equal := eq.symm.trans same
  cases step with
  | reserve => rfl
  | resolve => unfold GrantRecovery.State.resolve GrantRecovery.StateOf.resolve; split <;> (try split) <;> rfl
  | grant target op req =>
    unfold GrantRecovery.State.grant GrantRecovery.StateOf.grant at equal ⊢; split <;> try rfl
    simp only [Prod.map, id_eq, GrantRecovery.StateOf.remember] at equal ⊢; split
    · rename_i accepted; by_cases key : k = target
      · subst target; cases entry : before.authority k <;> simp [Authorized.StateOf.assign, entry] at accepted
        rename_i current; split at accepted
        · cases current <;> simp [Authorized.StateOf.assignmentCount, Authorized.StateOf.assign, *, Authorized.EntryOf.assignment] at equal
        · contradiction
      · exact ite_eq_right key
    · rfl

public theorem keep {k : Key} {a : Authorized.Assignment}
    (terminal : s.authority k = .terminal a d) (steps : Relation.ReflTransGen State.Step s t) :
    t.authority k = .terminal a d ∧ t.latest k = s.latest k := by
  have kept := Authorized.State.terminal_survives_steps (State.authority_steps steps) terminal
  exact ⟨kept, same_latest steps (by simp [Authorized.StateOf.assignmentCount, terminal, kept, Authorized.EntryOf.assignment])⟩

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
    cases known : s.authority h.key <;> simp [GrantRecovery.StateOf.resolve, known, absent] at ok
  have active : s.authority h.key = .pending (some h.dispatch.assignment) := by
    unfold winner at won
    cases known : s.authority h.key with
    | unknown => simp [GrantRecovery.StateOf.resolve, known] at ok
    | pending assigned =>
      by_cases same : some h.dispatch.assignment = assigned
      · exact same ▸ rfl
      · simp [GrantRecovery.StateOf.resolve, known, won, Authorized.StateOf.resolve, same] at ok
    | terminal _ _ => simp [GrantRecovery.StateOf.resolve, known, won, Authorized.StateOf.resolve] at ok; split_ifs at ok
  have eqRes : (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2 =
      { s with authority := Function.update s.authority h.key (.terminal h.dispatch.assignment d) } := by
    unfold winner at won; simp [GrantRecovery.StateOf.resolve, active, won, Authorized.StateOf.resolve]
  exact ⟨active, won, by simp [eqRes], by rw [eqRes]; exact won⟩

private theorem pending (first : worker.Report h d .committed s) :
    s.authority h.key = .pending (some h.dispatch.assignment) ∧ winner s h :=
  let ⟨a, w, _⟩ := committed_authority first.guarded; ⟨a, w⟩

private theorem retained (first : worker.Report h d .committed s)
    (steps : Relation.ReflTransGen State.Step
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment d).2 t) :
    t.authority h.key = .terminal h.dispatch.assignment d ∧ winner t h := by
  obtain ⟨terminal, bound⟩ := (committed_authority first.guarded).2.2
  obtain ⟨last, latest⟩ := keep terminal steps; refine ⟨last, ?_⟩
  unfold winner GrantRecovery.State.currentRecord GrantRecovery.StateOf.currentRecord at bound ⊢; rw [latest]; split at bound; · contradiction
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
  cases current : s.currentRecord h.key <;> simp_all [GrantRecovery.StateOf.pendingDispatch, identity]

/-- Once a successor assignment has been observed, an older worker report
must be stale, even if the successor has since committed the same outcome. -/
public theorem superseded {assignment : Authorized.Assignment}
    (later : worker.Report h d r t) (steps : Relation.ReflTransGen State.Step s t)
    (observed : (s.authority h.key).assignment = some assignment)
    (older : h.dispatch.assignment < assignment) :
    r = .stale ∧ t.resolve h.key h.dispatch.claimant h.dispatch.assignment d = (.stale, t) := by
  have stale := Authorized.State.stale_through_steps (State.authority_steps steps) _ observed older d
  rw [← later.guarded]; cases known : t.authority h.key with
  | unknown => simp [Authorized.StateOf.resolve, known] at stale
  | _ => simp [GrantRecovery.StateOf.resolve, known, stale]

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
    simp [identity, same, GrantRecovery.StateOf.resolve, last, bound, Authorized.StateOf.resolve, claimant, assignment,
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
  refine ⟨by simp [Authorized.StateOf.read, Authorized.StateOf.history, HistoryOf.read, recorded, Authorized.EntryOf.observe],
    by simp [GrantRecovery.StateOf.pendingDispatch, recorded], dispatch, issued, ?_, terminal_has_no_path _ _ _⟩
  rw [matched, receipt]
  exact ⟨fun a => by split_ifs at a; rename_i eq1 eq2; exact ⟨eq1 ▸ ⟨.complete ..⟩, eq2⟩,
    fun ⟨⟨msg⟩, h⟩ => by subst h; simp [completion_keeps_identity msg]⟩

-- Without a newer assignment, the original grant still binds the claimant,
-- even when a terminal decision has removed the pending dispatch.
private theorem original (issued : s.pendingDispatch h.key = some h.dispatch)
    (steps : Relation.ReflTransGen State.Step s t) (current : (t.authority h.key).assignment = some h.dispatch.assignment) :
    winner t h := by
  obtain ⟨pending, latest_s, _, stored⟩ := GrantRecovery.State.pending_iff_record.mp issued
  have latest := same_latest steps (k := h.key) (by
    dsimp only [Authorized.EntryOf.assignment] at current; simp [Authorized.StateOf.assignmentCount, current, pending, Authorized.EntryOf.assignment])
  simp [winner, GrantRecovery.StateOf.currentRecord, latest, latest_s, State.records_survive_steps steps stored]

/-- A report for an issued handle either finds a replacement, commits the
pending assignment, or compares against its terminal decision. Intervening
steps can include guard calls whose replies never reached the worker. -/
public theorem after_dispatch (issued : s.pendingDispatch h.key = some h.dispatch)
    (steps : Relation.ReflTransGen State.Step s t) (later : worker.Report h d r t) :
    (r = .stale ∧ ∃ a, (t.authority h.key).assignment = some a ∧ h.dispatch.assignment < a) ∨
    (r = .committed ∧ t.authority h.key = .pending (some h.dispatch.assignment)) ∨
    (∃ e, t.authority h.key = .terminal h.dispatch.assignment e ∧ r = if d = e then .alreadyCommitted else .conflict) := by
  have bound := assignmentCount_le_of_steps (State.authority_steps steps) h.key
  unfold Authorized.State.assignmentCount Authorized.StateOf.assignmentCount at bound; rw [State.pending_dispatch_authority _ _ issued] at bound
  change h.dispatch.assignment + 1 ≤ _ at bound
  cases found : (t.authority h.key).assignment with
  | none => simp [found] at bound
  | some a =>
    simp [found] at bound; rcases Nat.lt_or_eq_of_le bound with older | same
    · exact .inl ⟨(later.superseded .refl found older).1, a, rfl, older⟩
    subst a; have won := original issued steps found; unfold winner at won; rw [← later.guarded]
    cases entry : t.authority h.key <;> simp [entry, Authorized.EntryOf.assignment] at found <;>
      simp [GrantRecovery.StateOf.resolve, entry, won, found, Authorized.StateOf.resolve]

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
variable {s t : Ledger} {h : DispatchHandle} {k : Key} {a : Authorized.Assignment} {who : UInt64} {bytes : ByteArray}

private theorem grants (steps : Relation.ReflTransGen Step s t) :
    Relation.ReflTransGen GrantRecovery.State.Step s.authority t.authority := by
  induction steps with
  | refl => exact .refl
  | @tail s _ _ step ih =>
    cases step with
    | reserve key =>
      have hres := s.authority_reserve key
      rw [hres]; exact ih.tail (.reserve s.authority key)
    | grant key op req =>
      have hgr := congrArg Prod.snd (s.authority_grant key op req)
      simp only [Prod.map, id_eq] at hgr
      rw [hgr]; exact ih.tail (.grant s.authority key op req)
    | resolve key claimant n d => rw [Evidenced.State.resolve_forget]; exact ih.tail (.resolve s.authority key claimant n d.status)

open Authorized.State (assignmentCount assignmentCount_le_of_steps)
private theorem same_latest {p q : GrantRecovery.State UInt64 UInt64 String}
    (steps : Relation.ReflTransGen GrantRecovery.State.Step p q)
    (same : assignmentCount p.authority k = assignmentCount q.authority k) : q.latest k = p.latest k := Worker.Report.same_latest steps same

private theorem accepted
    (positive : (s.resolve k who a (.succeeded bytes)).1 = .committed ∨
      (s.resolve k who a (.succeeded bytes)).1 = .alreadyCommitted) :
    (s.resolve k who a (.succeeded bytes)).2.authority.authority k = .terminal a .succeeded := by
  have hread := positive_read positive
  have hstatus := (s.resolve k who a (.succeeded bytes)).2.read_status k
  rw [hread] at hstatus
  cases e : s.raw.authority k with
  | unknown =>
    simp [Evidenced.State.resolve, GrantRecovery.StateOf.resolve, e] at positive
  | pending current =>
    by_cases eligible :
        (s.raw.currentRecord k).map (fun (_, r) => (r.request.claimant, r.receipt)) =
          some (who, .granted a)
    · have hcomm : (s.raw.resolve k who a (.succeeded bytes)).1 = .committed ∨
          (s.raw.resolve k who a (.succeeded bytes)).1 = .alreadyCommitted := positive
      simp only [GrantRecovery.StateOf.resolve, e, eligible, ↓reduceIte, Prod.map, id_eq,
        Authorized.StateOf.resolve] at hcomm
      by_cases auth : some a = current
      · simp [Evidenced.State.resolve, GrantRecovery.StateOf.resolve,
          Evidenced.State.authority, GrantRecovery.StateOf.map, Authorized.StateOf.map,
          Authorized.StateOf.resolve, e, eligible, auth, Authorized.EntryOf.map,
          Evidenced.Decision.status]
      · simp [auth] at hcomm
    · simp [Evidenced.State.resolve, GrantRecovery.StateOf.resolve, e, eligible] at positive
  | terminal assigned recorded =>
    by_cases eligible :
        (s.raw.currentRecord k).map (fun (_, r) => (r.request.claimant, r.receipt)) =
          some (who, .granted a)
    · have hcomm : (s.raw.resolve k who a (.succeeded bytes)).1 = .committed ∨
          (s.raw.resolve k who a (.succeeded bytes)).1 = .alreadyCommitted := positive
      simp only [GrantRecovery.StateOf.resolve, e, eligible, ↓reduceIte, Prod.map, id_eq,
        Authorized.StateOf.resolve] at hcomm
      by_cases auth : a = assigned
      · subst a
        by_cases same : Evidenced.Decision.succeeded bytes = recorded
        · subst recorded
          simp [Evidenced.State.resolve, GrantRecovery.StateOf.resolve,
            Evidenced.State.authority, GrantRecovery.StateOf.map, Authorized.StateOf.map,
            Authorized.StateOf.resolve, e, eligible, Authorized.EntryOf.map,
            Evidenced.Decision.status]
        · simp [same] at hcomm
      · simp [auth] at hcomm
    · simp [Evidenced.State.resolve, GrantRecovery.StateOf.resolve, e, eligible] at positive

/-- Recover the terminal session from the authority's winning grant and
decision. Physical retention and execution are outside this projection. -/
public def completed (state : Ledger) (key : Key) :
    Option (Protocol.CompletionSession.Phase DispatchHandle (Evidenced.Decision ByteArray)) := do
  let .terminal decision := state.read key | none
  let op ← state.authority.latest key
  let record ← state.authority.records (key, op)
  let .granted assignment := record.receipt | none
  guard (state.authority.authority key = .terminal assignment decision.status)
  return .completed ⟨key, GrantRecovery.Dispatch.mk op record.request.claimant assignment record.request.descriptor⟩ decision

private theorem confirmed_from_grant {first : GrantRecovery.State UInt64 UInt64 String}
    (pending : first.pendingDispatch h.key = some h.dispatch)
    (prefixSteps : Relation.ReflTransGen GrantRecovery.State.Step first s.authority)
    (positive : (s.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).1 = .committed ∨
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).1 = .alreadyCommitted)
    (suffix : Relation.ReflTransGen Step (s.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).2 t) :
    completed t h.key = some (.completed h (.succeeded bytes)) ∧ t.read h.key = .terminal (.succeeded bytes) ∧
      t.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) = (.alreadyCommitted, t) := by
  have assigned := first.pending_dispatch_authority h.key pending
  obtain ⟨decided, _⟩ := Worker.Report.keep (accepted positive) (grants suffix)
  have history := prefixSteps.trans (grants (suffix.head (.resolve s h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes))))
  have latest := same_latest history (k := h.key) (by simp [Authorized.StateOf.assignmentCount, assigned, decided, Authorized.EntryOf.assignment])
  have seen := retained suffix (positive_read positive)
  obtain ⟨_, original, _, stored⟩ := GrantRecovery.State.pending_iff_record.mp pending
  have kept := GrantRecovery.State.records_survive_steps history stored; rw [original] at latest
  exact ⟨by simp [completed, seen, latest, kept, decided, Evidenced.Decision.status, guard], seen,
    t.resolve_replay _ _ _ _ (by simp [Evidenced.Decision.status, GrantRecovery.StateOf.resolve, decided,
      GrantRecovery.StateOf.currentRecord, latest, kept, Authorized.StateOf.resolve]) seen⟩

/-- A pending dispatch and a successful guard in the same history fix the
entire terminal session. The same guarded retry confirms without mutation. -/
public theorem confirmed {first : Ledger}
    (pending : first.authority.pendingDispatch h.key = some h.dispatch) (prefixSteps : Relation.ReflTransGen Step first s)
    (positive : (s.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).1 = .committed ∨
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).1 = .alreadyCommitted)
    (suffix : Relation.ReflTransGen Step (s.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).2 t) :
    completed t h.key = some (.completed h (.succeeded bytes)) ∧ t.read h.key = .terminal (.succeeded bytes) ∧
      t.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) = (.alreadyCommitted, t) :=
  confirmed_from_grant pending (grants prefixSteps) positive suffix

local notation "Store" => EvidenceStore UInt64 UInt64 String ByteArray

/-- Adapter premise for three ordered calls in one protected history.
Intervening transitions may include comparison attempts and lost replies.
The store must explain the actual guard invoked by the worker. -/
public def Explains (store : Store) (handle : DispatchHandle) (bytes : ByteArray)
    (result : Authorized.ResolveResult) (answer : Evidenced.Observation ByteArray) (a b c d e f : World) (after : Ledger) : Prop :=
  store.dispatch handle.key a = .ok (some handle.dispatch) b →
  store.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment (.succeeded bytes) c = .ok result d →
  store.read handle.key e = .ok answer f →
  ∃ first before : Ledger, first.authority.pendingDispatch handle.key = some handle.dispatch ∧
    Relation.ReflTransGen Step first before ∧
    (before.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment (.succeeded bytes)).1 = result ∧
    Relation.ReflTransGen Step (before.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment (.succeeded bytes)).2 after ∧
    after.read handle.key = answer

end Hydra.Agent.ExecutionAuthority.CompletionHistory
