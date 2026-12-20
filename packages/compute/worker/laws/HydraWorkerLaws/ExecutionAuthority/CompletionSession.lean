module

public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorker.ExecutionAuthority.CompletionHistory
public import HydraAuthoritySession.Execution.Protocol.CompletionSession
public import HydraCompletionApi.Execution
public import HydraFoundationProof.WP
import all HydraWorkerLaws.ExecutionAuthority.Report
import all HydraCompletionApi.Execution
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.AuthorizedCompletion
import all HydraCompletionApi.AuthorizedCompletion
public import HydraWorkerLaws.ExecutionAuthority.Completion

/-! A worker resolves by generation, claimant and assignment. Recover the
operation and descriptor from the dispatch observed in the same history. -/

namespace Hydra.Agent.ExecutionAuthority.CompletionHistory

open Hydra.Completion
open Hydra.WP
open Control (DispatchHandle)

variable {s t : Ledger} {h : DispatchHandle} {k : Key} {a : Authorized.Assignment}
  {who : UInt64} {bytes : ByteArray}

private theorem grants (steps : Relation.ReflTransGen Step s t) :
    Relation.ReflTransGen GrantRecovery.State.Step s.authority t.authority := by
  induction steps with
  | refl => exact .refl
  | @tail s _ _ step ih =>
    cases step with
    | reserve key => exact ih.tail (.reserve s.authority key)
    | grant key op req => exact ih.tail (.grant s.authority key op req)
    | resolve key claimant n d =>
      rw [Evidenced.State.resolve_forget]
      exact ih.tail (.resolve s.authority key claimant n d.status)

open Authorized.State (assignmentCount assignmentCount_le_of_steps)

private theorem same_latest {p q : GrantRecovery.State UInt64 UInt64 String}
    (steps : Relation.ReflTransGen GrantRecovery.State.Step p q)
    (same : assignmentCount p.authority k = assignmentCount q.authority k) :
    q.latest k = p.latest k := by
  induction steps with
  | refl => rfl
  | @tail before after prior step ih =>
    have le := assignmentCount_le_of_steps (GrantRecovery.State.authority_steps prior) k
    have ge := assignmentCount_le_of_steps (GrantRecovery.State.authority_steps
      (Relation.ReflTransGen.single step)) k
    have eq := Nat.le_antisymm le (ge.trans_eq same.symm)
    rw [← ih eq]
    have equal := eq.symm.trans same
    cases step with
    | reserve => rfl
    | resolve => unfold GrantRecovery.State.resolve; split <;> (try split) <;> rfl
    | grant target op req =>
      unfold GrantRecovery.State.grant at equal ⊢
      split <;> try rfl
      rename_i fresh
      simp only [fresh, Prod.map, id_eq, GrantRecovery.State.remember] at equal ⊢
      split
      · rename_i accepted
        by_cases key : k = target
        · subst target
          cases entry : before.authority k <;>
            simp [Authorized.State.assign, entry] at accepted
          rename_i current
          split at accepted
          · rename_i expected
            cases current <;>
              simp [assignmentCount, Authorized.State.assign, entry, expected, Authorized.Entry.assignment]
                at equal
          · contradiction
        · exact ite_eq_right key
      · rfl

private theorem accepted
    (positive : (s.resolve k who a (.succeeded bytes)).1 = .committed ∨
      (s.resolve k who a (.succeeded bytes)).1 = .alreadyCommitted) :
    (s.resolve k who a (.succeeded bytes)).2.authority.authority k = .terminal a .succeeded := by
  rw [Evidenced.State.resolve_forget]
  obtain ⟨op, req, latest, record, owner⟩ := positive_grant positive
  cases e : s.authority.authority k <;>
    simp [Evidenced.State.resolve, GrantRecovery.State.resolve, e, GrantRecovery.State.currentRecord,
      latest, record, owner, Authorized.State.resolve, Evidenced.Decision.status] at positive ⊢
  all_goals split_ifs at * <;> simp_all

/-- Recover the terminal session from the authority's winning grant and
decision. Physical retention and execution are outside this projection. -/
public def completed (state : Ledger) (key : Key) :
    Option (Protocol.CompletionSession.Phase DispatchHandle (Evidenced.Decision ByteArray)) := do
  let .terminal decision := state.read key | none
  let op ← state.authority.latest key
  let record ← state.authority.records (key, op)
  let .granted assignment := record.receipt | none
  guard (state.authority.authority key = .terminal assignment decision.status)
  let dispatch := GrantRecovery.Dispatch.mk op record.request.claimant assignment record.request.descriptor
  return .completed ⟨key, dispatch⟩ decision

private theorem confirmed_from_grant {first : GrantRecovery.State UInt64 UInt64 String}
    (pending : first.pendingDispatch h.key = some h.dispatch)
    (prefixSteps : Relation.ReflTransGen GrantRecovery.State.Step first s.authority)
    (positive : (s.resolve h.key h.dispatch.claimant h.dispatch.assignment
      (.succeeded bytes)).1 = .committed ∨ (s.resolve h.key h.dispatch.claimant
      h.dispatch.assignment (.succeeded bytes)).1 = .alreadyCommitted)
    (suffix : Relation.ReflTransGen Step
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).2 t) :
    completed t h.key = some (.completed h (.succeeded bytes)) ∧
      t.read h.key = .terminal (.succeeded bytes) ∧
      t.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) =
        (.alreadyCommitted, t) := by
  have assigned := first.pending_dispatch_authority h.key pending
  obtain ⟨decided, _⟩ := Worker.Report.keep (accepted positive) (grants suffix)
  have history := prefixSteps.trans (grants (suffix.head
    (.resolve s h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes))))
  have latest := same_latest history (k := h.key) (by
    simp [assignmentCount, assigned, decided, Authorized.Entry.assignment])
  have seen := retained suffix (positive_read positive)
  obtain ⟨key, dispatch⟩ := h
  simp only at *
  unfold GrantRecovery.State.pendingDispatch at pending
  split at pending <;> try contradiction
  rename_i n op record entry current
  split at pending <;> try contradiction
  rename_i granted
  cases pending
  unfold GrantRecovery.State.currentRecord at current
  split at current <;> try contradiction
  rename_i original
  simp at current
  obtain ⟨stored, rfl⟩ := current
  have kept := GrantRecovery.State.records_survive_steps history stored
  rw [original] at latest
  refine ⟨?_, seen, t.resolve_replay _ _ _ _ ?_ seen⟩
  · simp [completed, seen, latest, kept, granted, decided, Evidenced.Decision.status, guard]
  · simp [Evidenced.Decision.status, GrantRecovery.State.resolve, decided,
      GrantRecovery.State.currentRecord, latest, kept, granted, Authorized.State.resolve]

/-- A pending dispatch and a successful guard in the same history fix the
entire terminal session. The same guarded retry confirms without mutation. -/
public theorem confirmed {first : Ledger}
    (pending : first.authority.pendingDispatch h.key = some h.dispatch)
    (prefixSteps : Relation.ReflTransGen Step first s)
    (positive : (s.resolve h.key h.dispatch.claimant h.dispatch.assignment
      (.succeeded bytes)).1 = .committed ∨ (s.resolve h.key h.dispatch.claimant
      h.dispatch.assignment (.succeeded bytes)).1 = .alreadyCommitted)
    (suffix : Relation.ReflTransGen Step
      (s.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).2 t) :
    completed t h.key = some (.completed h (.succeeded bytes)) ∧
      t.read h.key = .terminal (.succeeded bytes) ∧
      t.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) =
        (.alreadyCommitted, t) :=
  confirmed_from_grant pending (grants prefixSteps) positive suffix

local notation "Store" => EvidenceStore UInt64 UInt64 String ByteArray

/-- Adapter premise for three ordered calls in one protected history.
Intervening transitions may include comparison attempts and lost replies.
The store must explain the actual guard invoked by the worker. -/
public def Explains (store : Store) (handle : DispatchHandle) (bytes : ByteArray)
    (result : Authorized.ResolveResult) (answer : Evidenced.Observation ByteArray)
    (a b c d e f : World) (after : Ledger) : Prop :=
  store.dispatch handle.key a = .ok (some handle.dispatch) b →
  store.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment
    (.succeeded bytes) c = .ok result d →
  store.read handle.key e = .ok answer f →
  ∃ first before : Ledger,
    first.authority.pendingDispatch handle.key = some handle.dispatch ∧
    Relation.ReflTransGen Step first before ∧
    (before.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment
      (.succeeded bytes)).1 = result ∧
    Relation.ReflTransGen Step (before.resolve handle.key handle.dispatch.claimant
      handle.dispatch.assignment (.succeeded bytes)).2 after ∧
    after.read handle.key = answer

/-- For a dispatch observed before the worker proposal, a positive guarded
return and a later read agree on the decision. The terminal projection
recovers the full dispatch even though the guard omits two of its fields. -/
public theorem worker_session {Output : Type}
    {worker : Worker UInt64 UInt64 String Output (Evidenced.Decision ByteArray)}
    {store : Store} {classify : Except IO.Error Output → IO (Option (Evidenced.Decision ByteArray))}
    {result : Authorized.ResolveResult} {answer : Evidenced.Observation ByteArray}
    {a b c d e f : World} {cut : Ledger}
    (uses : worker.UsesExecutionAt h store.execution)
    (dispatch : store.dispatch h.key a = .ok (some h.dispatch) b)
    (proposal : worker.complete h classify c = .ok (.proposed (.succeeded bytes) (.ok result)) d)
    (positive : result = .committed ∨ result = .alreadyCommitted)
    (read : store.read h.key e = .ok answer f)
    (aligned : ∀ u, Explains store h bytes result answer a b u d e f cut) :
    answer = .terminal (.succeeded bytes) ∧
    (∃ final, completed cut h.key = some final ∧ final = .completed h (.succeeded bytes) ∧
      Protocol.CompletionSession.Step (.assigned h) final) ∧
    cut.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) =
      (.alreadyCommitted, cut) := by
  obtain ⟨_, _, _, u, _, _, _, _, guard⟩ := Worker.complete_proposed proposal
  obtain ⟨_, _, pending, prior, receipt, suffix, observed⟩ :=
    aligned u dispatch (guard.call_at uses) read
  rw [← receipt] at positive
  obtain ⟨phase, recorded, retry⟩ := confirmed pending prior positive suffix
  exact ⟨observed.symm.trans recorded, ⟨_, phase, rfl, ⟨.complete _ _⟩⟩, retry⟩

/-- The guard can succeed on a different operation if a new history reuses
the generation, claimant and assignment. The original session is then lost. -/
public theorem different_history (bytes : ByteArray) :
    let key : Key := ⟨1, 0⟩
    let initial := (Evidenced.State.empty : Ledger).reserve key
    let left := (initial.grant key 14 ⟨4, none, "A"⟩).2
    let right := (initial.grant key 17 ⟨4, none, "B"⟩).2
    let dispatch : GrantRecovery.Dispatch UInt64 UInt64 String := ⟨14, 4, 0, "A"⟩
    let resolved := right.resolve key dispatch.claimant dispatch.assignment (.succeeded bytes)
    left.authority.pendingDispatch key = some dispatch ∧ resolved.1 = .committed ∧
      resolved.2.read key = .terminal (.succeeded bytes) ∧
      completed resolved.2 key ≠ some (.completed ⟨key, dispatch⟩ (.succeeded bytes)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro same
  have bad : (17 : UInt64) = 14 :=
    congrArg (fun h : DispatchHandle => h.dispatch.operation)
      (Protocol.CompletionSession.Phase.completed.inj (Option.some.inj same)).1
  exact (by decide : (17 : UInt64) ≠ 14) bad

end Hydra.Agent.ExecutionAuthority.CompletionHistory
