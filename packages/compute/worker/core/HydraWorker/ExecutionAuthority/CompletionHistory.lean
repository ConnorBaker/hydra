module

public import HydraCompletionApi.EvidencedCompletion
import HydraCompletionApi.AuthorizedCompletion
import HydraCompletionApi.GrantRecovery
import HydraCompletionApi.Completion

/-! A native worker sees one evidenced history through its read and
resolution interfaces. Check the decision projection independently of
physical retirement, retries of the surrounding protocol and transport. -/

namespace Hydra.Agent.ExecutionAuthority.CompletionHistory

open Hydra.Completion

/-- The decision projection of one native worker authority. -/
public abbrev Ledger := Evidenced.State UInt64 UInt64 String ByteArray

/-- Commands updating this decision projection. Operations confined
to capacity or launch permissions need no step when this view stutters. -/
public inductive Step : Ledger → Ledger → Prop where
  /-- Reserve a logical request generation. -/
  | reserve (s : Ledger) (key : Key) : Step s (s.reserve key)
  /-- Attempt a grant, including takeover, rejection or retry. -/
  | grant (s : Ledger) (key : Key) (op : UInt64) (request : GrantRecovery.Request UInt64 String) :
    Step s (s.grant key op request).2
  /-- Try any decision at any assignment, including a losing one. -/
  | resolve (s : Ledger) (key : Key) (claimant : UInt64) (assignment : Authorized.Assignment)
      (decision : Evidenced.Decision ByteArray) :
    Step s (s.resolve key claimant assignment decision).2

variable {key : Key} {bytes : ByteArray} {s t : Ledger}

private theorem keep_read {d : Evidenced.Decision ByteArray}
    (sub : s.raw.authority.history.decisions ⊆ t.raw.authority.history.decisions)
    (read : s.read key = .terminal d) :
    t.read key = .terminal d := by
  have hmem : (key, d) ∈ s.raw.authority.history.decisions := by
    cases atKey : s.raw.authority key <;>
      simp [Evidenced.State.read, Authorized.StateOf.read, Authorized.StateOf.history,
        HistoryOf.read, Authorized.EntryOf.observe, Evidenced.Observation.ofCompletion,
        atKey] at read
    subst d
    simp [HistoryOf.decisions, HistoryOf.read, Authorized.StateOf.history, atKey,
      Authorized.EntryOf.observe]
  have hkept := sub hmem
  change t.raw.authority.history.read key = .terminal d at hkept
  simp [Evidenced.State.read, Authorized.StateOf.read, hkept, Evidenced.Observation.ofCompletion]

private theorem keep_resolve (target : Key) (who : UInt64) (number : Authorized.Assignment)
    (d : Evidenced.Decision ByteArray) (read : s.read key = .terminal (.succeeded bytes)) :
    (s.resolve target who number d).2.read key = .terminal (.succeeded bytes) := by
  refine keep_read ?_ read
  simp only [Evidenced.State.resolve, GrantRecovery.StateOf.resolve, Prod.map, id_eq]
  cases atKey : s.raw.authority target with
  | unknown => exact Set.Subset.rfl
  | pending _ | terminal _ _ =>
    by_cases eligible :
        (s.raw.currentRecord target).map
          (fun (_, record) => (record.request.claimant, record.receipt)) =
          some (who, .granted number)
    · rw [ite_eq_left eligible]
      have h := congrArg Prod.snd (Authorized.StateOf.resolve_history s.raw.authority target number d)
      dsimp only at h
      split at h <;> rw [h]
      exact HistoryOf.decisions_subset_resolve s.raw.authority.history target d
    · rw [ite_eq_right eligible]

/-- Once successful, every legal suffix retains the exact evidence bytes. -/
public theorem retained (steps : Relation.ReflTransGen Step s t)
    (read : s.read key = .terminal (.succeeded bytes)) :
    t.read key = .terminal (.succeeded bytes) := by
  induction steps with
  | refl => exact read
  | @tail s _ _ step prior =>
    cases step with
    | reserve target =>
      refine keep_read ?_ prior
      show s.raw.authority.history.decisions ⊆ (s.raw.authority.reserve target).history.decisions
      rw [Authorized.StateOf.history_reserve]
      exact HistoryOf.decisions_subset_reserve s.raw.authority.history target
    | grant target op request =>
      refine keep_read ?_ prior
      simp only [Evidenced.State.grant, GrantRecovery.StateOf.grant, Prod.map, id_eq]
      split
      · simp only [GrantRecovery.StateOf.remember]
        rw [Authorized.StateOf.history_assign]
      · exact Set.Subset.rfl
    | resolve target who number d => exact keep_resolve target who number d prior

/-- Either positive receipt exposes precisely this successful reference.
The same conclusion need not hold for a stale or conflicting proposal. -/
public theorem positive_read {claimant : UInt64} {assignment : Authorized.Assignment}
    (positive : (s.resolve key claimant assignment (.succeeded bytes)).1 = .committed ∨
      (s.resolve key claimant assignment (.succeeded bytes)).1 = .alreadyCommitted) :
    (s.resolve key claimant assignment (.succeeded bytes)).2.read key =
      .terminal (.succeeded bytes) := by
  by_cases commit : (s.authority.resolve key claimant assignment .succeeded).1 = .committed
  · exact (s.resolve_committed key claimant assignment (.succeeded bytes) commit).2
  · cases atKey : s.raw.authority key with
    | unknown =>
      simp [Evidenced.State.resolve, GrantRecovery.StateOf.resolve, atKey] at positive
    | pending current =>
      simp only [Evidenced.State.resolve, GrantRecovery.StateOf.resolve, atKey, Prod.map,
        id_eq] at positive ⊢
      split at positive
      · simp only [Authorized.StateOf.resolve, atKey] at positive
        split at positive
        · rename_i eligible auth
          have h := (s.resolve_committed_iff key claimant assignment (.succeeded bytes)).mp (by
            simp [Evidenced.State.resolve, GrantRecovery.StateOf.resolve, atKey, eligible,
              Authorized.StateOf.resolve, auth])
          exact (commit h).elim
        · simp at positive
      · simp at positive
    | terminal assigned recorded =>
      simp only [Evidenced.State.resolve, GrantRecovery.StateOf.resolve, atKey, Prod.map,
        id_eq] at positive ⊢
      split at positive
      · rename_i eligible
        simp only [Authorized.StateOf.resolve, atKey] at positive
        split at positive
        · rename_i auth
          split at positive
          · rename_i eqDec
            subst recorded
            simp only [eligible, ↓reduceIte, Authorized.StateOf.resolve, atKey, auth]
            change Evidenced.Observation.ofCompletion
              (Authorized.EntryOf.observe (s.raw.authority key)) = _
            rw [atKey]
            rfl
          · simp at positive
        · simp at positive
      · simp at positive

/-- A positive guard response requires the current operation record for
this exact claimant and assignment. The resolve arguments alone do not
identify which operation or descriptor supplied that record. -/
public theorem positive_grant {claimant : UInt64} {assignment : Authorized.Assignment}
    (positive : (s.resolve key claimant assignment (.succeeded bytes)).1 = .committed ∨
      (s.resolve key claimant assignment (.succeeded bytes)).1 = .alreadyCommitted) :
    ∃ op request, s.authority.latest key = some op ∧
      s.authority.records (key, op) = some ⟨request, .granted assignment⟩ ∧
      request.claimant = claimant := by
  have eligible :
      (s.raw.currentRecord key).map (fun (_, r) => (r.request.claimant, r.receipt)) =
        some (claimant, .granted assignment) := by
    by_contra refused
    cases known : s.raw.authority key <;>
      simp [Evidenced.State.resolve, GrantRecovery.StateOf.resolve, known, refused] at positive
  unfold GrantRecovery.StateOf.currentRecord at eligible
  cases latest : s.raw.latest key with
  | none => simp [latest] at eligible
  | some op =>
    cases record : s.raw.records (key, op) with
    | none => simp [latest, record] at eligible
    | some r =>
      obtain ⟨request, receipt⟩ := r
      simp [latest, record] at eligible
      refine ⟨op, request, latest, ?_, eligible.1⟩
      change s.raw.records (key, op) = _
      rw [record, eligible.2]

/-- A terminal read alone cannot identify the writer. After takeover the
winning assignment can deposit arbitrary bytes, including a receipt that
names the loser, while the loser's own exact guarded retry stays stale. -/
public theorem unchecked_writer (bytes : ByteArray) :
    let k : Key := ⟨0, 0⟩
    let original := (((Evidenced.State.empty : Ledger).reserve k).grant k 0 ⟨4, none, "A"⟩).2
    let next := (original.grant k 1 ⟨4, some 0, "B"⟩).2
    let accepted := next.resolve k 4 1 (.succeeded bytes)
    accepted.1 = .committed ∧ accepted.2.read k = .terminal (.succeeded bytes) ∧
      (accepted.2.resolve k 4 0 (.succeeded bytes)).1 = .stale := by
  intro k original next accepted
  have h1 : accepted.1 = .committed := by
    simp [accepted, next, original, k, Evidenced.State.resolve,
      GrantRecovery.StateOf.resolve, GrantRecovery.StateOf.currentRecord, Evidenced.State.grant,
      GrantRecovery.StateOf.grant, GrantRecovery.StateOf.remember, GrantRecovery.StateOf.reserve,
      Evidenced.State.reserve, Evidenced.State.empty, GrantRecovery.StateOf.empty,
      Authorized.StateOf.assign, Authorized.StateOf.reserve, Authorized.StateOf.empty,
      Authorized.StateOf.resolve, Semantics.WithReceipts.updateKey, Function.update_self]
  refine ⟨h1, positive_read (.inl h1), ?_⟩
  simp [accepted, next, original, k, Evidenced.State.resolve,
    GrantRecovery.StateOf.resolve, GrantRecovery.StateOf.currentRecord,
    Evidenced.State.grant, GrantRecovery.StateOf.grant, GrantRecovery.StateOf.remember,
    GrantRecovery.StateOf.reserve, Evidenced.State.reserve, Evidenced.State.empty,
    GrantRecovery.StateOf.empty, Authorized.StateOf.assign, Authorized.StateOf.reserve,
    Authorized.StateOf.empty, Authorized.StateOf.resolve, Semantics.WithReceipts.updateKey,
    Function.update_self]

end Hydra.Agent.ExecutionAuthority.CompletionHistory
