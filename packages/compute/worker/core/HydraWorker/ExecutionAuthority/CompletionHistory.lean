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

private theorem keep_reference
    (read : s.read key = .terminal (.succeeded bytes))
    (status : s.authority.authority.read key = .terminal .succeeded →
      t.authority.authority.read key = .terminal .succeeded)
    (same : ∀ h, t.evidence key (status h) = s.evidence key h) :
    t.read key = .terminal (.succeeded bytes) := by
  unfold Evidenced.State.read at read ⊢
  split at read <;> try solve | cases read
  rename_i ok
  split <;> rename_i atKey <;> simp [status ok] at atKey
  rw [same ok, read]

private theorem keep_resolve (target : Key) (who : UInt64) (number : Authorized.Assignment)
    (d : Evidenced.Decision ByteArray) (read : s.read key = .terminal (.succeeded bytes)) :
    (s.resolve target who number d).2.read key = .terminal (.succeeded bytes) := by
  simp only [Evidenced.State.resolve]
  split
  · rename_i first
    have diff : key ≠ target := by
      rintro rfl
      have status := s.read_status key
      rw [read] at status
      have won : ∃ n, s.authority.authority key = .terminal n .succeeded := by
        change Completion.Observation.terminal .succeeded =
          (s.authority.authority key).observe at status
        cases ex : s.authority.authority key with
        | unknown | pending => simp [ex, Authorized.Entry.observe] at status
        | terminal a o =>
          simp [ex, Authorized.Entry.observe] at status
          exact ⟨a, by rw [status]⟩
      obtain ⟨n, won⟩ := won
      simp [GrantRecovery.State.resolve, won, Authorized.State.resolve] at first
      split_ifs at first <;> contradiction
    refine keep_reference read ?_ ?_
    · intro h
      change (s.authority.resolve target who number d.status).2.authority.read key = _
      rw [Evidenced.State.resolved_authority]
      simp [first, Authorized.State.read, Authorized.State.history, History.read, diff]
      exact h
    · intro h
      simp [Evidenced.State.record, diff]
      rfl
  · exact read

/-- Once successful, every legal suffix retains the exact evidence bytes. -/
public theorem retained (steps : Relation.ReflTransGen Step s t)
    (read : s.read key = .terminal (.succeeded bytes)) :
    t.read key = .terminal (.succeeded bytes) := by
  induction steps with
  | refl => exact read
  | @tail s _ _ step prior =>
    cases step with
    | reserve target =>
      refine keep_reference prior ?_ ?_
      · intro h
        change (s.authority.authority.reserve target).history.read key = _
        rw [Authorized.State.history_reserve]
        by_cases same : key = target
        · subst target
          rw [History.read_reserve]
          change s.authority.authority.history.read key = _ at h
          simp [h]
        · rwa [History.read_reserve_of_ne _ same]
      · intro; rfl
    | grant target op request =>
      refine keep_reference prior ?_ ?_
      · intro h
        change (s.authority.grant target op request).2.authority.history.read key = _
        rwa [Evidenced.State.grant_keeps_history]
      · intro; rfl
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
  · by_cases observed : s.read key = .terminal (.succeeded bytes)
    · simp [Evidenced.State.resolve, Evidenced.Decision.status, commit, observed]
    · simp [Evidenced.State.resolve, Evidenced.Decision.status, commit, observed] at positive
      split at positive <;> simp_all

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
      (s.authority.currentRecord key).map (fun (_, r) => (r.request.claimant, r.receipt)) =
        some (claimant, .granted assignment) := by
    by_contra refused
    cases known : s.authority.authority key <;>
      simp [Evidenced.State.resolve, GrantRecovery.State.resolve, known, refused] at positive
  unfold GrantRecovery.State.currentRecord at eligible
  cases latest : s.authority.latest key with
  | none => simp [latest] at eligible
  | some op =>
    cases record : s.authority.records (key, op) with
    | none => simp [latest, record] at eligible
    | some r =>
      obtain ⟨request, receipt⟩ := r
      simp [latest, record] at eligible
      exact ⟨op, request, rfl, by rw [record, eligible.2], eligible.1⟩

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
    simp [accepted, next, original, k, Evidenced.State.resolve, Evidenced.Decision.status,
      GrantRecovery.State.resolve, GrantRecovery.State.currentRecord, Evidenced.State.grant,
      GrantRecovery.State.grant, GrantRecovery.State.remember, GrantRecovery.State.reserve,
      Evidenced.State.reserve, Evidenced.State.empty, GrantRecovery.State.empty,
      Authorized.State.assign, Authorized.State.reserve, Authorized.State.empty,
      Authorized.State.resolve, Semantics.WithReceipts.updateKey, Function.update_self]
  refine ⟨h1, positive_read (.inl h1), ?_⟩
  simp [accepted, next, original, k, Evidenced.State.resolve, Evidenced.Decision.status,
    GrantRecovery.State.resolve, GrantRecovery.State.currentRecord, Evidenced.State.record,
    Evidenced.State.grant, GrantRecovery.State.grant, GrantRecovery.State.remember,
    GrantRecovery.State.reserve, Evidenced.State.reserve, Evidenced.State.empty,
    GrantRecovery.State.empty, Authorized.State.assign, Authorized.State.reserve,
    Authorized.State.empty, Authorized.State.resolve, Semantics.WithReceipts.updateKey, Function.update_self]

end Hydra.Agent.ExecutionAuthority.CompletionHistory
