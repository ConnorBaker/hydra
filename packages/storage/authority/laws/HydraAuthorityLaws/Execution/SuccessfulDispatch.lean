module

public import HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion

/-! Recovering a successful dispatch needs its grant history and decision.
Optional observations of that dispatch can be stored independently. -/

namespace Hydra.Completion.GrantRecovery.State

variable {O C D : Type*}

/-- The original dispatch of the winning assignment. A pending, failed
or cancelled generation supplies no successful dispatch. -/
public def successfulDispatch (s : State O C D) (key : Key) : Option (Dispatch O C D) :=
  match s.authority key, s.currentRecord key with
  | .terminal assignment .succeeded, some (operation, record) =>
    if record.receipt = .granted assignment then
      some ⟨operation, record.request.claimant, assignment, record.request.descriptor⟩
    else none
  | _, _ => none

/-- Read optional evidence at that exact dispatch in a fixed history.
A decision alone contributes no evidence. -/
public def observation (s : State O C D) (key : Key)
    (read : Key → Dispatch O C D → Option α) : Option α :=
  (s.successfulDispatch key).bind (read key)

variable [DecidableEq O] [DecidableEq C] [DecidableEq D] {s t : State O C D}
  {key : Key} {a : Authorized.Assignment}

private theorem keep (step : Step s t) (won : s.authority key = .terminal a .succeeded) :
    t.authority key = .terminal a .succeeded ∧ t.latest key = s.latest key := by
  cases step with
  | reserve target =>
    refine ⟨?_, rfl⟩
    by_cases eq : key = target
    · subst target
      simp [State.reserve, Authorized.State.reserve, won]
    · unfold State.reserve Authorized.State.reserve
      split <;> simp [eq, won]
  | grant target op request =>
    unfold grant
    split
    · by_cases eq : key = target
      · subst target
        simp [remember, Authorized.State.assign, won]
      · have unchanged := authority_assign_entry s.authority target key request.expected
        simp [eq] at unchanged
        simp [remember, unchanged, won, ite_apply, eq]
    · exact ⟨won, rfl⟩
  | resolve target claimant assignment outcome =>
    unfold resolve
    split
    · exact ⟨won, rfl⟩
    split
    · refine ⟨?_, rfl⟩
      change (s.authority.resolve target assignment outcome).2 key = _
      by_cases eq : key = target
      · subst target
        simp only [Authorized.State.resolve, won]
        split <;> simp [won]
      · unfold Authorized.State.resolve
        split
        · exact won
        · split <;> simp [eq, won]
        · split <;> exact won
    · exact ⟨won, rfl⟩

/-- From a reachable success, one original receipt determines the
dispatch for every later finite history. Even a read made after
intervening grants and resolutions uses that same operation. -/
public theorem successful_of_steps (reachable : Relation.ReflTransGen Step empty s)
    (won : s.authority key = .terminal a .succeeded) :
    ∃ op request, s.records (key, op) = some ⟨request, .granted a⟩ ∧
      ∀ t, Relation.ReflTransGen Step s t →
        t.successfulDispatch key = some ⟨op, request.claimant, a, request.descriptor⟩ := by
  obtain ⟨op, request, latest, receipt⟩ := recoverable_of_steps reachable key a
    (by simp [won, Authorized.Entry.assignment])
  refine ⟨op, request, receipt, ?_⟩
  intro t steps
  have fixed : t.authority key = .terminal a .succeeded ∧ t.latest key = some op := by
    induction steps with
    | refl => exact ⟨won, latest⟩
    | tail _ step ih =>
      obtain ⟨decision, same⟩ := keep step ih.1
      exact ⟨decision, same.trans ih.2⟩
  simp [successfulDispatch, fixed.1, currentRecord, fixed.2, records_survive_steps steps receipt]

omit [DecidableEq O] [DecidableEq C] [DecidableEq D] in
/-- A dispatch can answer a successful read only for its own winning
assignment. This excludes all pending or negative outcomes. -/
public theorem successful_authority {d : Dispatch O C D}
    (chosen : s.successfulDispatch key = some d) :
    s.authority key = .terminal d.assignment .succeeded := by
  unfold successfulDispatch at chosen
  split at chosen
  · split at chosen
    · cases chosen
      assumption
    · cases chosen
  · cases chosen

private theorem assignment_change (steps : Relation.ReflTransGen Step s t)
    (assigned : (s.authority key).assignment = some a) :
    ∃ b, (t.authority key).assignment = some b ∧
      (a < b ∨ (a = b ∧ t.latest key = s.latest key)) := by
  induction steps with
  | refl => exact ⟨a, assigned, .inr ⟨rfl, rfl⟩⟩
  | @tail before after _ step ih =>
    obtain ⟨b, current, prior⟩ := ih
    cases step with
    | reserve target =>
      refine ⟨b, ?_, prior⟩
      unfold State.reserve Authorized.State.reserve
      split
      · by_cases same : key = target
        · subst target
          simp_all [Authorized.Entry.assignment]
        · simp [same, current]
      · exact current
    | resolve target claimant assignment outcome =>
      unfold State.resolve
      split
      · exact ⟨b, current, prior⟩
      split
      · refine ⟨b, ?_, prior⟩
        change ((before.authority.resolve target assignment outcome).2 key).assignment = some b
        unfold Authorized.State.resolve
        split <;> first | exact current | split <;> try exact current
        by_cases same : key = target
        · subst target
          simp_all [Authorized.Entry.assignment]
        · simp [same, current]
      · exact ⟨b, current, prior⟩
    | grant target op request =>
      unfold State.grant
      split
      · simp only [remember, Prod.map, id_eq]
        have entry := authority_assign_entry before.authority target key request.expected
        by_cases same : key = target
        · subst target
          cases e : before.authority key with
          | unknown => simp [e, Authorized.Entry.assignment] at current
          | terminal =>
            simp only [Authorized.State.assign, e, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte]
            exact ⟨b, e ▸ current, prior⟩
          | pending pending =>
            simp [e, Authorized.Entry.assignment] at current
            subst pending
            by_cases expected : request.expected = some b
            · have le : a ≤ b := prior.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
              refine ⟨b + 1, ?_, .inl (Nat.lt_succ_of_le le)⟩
              simp [Authorized.State.assign, e, expected, Authorized.Entry.assignment]
            · simp only [Authorized.State.assign, e, expected, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte]
              exact ⟨b, rfl, prior⟩
        · refine ⟨b, ?_, ?_⟩
          · simpa only [entry, ite_eq_right same] using current
          · split <;> simp [same, prior]
      · exact ⟨b, current, prior⟩

/-- A reconciliation lookup and guarded success may be separated by any
finite sequence of grant authority steps. A commit or positive retry selects
the entire dispatch read earlier, including operation and descriptor, and
these are the only replies that can leave that dispatch as the winner. -/
public theorem resolve_success_iff {d : Dispatch O C D}
    (found : s.pendingDispatch key = some d) (steps : Relation.ReflTransGen Step s t) :
    let result := t.resolve key d.claimant d.assignment .succeeded
    result.1 = .committed ∨ result.1 = .alreadyCommitted ↔
      result.2.successfulDispatch key = some d := by
  have assigned := pending_dispatch_authority s key found
  obtain ⟨b, current, change⟩ := assignment_change steps (key := key) (a := d.assignment)
    (by simp [assigned, Authorized.Entry.assignment])
  unfold pendingDispatch at found
  split at found <;> try contradiction
  rename_i n op record entry original
  split at found <;> try contradiction
  rename_i granted
  cases found
  unfold currentRecord at original
  split at original <;> try contradiction
  rename_i operation first
  simp at original
  obtain ⟨stored, rfl⟩ := original
  have kept := records_survive_steps steps stored
  rcases change with newer | ⟨rfl, latest⟩
  · have saved : t.records (key, operation) = some ⟨record.request, .granted n⟩ := by
      rw [kept, ← granted]
    have stale := (replay_superseded .refl key operation record.request .succeeded saved current newer).2
    simp only [stale, reduceCtorEq, or_self, false_iff]
    intro chosen
    rw [successful_authority chosen] at current
    exact Nat.ne_of_lt newer (Option.some.inj current)
  · rw [first] at latest
    cases e : t.authority key with
    | unknown => simp [e, Authorized.Entry.assignment] at current
    | pending p =>
      simp [e, Authorized.Entry.assignment] at current
      subst p
      simp [resolve, e, currentRecord, latest, kept, granted, Authorized.State.resolve, successfulDispatch]
    | terminal a out =>
      simp [e, Authorized.Entry.assignment] at current
      subst a
      cases out <;>
        simp [resolve, e, currentRecord, latest, kept, granted, Authorized.State.resolve, successfulDispatch]

/-- Two branches can reuse even the operation, claimant and assignment
while disagreeing on the work. The success guard cannot detect the fork. -/
public theorem forked_dispatch :
    let k : Key := ⟨1, 0⟩
    let base := (empty : State Unit Unit Bool).reserve k
    let left := (base.grant k () ⟨(), none, false⟩).2
    let right := (base.grant k () ⟨(), none, true⟩).2
    let d : Dispatch Unit Unit Bool := ⟨(), (), 0, false⟩
    let result := right.resolve k d.claimant d.assignment .succeeded
    left.pendingDispatch k = some d ∧ result.1 = .committed ∧
      result.2.successfulDispatch k = some {d with descriptor := true} ∧
      result.2.successfulDispatch k ≠ some d := by
  exact ⟨rfl, rfl, rfl, by decide⟩

/-- Once selected, the dispatch used by every later observation stays
fixed. Only the optional evidence available for this grant can vary. -/
public theorem observation_after {d : Dispatch O C D}
    (reachable : Relation.ReflTransGen Step empty s) (steps : Relation.ReflTransGen Step s t)
    (chosen : s.successfulDispatch key = some d)
    (read : Key → Dispatch O C D → Option α) : t.observation key read = read key d := by
  obtain ⟨op, request, _, fixed⟩ := successful_of_steps reachable (successful_authority chosen)
  have same := (fixed t steps).trans ((fixed s .refl).symm.trans chosen)
  simp [observation, same]

/-- Positive observations survive a finite extension of the grant history
exactly when their values survive at the already successful dispatches.
Pending and superseded attempts impose no such constraint. -/
public theorem preserves_iff (reachable : Relation.ReflTransGen Step empty s)
    (steps : Relation.ReflTransGen Step s t)
    (before after : Key → Dispatch O C D → Option α) :
    (∀ k v, s.observation k before = some v → t.observation k after = some v) ↔
      ∀ k d v, s.successfulDispatch k = some d → before k d = some v → after k d = some v := by
  constructor
  · intro keep k d v chosen found
    rw [← observation_after reachable steps chosen after]
    exact keep k v ((observation_after reachable .refl chosen before).trans found)
  · intro keep k v found
    obtain ⟨d, chosen, hit⟩ := Option.bind_eq_some_iff.mp found
    exact (observation_after reachable steps chosen after).trans (keep k d v chosen hit)

/-- Replacing a grant can leave its original receipt and evidence intact.
Even with the same claimant and descriptor, the success is the replacement's. -/
public theorem replaced_observation :
    let k : Key := ⟨1, 0⟩
    let first := ((empty : State Bool Unit Unit).reserve k).grant k false ⟨(), none, ()⟩
    let next := first.2.grant k true ⟨(), some 0, ()⟩
    let done := (next.2.resolve k () 1 .succeeded).2
    let oldOnly := fun (_ : Key) (d : Dispatch Bool Unit Unit) =>
      if d = ⟨false, (), 0, ()⟩ then some () else none
    done.records (k, false) = some ⟨⟨(), none, ()⟩, .granted 0⟩ ∧
      oldOnly k ⟨false, (), 0, ()⟩ = some () ∧
      done.successfulDispatch k = some ⟨true, (), 1, ()⟩ ∧
      done.observation k oldOnly = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Hydra.Completion.GrantRecovery.State
