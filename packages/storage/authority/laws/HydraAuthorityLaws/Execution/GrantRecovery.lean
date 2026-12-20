module

public import HydraCompletionApi.GrantRecovery
public import HydraSemantics.WithReceipts
public import HydraSemantics.TwoStageLedger
public import Mathlib.Logic.Relation
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion

/-!
# Recoverable grant laws

Receipt-preservation, step-transition, recovery, and superseded-attempt laws for
recoverable assignment grants, expressed via `WithReceipts.Hom` and
`TwoStageLedger.Journal`.
-/

namespace Hydra.Completion.GrantRecovery.State

open Authorized (Assignment)
open Hydra.Semantics

variable {OperationId Claimant Descriptor : Type*}

/-- Committed delivery occurrences are identified by generation and grant operation. -/
@[expose] public def occurrences (state : State OperationId Claimant Descriptor) :
    Set (Key × OperationId) :=
  { id | ∃ request assignment, state.records id = some ⟨request, .granted assignment⟩ }

/-- Authority selects the identities eligible for dispatch. A journal can
restrict these candidates to occurrences still awaiting acknowledgement. -/
@[expose] public def eligibleDispatches (state : State OperationId Claimant Descriptor) :
    Set (Key × OperationId) :=
  { id | ∃ dispatch, state.pendingDispatch id.1 = some dispatch ∧ dispatch.operation = id.2 }

/-- The current dispatch identifies the eligible operation for its generation. -/
public theorem mem_eligibleDispatches_iff (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) :
    (key, operation) ∈ state.eligibleDispatches ↔
      ∃ dispatch, state.pendingDispatch key = some dispatch ∧ dispatch.operation = operation :=
  Iff.rfl

/-- Polling a successful current grant produces a durable occurrence identity. -/
public theorem pending_dispatch_occurred (state : State OperationId Claimant Descriptor) (key : Key)
    (dispatch : Dispatch OperationId Claimant Descriptor)
    (pending : state.pendingDispatch key = some dispatch) :
    (key, dispatch.operation) ∈ state.occurrences := by
  unfold pendingDispatch at pending
  split at pending <;> try contradiction
  split at pending <;> try contradiction
  cases pending
  rename_i assignment operation record entry current _
  unfold currentRecord at current
  cases hlatest : state.latest key with
  | none => simp [hlatest] at current
  | some op =>
    cases hrec : state.records (key, op) with
    | none => simp [hlatest, hrec] at current
    | some r =>
      simp [hlatest, hrec] at current
      obtain ⟨rfl, rfl⟩ := current
      exact ⟨r.request, assignment, by cases r; simp_all⟩

/-- A currently eligible dispatch is a candidate exactly while its occurrence
awaits acknowledgement. Authority is checked again at the effect. -/
public theorem pending_dispatch_candidate_iff (state : State OperationId Claimant Descriptor)
    (journal : TwoStageLedger.Journal (Key × OperationId)) (known : journal.occurred = state.occurrences)
    (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
    (pending : state.pendingDispatch key = some dispatch) :
    (key, dispatch.operation) ∈ journal.candidates state.eligibleDispatches ↔
      (key, dispatch.operation) ∉ journal.acknowledged := by
  have occurred := pending_dispatch_occurred state key dispatch pending
  have eligible : (key, dispatch.operation) ∈ state.eligibleDispatches := ⟨dispatch, pending, rfl⟩
  change ((key, dispatch.operation) ∈ state.eligibleDispatches ∧
    (key, dispatch.operation) ∈ journal.occurred ∧
    (key, dispatch.operation) ∉ journal.acknowledged) ↔ _
  simp [eligible, known, occurred]

section Steps

variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

/-- Reservation, grant, and resolution are the durable transitions. -/
public inductive Step : State OperationId Claimant Descriptor → State OperationId Claimant Descriptor → Prop
  /-- Create or retain a reservation. -/
  | reserve (state : State OperationId Claimant Descriptor) (key : Key) : Step state (state.reserve key)
  /-- Request a grant or recover its original receipt. -/
  | grant (state : State OperationId Claimant Descriptor) (key : Key)
      (operation : OperationId) (request : Request Claimant Descriptor) :
    Step state (state.grant key operation request).2
  /-- Propose or replay a terminal decision. -/
  | resolve (state : State OperationId Claimant Descriptor) (key : Key)
      (claimant : Claimant) (assignment : Assignment) (outcome : Outcome) :
    Step state (state.resolve key claimant assignment outcome).2

/-- Finite-step receipt preservation witness for recoverable grant states. -/
@[expose] public def receiptsHom :
    WithReceipts.Hom (State OperationId Claimant Descriptor) (Key × OperationId)
      (Request Claimant Descriptor) Receipt where
  records := State.records
  step := Step
  preserves {before after} step := by
    intro op record recorded
    cases step with
    | reserve => exact recorded
    | grant key operation request =>
      unfold State.grant
      split
      · rename_i fresh
        have independent : op ≠ (key, operation) := by
          intro same
          rw [same, fresh] at recorded
          contradiction
        simpa [State.remember, WithReceipts.updateKey, independent] using recorded
      · exact recorded
    | resolve key claimant assignment outcome =>
      unfold State.resolve
      split
      · exact recorded
      · split <;> exact recorded

/-- A receipt and its immutable request survive every subsequent finite history. -/
public theorem records_survive_steps {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) {op : Key × OperationId}
    {record : Record Claimant Descriptor} (recorded : before.records op = some record) :
    after.records op = some record :=
  receiptsHom.record_survives_steps steps recorded

/-- A successful observation of an operation's classification survives every
subsequent finite history. -/
public theorem lookupGrantReceipt_survives_steps {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) (key : Key) (operation : OperationId)
    (request : Request Claimant Descriptor) {result : Result}
    (observed : before.lookupGrantReceipt key operation request = some result) :
    after.lookupGrantReceipt key operation request = some result := by
  cases stored : before.records (key, operation) with
  | none => simp [lookupGrantReceipt, stored] at observed
  | some record =>
    unfold lookupGrantReceipt at observed ⊢
    rw [records_survive_steps steps stored, ← stored]
    exact observed

public theorem authority_resolve_assignment (authority : Authorized.State) (key other : Key)
    (assignment : Assignment) (outcome : Outcome) :
    ((authority.resolve key assignment outcome).2 other).assignment = (authority other).assignment := by
  cases atKey : authority key with
  | unknown => simp [Authorized.State.resolve, atKey]
  | pending current =>
    by_cases authorized : some assignment = current
    · subst current; by_cases same : other = key <;>
        simp [Authorized.State.resolve, atKey, same, Function.update_of_ne, Authorized.Entry.assignment]
    · simp [Authorized.State.resolve, atKey, authorized]
  | terminal assigned recorded =>
    by_cases same : assignment = assigned <;> simp [Authorized.State.resolve, atKey, same]

public theorem authority_reserve_assignment (authority : Authorized.State) (key other : Key) :
    ((authority.reserve key) other).assignment = (authority other).assignment := by
  cases atKey : authority key with
  | unknown => by_cases same : other = key <;>
      simp [Authorized.State.reserve, atKey, same, Function.update_of_ne, Authorized.Entry.assignment]
  | pending | terminal => simp [Authorized.State.reserve, atKey]

/-- Every assigned generation has a recoverable operation record for that assignment,
including after the generation becomes terminal. -/
@[expose] public def Recoverable (state : State OperationId Claimant Descriptor) : Prop :=
  ∀ key assignment, (state.authority key).assignment = some assignment →
    ∃ operation request,
      state.latest key = some operation ∧
        state.records (key, operation) = some ⟨request, .granted assignment⟩

private theorem recoverable_grant (before : State OperationId Claimant Descriptor)
    (recoverable : before.Recoverable) (key : Key) (operation : OperationId)
    (request : Request Claimant Descriptor) : (before.grant key operation request).2.Recoverable := by
  cases existing : before.records (key, operation) with
  | some _ => simpa [grant, existing] using recoverable
  | none =>
    intro other assignment assigned
    have keep := receiptsHom.preserves (Step.grant before key operation request)
    have entry := authority_assign_entry before.authority key other request.expected
    by_cases same : other = key
    · subst other
      cases decision : (before.authority.assign key request.expected).1 with
      | none =>
        simp [decision] at entry
        obtain ⟨op, req, latest, rec⟩ := recoverable key assignment (by simpa [grant, existing, remember, entry] using assigned)
        exact ⟨op, req, by simp [grant, existing, remember, decision, latest], keep _ _ rec⟩
      | some granted =>
        simp [decision] at entry
        have sameAssignment : granted = assignment := by
          simpa [grant, existing, remember, entry, Authorized.Entry.assignment] using assigned
        subst assignment
        exact ⟨operation, request, by simp [grant, existing, remember, decision],
          by simp [grant, existing, remember, decision, WithReceipts.updateKey]⟩
    · simp [same] at entry
      obtain ⟨op, req, latest, rec⟩ := recoverable other assignment (by simpa [grant, existing, remember, entry] using assigned)
      refine ⟨op, req, ?_, keep _ _ rec⟩
      cases decision : (before.authority.assign key request.expected).1 <;>
        simp [grant, existing, remember, decision, same, latest]

private theorem Step.recoverable {before after : State OperationId Claimant Descriptor}
    (step : Step before after) (recoverable : before.Recoverable) : after.Recoverable := by
  cases step with
  | reserve => exact fun k a h => recoverable k a (by simpa [State.reserve, authority_reserve_assignment] using h)
  | grant key op req => exact recoverable_grant before recoverable key op req
  | resolve =>
    unfold State.resolve
    split
    · exact recoverable
    · split
      · exact fun k a h => recoverable k a (by simpa [authority_resolve_assignment] using h)
      · exact recoverable

omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
private theorem recoverable_empty : (empty : State OperationId Claimant Descriptor).Recoverable := by
  intro _ _ h; simp [empty, Authorized.State.empty, Authorized.Entry.assignment] at h

public theorem recoverable_of_steps {state : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step empty state) : state.Recoverable := by
  induction steps with
  | refl => exact recoverable_empty
  | tail _ step ih => exact step.recoverable ih

/-- After any finite history from empty, a current pending assignment has a
dispatch derived from its original operation receipt. -/
public theorem pending_dispatch_of_steps {state : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step empty state) (key : Key) (assignment : Assignment)
    (pending : state.authority key = .pending (some assignment)) :
    ∃ operation request,
      state.records (key, operation) = some ⟨request, .granted assignment⟩ ∧
      state.pendingDispatch key = some ⟨operation, request.claimant, assignment, request.descriptor⟩ := by
  obtain ⟨operation, request, latest, recorded⟩ := recoverable_of_steps steps key assignment (by
    simp [pending, Authorized.Entry.assignment])
  exact ⟨operation, request, recorded, by simp [pendingDispatch, pending, currentRecord, latest, recorded]⟩

private theorem Step.assignment_le {before after : State OperationId Claimant Descriptor}
    (step : Step before after) (key : Key) :
    Authorized.State.assignmentCount before.authority key ≤
      Authorized.State.assignmentCount after.authority key := by
  cases step with
  | reserve => simp [State.reserve, Authorized.State.assignmentCount, authority_reserve_assignment]
  | grant target _ request =>
    unfold State.grant; split
    · simp only [State.remember]
      have entry := authority_assign_entry before.authority target key request.expected
      by_cases same : key = target
      · subst target
        cases atKey : before.authority key with
        | unknown | terminal => simp [Authorized.State.assign, atKey]
        | pending current =>
          by_cases eq : request.expected = current
          · cases current <;> simp [Authorized.State.assignmentCount, Authorized.State.assign, atKey, eq, Authorized.Entry.assignment]
          · simp [Authorized.State.assign, atKey, eq]
      · simp [Authorized.State.assignmentCount, entry, same]
    · exact Nat.le_refl _
  | resolve =>
    unfold State.resolve; split
    · exact Nat.le_refl _
    · split <;> simp [Authorized.State.assignmentCount, authority_resolve_assignment]

private theorem assignmentCount_le_of_steps {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) (key : Key) :
    Authorized.State.assignmentCount before.authority key ≤
      Authorized.State.assignmentCount after.authority key := by
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step ih => exact Nat.le_trans ih (step.assignment_le key)

/-- A superseded worker can recover its original successful receipt without
regaining the ability to commit a terminal decision. -/
public theorem replay_superseded {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) (key : Key) (operation : OperationId)
    (request : Request Claimant Descriptor) (outcome : Outcome) {old newer : Assignment}
    (recorded : before.records (key, operation) = some ⟨request, .granted old⟩)
    (assigned : (before.authority key).assignment = some newer) (superseded : old < newer) :
    after.grant key operation request = (.recorded (.granted old), after) ∧
    after.resolve key request.claimant old outcome = (.stale, after) := by
  refine ⟨replay after key operation request (.granted old) (records_survive_steps steps recorded), ?_⟩
  have bound := assignmentCount_le_of_steps steps key
  unfold Authorized.State.assignmentCount at bound
  rw [assigned] at bound
  cases h : (after.authority key).assignment with
  | none => simp [h] at bound
  | some latest =>
    simp only [h] at bound
    have older : old < latest := Nat.lt_of_lt_of_le superseded (Nat.le_of_succ_le_succ bound)
    have stale := Authorized.State.resolve_stale after.authority key old outcome
      (fun unk => by simp [unk, Authorized.Entry.assignment] at h) (by simp [h, Nat.ne_of_lt older])
    cases entry : after.authority key with
    | unknown => simp [entry, Authorized.Entry.assignment] at h
    | pending _ | terminal _ _ => simp only [resolve, entry]; split <;> simp [stale]

end Steps

end Hydra.Completion.GrantRecovery.State
