module

public import HydraCompletionApi.AuthorizedCompletion
public import HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraSemantics.FencedCell
public import HydraSemantics.WithReceipts
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.Completion

/-! Authority replacement, replay, and counterexample laws for authorized completion. -/

namespace Hydra.Completion.Authorized.State

/-- The empty state denotes the empty completion history. -/
public theorem history_empty : empty.history = History.empty := by
  funext key
  rfl

/-- The first terminal commit requires precisely the pending assignment's authority. -/
public theorem resolve_commits_iff (state : State) (key : Key) (assignment : Assignment)
    (outcome : Outcome) :
    (state.resolve key assignment outcome).1 = .committed ↔
      state key = .pending (some assignment) := by
  cases atKey : state key with
  | unknown => simp [resolve, atKey]
  | pending current =>
    by_cases authorized : some assignment = current
    · subst current
      simp [resolve, atKey]
    · simp [resolve, atKey, authorized, Ne.symm authorized]
  | terminal assigned recorded =>
    by_cases authorized : assignment = assigned <;> by_cases same : outcome = recorded <;>
      simp [resolve, atKey, authorized, same]

/-- A recorded decision recognizes exact replay and detects changed outcomes. -/
public theorem resolve_recorded (state : State) (key : Key) (assignment : Assignment)
    (recorded outcome : Outcome) (terminal : state key = .terminal assignment recorded) :
    state.resolve key assignment outcome =
      (if outcome = recorded then .alreadyCommitted else .conflict, state) := by
  simp [resolve, terminal]

/-- After a replacement, the previous assignment cannot commit a first outcome. -/
public theorem stale_after_replacement (state : State) (key : Key) (assignment : Assignment)
    (current : state key = .pending (some assignment)) (outcome : Outcome) :
    let replacement := (state.assign key (some assignment)).2
    replacement.resolve key assignment outcome = (.stale, replacement) := by
  dsimp only
  rw [resolve, (assign_successor state key assignment current).2]
  simp

/-- Projecting away authority too early allows the superseded attempt to commit.
The race applies to a known pending assignment even without any publication. -/
public theorem unguarded_history_after_takeover (state : State) (key : Key) (assignment : Assignment)
    (current : state key = .pending (some assignment)) (outcome : Outcome) :
    let replacement := (state.assign key (some assignment)).2
    (replacement.history.resolve key outcome).1 = .committed ∧
      replacement.resolve key assignment outcome = (.stale, replacement) := by
  dsimp only
  refine ⟨(History.resolve_commits _ key outcome ?_).1,
    stale_after_replacement state key assignment current outcome⟩
  simp [history, History.read, (assign_successor state key assignment current).2, Entry.observe]

open Hydra.Semantics

/-- Reservation, assignment, and resolution are the transitions of this state. -/
public inductive Step : State → State → Prop where
  | reserve (state : State) (key : Key) : Step state (state.reserve key)
  | assign (state : State) (key : Key) (expected : Option Assignment) :
    Step state (state.assign key expected).2
  | resolve (state : State) (key : Key) (assignment : Assignment) (outcome : Outcome) :
    Step state (state.resolve key assignment outcome).2

public theorem Step.assignmentCount_le {before after : State} (step : Step before after)
    (key : Key) : assignmentCount before key ≤ assignmentCount after key := by
  cases step with
  | reserve target =>
    unfold State.reserve
    split
    · rename_i atTarget
      by_cases same : key = target
      · subst target
        simp [assignmentCount, atTarget, Entry.assignment]
      · simp [assignmentCount, Function.update_of_ne same]
    · exact Nat.le_refl _
  | assign target expected =>
    unfold State.assign
    split
    · rename_i current atTarget
      split
      · by_cases same : key = target
        · subst target
          cases current <;> simp [assignmentCount, atTarget, Entry.assignment]
        · simp [assignmentCount, Function.update_of_ne same]
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  | resolve target assignment outcome =>
    unfold State.resolve
    split
    · exact Nat.le_refl _
    · rename_i current atTarget
      split
      · rename_i authorized
        by_cases same : key = target
        · subst target
          simp [assignmentCount, atTarget, ← authorized, Entry.assignment]
        · simp [assignmentCount, Function.update_of_ne same]
      · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _

/-- Assignment authority for one generation embeds into `FencedHom` via `assignmentCount`. -/
@[expose] public def assignmentHom (key : Key) : FencedCell.FencedHom State where
  epoch s := assignmentCount s key
  step := Step
  mono step := step.assignmentCount_le key

/-- Every finite authority history preserves or advances the assignment count of each generation. -/
public theorem assignmentCount_le_of_steps {before after : State}
    (steps : Relation.ReflTransGen Step before after) (key : Key) :
    assignmentCount before key ≤ assignmentCount after key :=
  (assignmentHom key).epoch_le_of_steps steps

/-- A superseded assignment stays stale through every later finite history for
the same generation, including when the later assignment has committed. -/
public theorem stale_through_steps {before after : State}
    (steps : Relation.ReflTransGen Step before after) (key : Key) {previous current : Assignment}
    (assigned : (before key).assignment = some current) (superseded : previous < current)
    (outcome : Outcome) : after.resolve key previous outcome = (.stale, after) := by
  have bound := (assignmentHom key).lt_of_handoff
    (show previous.succ < assignmentCount before key by
      simp [assignmentCount, assigned, Nat.succ_lt_succ superseded])
    steps
  cases recorded : (after key).assignment with
  | none =>
    simp [assignmentHom, assignmentCount, recorded] at bound
  | some latest =>
    simp only [assignmentHom, assignmentCount, recorded] at bound
    have older : previous < latest := Nat.lt_of_succ_lt_succ bound
    apply resolve_stale after key previous outcome
    · intro unknown
      rw [unknown] at recorded
      contradiction
    · simpa [recorded] using Nat.ne_of_lt older

private theorem Step.decisions_subset {before after : State} (step : Step before after) :
    before.history.decisions ⊆ after.history.decisions := by
  cases step with
  | reserve key =>
    rw [history_reserve]
    exact before.history.decisions_subset_reserve key
  | assign key expected =>
    rw [history_assign]
  | resolve key assignment outcome =>
    have correspondence := resolve_history before key assignment outcome
    dsimp only at correspondence
    split at correspondence
    · rw [show (before.resolve key assignment outcome).2.history = before.history
        from congrArg Prod.snd correspondence]
    · rw [show (before.resolve key assignment outcome).2.history =
          (before.history.resolve key outcome).2 from congrArg Prod.snd correspondence]
      exact before.history.decisions_subset_resolve key outcome

/-- Every finite authority history preserves all caller-observable terminal decisions. -/
public theorem decisions_subset_steps {before after : State}
    (steps : Relation.ReflTransGen Step before after) :
    before.history.decisions ⊆ after.history.decisions := by
  induction steps with
  | refl => exact Set.Subset.rfl
  | tail _ step ih => exact ih.trans step.decisions_subset

/-- Project terminal decisions to a `WithReceipts.Map`. -/
@[expose] public def receipts (state : State) : WithReceipts.Map Key Assignment Outcome :=
  fun key => match state key with
    | .terminal assignment outcome => some ⟨assignment, outcome⟩
    | _ => none

/-- The authorized completion state machine preserves every recorded terminal receipt. -/
@[expose] public def receiptsHom : WithReceipts.Hom State Key Assignment Outcome where
  records := receipts
  step := Step
  preserves := by
    intro before after step key rec h
    cases step with
    | reserve target =>
      cases atTarget : before target with
      | unknown =>
        have diff : key ≠ target := by
          intro same
          subst same
          simp [receipts, atTarget] at h
        simpa [reserve, atTarget, receipts, Function.update_of_ne diff] using h
      | pending _ | terminal _ _ =>
        simpa [reserve, atTarget] using h
    | assign target expected =>
      cases atTarget : before target with
      | unknown | terminal _ _ => simpa [assign, atTarget] using h
      | pending current =>
        by_cases agrees : expected = current
        · have diff : key ≠ target := by
            intro same
            subst same
            simp [receipts, atTarget] at h
          simpa [assign, atTarget, agrees, receipts, Function.update_of_ne diff] using h
        · simpa [assign, atTarget, agrees] using h
    | resolve target assignment outcome =>
      cases atTarget : before target with
      | unknown => simpa [resolve, atTarget] using h
      | pending current =>
        by_cases auth : some assignment = current
        · have diff : key ≠ target := by
            intro same
            subst same
            simp [receipts, atTarget] at h
          simpa [resolve, atTarget, auth, receipts, Function.update_of_ne diff] using h
        · simpa [resolve, atTarget, auth] using h
      | terminal assigned recorded =>
        by_cases auth : assignment = assigned <;> by_cases same : outcome = recorded <;>
          simpa [resolve, atTarget, auth, same] using h

/-- Every finite history preserves all previously committed terminal receipts. -/
public theorem receipts_preserves_steps {before after : State}
    (steps : Relation.ReflTransGen Step before after) :
    WithReceipts.Preserves before.receipts after.receipts :=
  receiptsHom.preserves_steps steps

/-- A recorded terminal assignment and outcome survive any finite sequence of steps. -/
public theorem terminal_survives_steps {before after : State}
    (steps : Relation.ReflTransGen Step before after) {key : Key}
    {assignment : Assignment} {outcome : Outcome}
    (recorded : before key = .terminal assignment outcome) :
    after key = .terminal assignment outcome := by
  have h : before.receipts key = some ⟨assignment, outcome⟩ := by simp [receipts, recorded]
  have h' := receiptsHom.record_survives_steps steps h
  change after.receipts key = some ⟨assignment, outcome⟩ at h'
  cases atKey : after key <;> simp [receipts, atKey] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rfl

end Hydra.Completion.Authorized.State

namespace Hydra.Completion.GrantRecovery.State

variable {OperationId Claimant Descriptor : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

private theorem Step.authority_steps {before after : State OperationId Claimant Descriptor}
    (step : Step before after) :
    Relation.ReflTransGen Authorized.State.Step before.authority after.authority := by
  cases step with
  | reserve key => exact .single (.reserve before.authority key)
  | grant key operation request =>
    unfold State.grant
    split
    · exact .single (.assign before.authority key request.expected)
    · exact .refl
  | resolve key claimant assignment outcome =>
    unfold State.resolve
    split
    · exact .refl
    · split
      · exact .single (.resolve before.authority key assignment outcome)
      · exact .refl

/-- A finite history projects to a finite authority history, omitting steps
whose effect is only to read or reject a recorded operation. -/
public theorem authority_steps {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) :
    Relation.ReflTransGen Authorized.State.Step before.authority after.authority := by
  induction steps with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans step.authority_steps

end Hydra.Completion.GrantRecovery.State
