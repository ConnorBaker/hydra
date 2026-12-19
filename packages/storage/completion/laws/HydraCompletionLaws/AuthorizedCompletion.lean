module

public import HydraCompletionApi.AuthorizedCompletion
public import HydraSemantics.WithReceipts
import all HydraCompletionApi.AuthorizedCompletion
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
