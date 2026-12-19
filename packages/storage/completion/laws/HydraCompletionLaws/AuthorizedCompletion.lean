module

public import HydraCompletionApi.AuthorizedCompletion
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

end Hydra.Completion.Authorized.State
