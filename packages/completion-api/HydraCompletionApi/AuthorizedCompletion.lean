module

public import HydraCompletionApi.Completion
public import Mathlib.Logic.Relation
import all HydraCompletionApi.Completion

/-!
# Authority to commit a terminal decision

A reservation identifies a logical generation. Within a pending generation,
the current assignment identifies which attempt may make its terminal decision.
Replacing the assignment leaves the caller's observation pending. A terminal
decision records its assignment so that the same proposal can recover its
receipt after an uncertain response.

Assignment numbers model fresh authority within a generation. The coordinator's
choice of when to replace an assignment and the authority at an external
publication destination are separate contracts.

An assignment records the right to propose a worker decision. The policy for a
caller withdrawing a pending reservation before an assignment, the credentials
of the assigned worker, and recovery of uncertain assignment grants belong to
the protocols interpreting these transitions.
-/

namespace Hydra.Completion.Authorized

/-- The identity of one assignment within a request generation. -/
public abbrev Assignment := Nat

/-- The authority and terminal receipt of one generation. -/
public inductive Entry where
  | unknown
  | pending (assignment : Option Assignment)
  | terminal (assignment : Assignment) (outcome : Outcome)
  deriving DecidableEq, Repr

/-- The caller's observation forgets assignments and their turnover. -/
public def Entry.observe : Entry → Observation
  | .unknown => .unknown
  | .pending _ => .pending
  | .terminal _ outcome => .terminal outcome

/-- The assignment most recently granted for the generation. -/
public def Entry.assignment : Entry → Option Assignment
  | .unknown => none
  | .pending assigned => assigned
  | .terminal assigned _ => some assigned

/-- A resolution can be rejected for stale assignment as well as by the history. -/
public inductive ResolveResult where
  | committed
  | alreadyCommitted
  | conflict
  | unknown
  | stale
  deriving DecidableEq, BEq, Repr

/-- A stale proposal has no receipt in the caller's completion history. -/
public def ResolveResult.toHistory : ResolveResult → Option Completion.ResolveResult
  | .committed => some .committed
  | .alreadyCommitted => some .alreadyCommitted
  | .conflict => some .conflict
  | .unknown => some .unknown
  | .stale => none

/-- Completion authority is scoped independently to each request generation. -/
public abbrev State := Key → Entry

namespace State

/-- Before a reservation there is neither an assignment nor a decision. -/
public def empty : State := fun _ => .unknown

/-- Interpret the state as the caller's completion history. -/
public def history (state : State) : History := Entry.observe ∘ state

/-- Observe a generation's completion. -/
public def read (state : State) (key : Key) : Observation := state.history.read key

/-- Reserve an unknown generation without granting authority to any attempt. -/
public def reserve (state : State) (key : Key) : State :=
  match state key with
  | .unknown => Function.update state key (.pending none)
  | _ => state

/-- Grant a fresh assignment for a pending generation if the expected assignment
agrees with the current one. An expectation of `none` grants the first assignment. -/
public def assign (state : State) (key : Key) (expected : Option Assignment) :
    Option Assignment × State :=
  match state key with
  | .pending current =>
    if expected = current then
      let assigned := current.elim 0 Nat.succ
      (some assigned, Function.update state key (.pending (some assigned)))
    else (none, state)
  | _ => (none, state)

/-- Check authority and record a first terminal decision in one transition.
Replaying the decision requires the recorded assignment and the same outcome. -/
public def resolve (state : State) (key : Key) (assignment : Assignment) (outcome : Outcome) :
    ResolveResult × State :=
  match state key with
  | .unknown => (.unknown, state)
  | .pending current =>
    if some assignment = current then
      (.committed, Function.update state key (.terminal assignment outcome))
    else (.stale, state)
  | .terminal assigned recorded =>
    if assignment = assigned then
      (if outcome = recorded then .alreadyCommitted else .conflict, state)
    else (.stale, state)

/-- The empty state denotes the empty completion history. -/
public theorem history_empty : empty.history = History.empty := by
  funext key
  rfl

/-- Reservation commutes with interpretation into the caller's history. -/
public theorem history_reserve (state : State) (key : Key) :
    (state.reserve key).history = state.history.reserve key := by
  cases atKey : state key <;>
    simp [reserve, History.reserve, History.read, history, atKey, Entry.observe, Function.comp_update]

/-- Assignment and replacement leave the entire caller's history unchanged. -/
public theorem history_assign (state : State) (key : Key) (expected : Option Assignment) :
    (state.assign key expected).2.history = state.history := by
  cases atKey : state key with
  | unknown | terminal => simp [assign, atKey]
  | pending current =>
    by_cases agrees : expected = current
    · simp [assign, atKey, agrees, history, Function.comp_update, Entry.observe]
    · simp [assign, atKey, agrees]

/-- An authorized proposal refines the caller's resolution, including its receipt.
A stale proposal denotes no resolution and leaves the history unchanged. -/
public theorem resolve_history (state : State) (key : Key) (assignment : Assignment)
    (outcome : Outcome) :
    let result := (state.resolve key assignment outcome).1
    let after := (state.resolve key assignment outcome).2
    (result.toHistory, after.history) =
      if result = .stale then (none, state.history)
      else (state.history.resolve key outcome).map some id := by
  cases atKey : state key with
  | unknown =>
    simp [resolve, atKey, history, History.resolve, History.read, Entry.observe, ResolveResult.toHistory]
  | pending current =>
    by_cases authorized : some assignment = current <;>
      simp [resolve, atKey, authorized, history, History.resolve, History.read, Entry.observe,
        ResolveResult.toHistory, Function.comp_update]
  | terminal assigned recorded =>
    by_cases authorized : assignment = assigned <;> by_cases same : outcome = recorded <;>
      simp [resolve, atKey, authorized, same, history, History.resolve, History.read, Entry.observe,
        ResolveResult.toHistory]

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

/-- A known generation rejects a proposal from any assignment it does not recognize. -/
public theorem resolve_stale (state : State) (key : Key) (assignment : Assignment) (outcome : Outcome)
    (known : state key ≠ .unknown) (different : some assignment ≠ (state key).assignment) :
    state.resolve key assignment outcome = (.stale, state) := by
  cases atKey : state key with
  | unknown => exact (known atKey).elim
  | pending current => simpa [resolve, atKey, Entry.assignment] using different
  | terminal assigned recorded =>
    simp [atKey, Entry.assignment] at different
    simp [resolve, atKey, different]

/-- A recorded decision recognizes exact replay and detects changed outcomes. -/
public theorem resolve_recorded (state : State) (key : Key) (assignment : Assignment)
    (recorded outcome : Outcome) (terminal : state key = .terminal assignment recorded) :
    state.resolve key assignment outcome =
      (if outcome = recorded then .alreadyCommitted else .conflict, state) := by
  simp [resolve, terminal]

/-- Assignment replaces the current pending authority with its successor. -/
public theorem assign_successor (state : State) (key : Key) (assignment : Assignment)
    (current : state key = .pending (some assignment)) :
    (state.assign key (some assignment)).1 = some assignment.succ ∧
      (state.assign key (some assignment)).2 key = .pending (some assignment.succ) := by
  simp [assign, current]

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

/-- Reservation, assignment, and resolution are the transitions of this state. -/
public inductive Step : State → State → Prop where
  | reserve (state : State) (key : Key) : Step state (state.reserve key)
  | assign (state : State) (key : Key) (expected : Option Assignment) :
    Step state (state.assign key expected).2
  | resolve (state : State) (key : Key) (assignment : Assignment) (outcome : Outcome) :
    Step state (state.resolve key assignment outcome).2

private def assignmentCount (state : State) (key : Key) : Nat :=
  (state key).assignment.elim 0 Nat.succ

private theorem Step.assignmentCount_le {before after : State} (step : Step before after)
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

private theorem assignmentCount_le_of_steps {before after : State}
    (steps : Relation.ReflTransGen Step before after) (key : Key) :
    assignmentCount before key ≤ assignmentCount after key := by
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step ih => exact Nat.le_trans ih (step.assignmentCount_le key)

/-- A superseded assignment stays stale through every later finite history for
the same generation, including when the later assignment has committed. -/
public theorem stale_through_steps {before after : State}
    (steps : Relation.ReflTransGen Step before after) (key : Key) {previous current : Assignment}
    (assigned : (before key).assignment = some current) (superseded : previous < current)
    (outcome : Outcome) : after.resolve key previous outcome = (.stale, after) := by
  have bound := assignmentCount_le_of_steps steps key
  unfold assignmentCount at bound
  rw [assigned] at bound
  cases recorded : (after key).assignment with
  | none => simp [recorded] at bound
  | some latest =>
    rw [recorded] at bound
    have older : previous < latest := Nat.lt_of_lt_of_le superseded (Nat.le_of_succ_le_succ bound)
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

end State

end Hydra.Completion.Authorized
