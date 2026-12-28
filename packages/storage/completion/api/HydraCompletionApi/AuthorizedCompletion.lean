module

public import HydraCompletionApi.Completion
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

/-- The authority and terminal receipt of one generation, parameterized over
the terminal outcome type. -/
public inductive Entry (Outcome : Type* := by exact Hydra.Completion.Outcome) where
  | unknown
  | pending (assignment : Option Assignment)
  | terminal (assignment : Assignment) (outcome : Outcome)
  deriving DecidableEq, Repr

/-- The caller's observation forgets assignments and their turnover. -/
@[expose] public def Entry.observe {Outcome : Type*} : Entry Outcome → Observation Outcome
  | .unknown => .unknown
  | .pending _ => .pending
  | .terminal _ outcome => .terminal outcome

/-- The assignment most recently granted for the generation. -/
@[expose] public def Entry.assignment {Outcome : Type*} : Entry Outcome → Option Assignment
  | .unknown => none
  | .pending assigned => assigned
  | .terminal assigned _ => some assigned

/-- Functorial action on the terminal outcome carried by an entry. -/
@[expose] public def Entry.map {α β : Type*} (f : α → β) : Entry α → Entry β
  | .unknown => .unknown
  | .pending assigned => .pending assigned
  | .terminal assigned outcome => .terminal assigned (f outcome)

/-- A resolution can be rejected for stale assignment as well as by the history. -/
public inductive ResolveResult where
  | committed
  | alreadyCommitted
  | conflict
  | unknown
  | stale
  deriving DecidableEq, BEq, Repr

/-- A stale proposal has no receipt in the caller's completion history. -/
@[expose] public def ResolveResult.toHistory : ResolveResult → Option Completion.ResolveResult
  | .committed => some .committed
  | .alreadyCommitted => some .alreadyCommitted
  | .conflict => some .conflict
  | .unknown => some .unknown
  | .stale => none

/-- Completion authority is scoped independently to each request generation. -/
public abbrev State (Outcome : Type* := by exact Hydra.Completion.Outcome) := Key → Entry Outcome

namespace State

variable {Outcome : Type*}

/-- Before a reservation there is neither an assignment nor a decision. -/
@[expose] public def empty : State Outcome := fun _ => .unknown

/-- Interpret the state as the caller's completion history. -/
@[expose] public def history (state : State Outcome) : History Outcome :=
  Entry.observe ∘ state

/-- Observe a generation's completion. -/
@[expose] public def read (state : State Outcome) (key : Key) : Observation Outcome :=
  state.history.read key

/-- Functorial projection on the terminal outcomes recorded in a state. -/
@[expose] public def map {Outcome' : Type*} (f : Outcome → Outcome')
    (state : State Outcome) : State Outcome' :=
  Entry.map f ∘ state

/-- Reserve an unknown generation without granting authority to any attempt. -/
@[expose] public def reserve (state : State Outcome) (key : Key) : State Outcome :=
  match state key with
  | .unknown => Function.update state key (.pending none)
  | _ => state

/-- Grant a fresh assignment for a pending generation if the expected assignment
agrees with the current one. An expectation of `none` grants the first assignment. -/
@[expose] public def assign (state : State Outcome) (key : Key) (expected : Option Assignment) :
    Option Assignment × State Outcome :=
  match state key with
  | .pending current =>
    if expected = current then
      let assigned := current.elim 0 Nat.succ
      (some assigned, Function.update state key (.pending (some assigned)))
    else (none, state)
  | _ => (none, state)

/-- Reservation commutes with interpretation into the caller's history. -/
public theorem history_reserve (state : State Outcome) (key : Key) :
    (state.reserve key).history = state.history.reserve key := by
  cases atKey : state key <;>
    simp [reserve, History.reserve, History.read, history, atKey, Entry.observe,
      Function.comp_update]

/-- Assignment and replacement leave the entire caller's history unchanged. -/
public theorem history_assign (state : State Outcome) (key : Key) (expected : Option Assignment) :
    (state.assign key expected).2.history = state.history := by
  cases atKey : state key with
  | unknown | terminal => simp [assign, atKey]
  | pending current =>
    by_cases agrees : expected = current
    · simp [assign, atKey, agrees, history, Function.comp_update, Entry.observe]
    · simp [assign, atKey, agrees]

/-- Mapping outcomes commutes with reservation. -/
public theorem map_reserve {Outcome' : Type*} (f : Outcome → Outcome')
    (state : State Outcome) (key : Key) :
    (state.reserve key).map f = (state.map f).reserve key := by
  cases atKey : state key <;>
    simp [map, reserve, atKey, Entry.map, Function.comp_update]

/-- Mapping outcomes commutes with assignment. -/
public theorem map_assign {Outcome' : Type*} (f : Outcome → Outcome')
    (state : State Outcome) (key : Key) (expected : Option Assignment) :
    (state.assign key expected).map id (map f) = (state.map f).assign key expected := by
  cases atKey : state key with
  | unknown | terminal => simp [map, assign, atKey, Entry.map]
  | pending current =>
    by_cases agrees : expected = current
    · simp [map, assign, atKey, agrees, Entry.map, Function.comp_update]
    · simp [map, assign, atKey, agrees, Entry.map]

/-- Assignment replaces the current pending authority with its successor. -/
public theorem assign_successor (state : State Outcome) (key : Key) (assignment : Assignment)
    (current : state key = .pending (some assignment)) :
    (state.assign key (some assignment)).1 = some assignment.succ ∧
      (state.assign key (some assignment)).2 key = .pending (some assignment.succ) := by
  simp [assign, current]

@[expose] public def assignmentCount (state : State Outcome) (key : Key) : Nat :=
  (state key).assignment.elim 0 Nat.succ

section Resolve

variable [DecidableEq Outcome]

/-- Check authority and record a first terminal decision in one transition.
Replaying the decision requires the recorded assignment and the same outcome. -/
@[expose] public def resolve (state : State Outcome) (key : Key) (assignment : Assignment)
    (outcome : Outcome) : ResolveResult × State Outcome :=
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

/-- An authorized proposal refines the caller's resolution, including its receipt.
A stale proposal denotes no resolution and leaves the history unchanged. -/
public theorem resolve_history (state : State Outcome) (key : Key) (assignment : Assignment)
    (outcome : Outcome) :
    let result := (state.resolve key assignment outcome).1
    let after := (state.resolve key assignment outcome).2
    (result.toHistory, after.history) =
      if result = .stale then (none, state.history)
      else (state.history.resolve key outcome).map some id := by
  cases atKey : state key with
  | unknown =>
    simp [resolve, atKey, history, History.resolve, History.read, Entry.observe,
      ResolveResult.toHistory]
  | pending current =>
    by_cases authorized : some assignment = current <;>
      simp [resolve, atKey, authorized, history, History.resolve, History.read, Entry.observe,
        ResolveResult.toHistory, Function.comp_update]
  | terminal assigned recorded =>
    by_cases authorized : assignment = assigned <;> by_cases same : outcome = recorded <;>
      simp [resolve, atKey, authorized, same, history, History.resolve, History.read,
        Entry.observe, ResolveResult.toHistory]

/-- A known generation rejects a proposal from any assignment it does not recognize. -/
public theorem resolve_stale (state : State Outcome) (key : Key) (assignment : Assignment)
    (outcome : Outcome) (known : state key ≠ .unknown)
    (different : some assignment ≠ (state key).assignment) :
    state.resolve key assignment outcome = (.stale, state) := by
  cases atKey : state key with
  | unknown => exact (known atKey).elim
  | pending current => simpa [resolve, atKey, Entry.assignment] using different
  | terminal assigned recorded =>
    simp [atKey, Entry.assignment] at different
    simp [resolve, atKey, different]

/-- Whether a resolution commits is unaffected by mapping outcomes. -/
public theorem resolve_committed_map_iff {Outcome' : Type*} [DecidableEq Outcome']
    (f : Outcome → Outcome') (state : State Outcome) (key : Key)
    (assignment : Assignment) (outcome : Outcome) :
    ((state.map f).resolve key assignment (f outcome)).1 = .committed ↔
      (state.resolve key assignment outcome).1 = .committed := by
  cases atKey : state key <;>
    simp only [map, resolve, atKey, Entry.map, Function.comp_apply] <;>
    repeat' (split <;> simp_all)

/-- Mapping outcomes commutes with the post-state of resolution. -/
public theorem map_resolve_snd {Outcome' : Type*} [DecidableEq Outcome']
    (f : Outcome → Outcome') (state : State Outcome) (key : Key)
    (assignment : Assignment) (outcome : Outcome) :
    (state.resolve key assignment outcome).2.map f =
      ((state.map f).resolve key assignment (f outcome)).2 := by
  cases atKey : state key <;>
    simp only [map, resolve, atKey, Entry.map, Function.comp_apply] <;>
    repeat' (split <;> simp_all [Function.comp_update, Entry.map])

/-- Reservation, assignment, and resolution are the transitions of this state. -/
public inductive Step : State Outcome → State Outcome → Prop where
  | reserve (state : State Outcome) (key : Key) : Step state (state.reserve key)
  | assign (state : State Outcome) (key : Key) (expected : Option Assignment) :
    Step state (state.assign key expected).2
  | resolve (state : State Outcome) (key : Key) (assignment : Assignment) (outcome : Outcome) :
    Step state (state.resolve key assignment outcome).2

/-- Every finite authority history preserves all caller-observable terminal decisions. -/
public theorem decisions_subset_steps {before after : State Outcome}
    (steps : Relation.ReflTransGen Step before after) :
    before.history.decisions ⊆ after.history.decisions := by
  induction steps with
  | refl => exact Set.Subset.rfl
  | @tail b _ prev step ih =>
    refine ih.trans ?_; cases step with
    | reserve key => rw [history_reserve]; exact History.decisions_subset_reserve _ key
    | assign => rw [history_assign]
    | resolve key assignment outcome =>
      have h := congrArg Prod.snd (resolve_history b key assignment outcome)
      dsimp only at h; split at h <;> rw [h]; exact History.decisions_subset_resolve _ key outcome

end Resolve

end State

end Hydra.Completion.Authorized
