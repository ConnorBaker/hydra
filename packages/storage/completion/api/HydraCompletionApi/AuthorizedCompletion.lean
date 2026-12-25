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
public inductive EntryOf (Outcome : Type*) where
  | unknown
  | pending (assignment : Option Assignment)
  | terminal (assignment : Assignment) (outcome : Outcome)
  deriving DecidableEq, Repr

/-- The caller's observation forgets assignments and their turnover. -/
@[expose] public def EntryOf.observe {Outcome : Type*} : EntryOf Outcome → ObservationOf Outcome
  | .unknown => .unknown
  | .pending _ => .pending
  | .terminal _ outcome => .terminal outcome

/-- The assignment most recently granted for the generation. -/
@[expose] public def EntryOf.assignment {Outcome : Type*} : EntryOf Outcome → Option Assignment
  | .unknown => none
  | .pending assigned => assigned
  | .terminal assigned _ => some assigned

/-- Functorial action on the terminal outcome carried by an entry. -/
@[expose] public def EntryOf.map {α β : Type*} (f : α → β) : EntryOf α → EntryOf β
  | .unknown => .unknown
  | .pending assigned => .pending assigned
  | .terminal assigned outcome => .terminal assigned (f outcome)

/-- The authority and terminal receipt of one generation. -/
public abbrev Entry := EntryOf Outcome

/-- The caller's observation forgets assignments and their turnover. -/
public abbrev Entry.observe : Entry → Observation := EntryOf.observe

/-- The assignment most recently granted for the generation. -/
public abbrev Entry.assignment : Entry → Option Assignment := EntryOf.assignment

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
public abbrev StateOf (Outcome : Type*) := Key → EntryOf Outcome

namespace StateOf

variable {Outcome : Type*}

/-- Before a reservation there is neither an assignment nor a decision. -/
@[expose] public def empty : StateOf Outcome := fun _ => .unknown

/-- Interpret the state as the caller's completion history. -/
@[expose] public def history (state : StateOf Outcome) : HistoryOf Outcome :=
  EntryOf.observe ∘ state

/-- Observe a generation's completion. -/
@[expose] public def read (state : StateOf Outcome) (key : Key) : ObservationOf Outcome :=
  state.history.read key

/-- Functorial projection on the terminal outcomes recorded in a state. -/
@[expose] public def map {Outcome' : Type*} (f : Outcome → Outcome')
    (state : StateOf Outcome) : StateOf Outcome' :=
  EntryOf.map f ∘ state

/-- Reserve an unknown generation without granting authority to any attempt. -/
@[expose] public def reserve (state : StateOf Outcome) (key : Key) : StateOf Outcome :=
  match state key with
  | .unknown => Function.update state key (.pending none)
  | _ => state

/-- Grant a fresh assignment for a pending generation if the expected assignment
agrees with the current one. An expectation of `none` grants the first assignment. -/
@[expose] public def assign (state : StateOf Outcome) (key : Key) (expected : Option Assignment) :
    Option Assignment × StateOf Outcome :=
  match state key with
  | .pending current =>
    if expected = current then
      let assigned := current.elim 0 Nat.succ
      (some assigned, Function.update state key (.pending (some assigned)))
    else (none, state)
  | _ => (none, state)

/-- Reservation commutes with interpretation into the caller's history. -/
public theorem history_reserve (state : StateOf Outcome) (key : Key) :
    (state.reserve key).history = state.history.reserve key := by
  cases atKey : state key <;>
    simp [reserve, HistoryOf.reserve, HistoryOf.read, history, atKey, EntryOf.observe,
      Function.comp_update]

/-- Assignment and replacement leave the entire caller's history unchanged. -/
public theorem history_assign (state : StateOf Outcome) (key : Key) (expected : Option Assignment) :
    (state.assign key expected).2.history = state.history := by
  cases atKey : state key with
  | unknown | terminal => simp [assign, atKey]
  | pending current =>
    by_cases agrees : expected = current
    · simp [assign, atKey, agrees, history, Function.comp_update, EntryOf.observe]
    · simp [assign, atKey, agrees]

/-- Mapping outcomes commutes with reservation. -/
public theorem map_reserve {Outcome' : Type*} (f : Outcome → Outcome')
    (state : StateOf Outcome) (key : Key) :
    (state.reserve key).map f = (state.map f).reserve key := by
  cases atKey : state key <;>
    simp [map, reserve, atKey, EntryOf.map, Function.comp_update]

/-- Mapping outcomes commutes with assignment. -/
public theorem map_assign {Outcome' : Type*} (f : Outcome → Outcome')
    (state : StateOf Outcome) (key : Key) (expected : Option Assignment) :
    (state.assign key expected).map id (map f) = (state.map f).assign key expected := by
  cases atKey : state key with
  | unknown | terminal => simp [map, assign, atKey, EntryOf.map]
  | pending current =>
    by_cases agrees : expected = current
    · simp [map, assign, atKey, agrees, EntryOf.map, Function.comp_update]
    · simp [map, assign, atKey, agrees, EntryOf.map]

/-- Assignment replaces the current pending authority with its successor. -/
public theorem assign_successor (state : StateOf Outcome) (key : Key) (assignment : Assignment)
    (current : state key = .pending (some assignment)) :
    (state.assign key (some assignment)).1 = some assignment.succ ∧
      (state.assign key (some assignment)).2 key = .pending (some assignment.succ) := by
  simp [assign, current]

@[expose] public def assignmentCount (state : StateOf Outcome) (key : Key) : Nat :=
  (state key).assignment.elim 0 Nat.succ

section Resolve

variable [DecidableEq Outcome]

/-- Check authority and record a first terminal decision in one transition.
Replaying the decision requires the recorded assignment and the same outcome. -/
@[expose] public def resolve (state : StateOf Outcome) (key : Key) (assignment : Assignment)
    (outcome : Outcome) : ResolveResult × StateOf Outcome :=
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
public theorem resolve_history (state : StateOf Outcome) (key : Key) (assignment : Assignment)
    (outcome : Outcome) :
    let result := (state.resolve key assignment outcome).1
    let after := (state.resolve key assignment outcome).2
    (result.toHistory, after.history) =
      if result = .stale then (none, state.history)
      else (state.history.resolve key outcome).map some id := by
  cases atKey : state key with
  | unknown =>
    simp [resolve, atKey, history, HistoryOf.resolve, HistoryOf.read, EntryOf.observe,
      ResolveResult.toHistory]
  | pending current =>
    by_cases authorized : some assignment = current <;>
      simp [resolve, atKey, authorized, history, HistoryOf.resolve, HistoryOf.read, EntryOf.observe,
        ResolveResult.toHistory, Function.comp_update]
  | terminal assigned recorded =>
    by_cases authorized : assignment = assigned <;> by_cases same : outcome = recorded <;>
      simp [resolve, atKey, authorized, same, history, HistoryOf.resolve, HistoryOf.read,
        EntryOf.observe, ResolveResult.toHistory]

/-- A known generation rejects a proposal from any assignment it does not recognize. -/
public theorem resolve_stale (state : StateOf Outcome) (key : Key) (assignment : Assignment)
    (outcome : Outcome) (known : state key ≠ .unknown)
    (different : some assignment ≠ (state key).assignment) :
    state.resolve key assignment outcome = (.stale, state) := by
  cases atKey : state key with
  | unknown => exact (known atKey).elim
  | pending current => simpa [resolve, atKey, EntryOf.assignment] using different
  | terminal assigned recorded =>
    simp [atKey, EntryOf.assignment] at different
    simp [resolve, atKey, different]

/-- Whether a resolution commits is unaffected by mapping outcomes. -/
public theorem resolve_committed_map_iff {Outcome' : Type*} [DecidableEq Outcome']
    (f : Outcome → Outcome') (state : StateOf Outcome) (key : Key)
    (assignment : Assignment) (outcome : Outcome) :
    ((state.map f).resolve key assignment (f outcome)).1 = .committed ↔
      (state.resolve key assignment outcome).1 = .committed := by
  cases atKey : state key with
  | unknown => simp [map, resolve, atKey, EntryOf.map]
  | pending current =>
    by_cases authorized : some assignment = current <;>
      simp [map, resolve, atKey, authorized, EntryOf.map]
  | terminal assigned recorded =>
    by_cases authorized : assignment = assigned
    · by_cases same : outcome = recorded <;>
        by_cases sameF : f outcome = f recorded <;>
        simp [map, resolve, atKey, authorized, same, sameF, EntryOf.map]
    · simp [map, resolve, atKey, authorized, EntryOf.map]

/-- Mapping outcomes commutes with the post-state of resolution. -/
public theorem map_resolve_snd {Outcome' : Type*} [DecidableEq Outcome']
    (f : Outcome → Outcome') (state : StateOf Outcome) (key : Key)
    (assignment : Assignment) (outcome : Outcome) :
    (state.resolve key assignment outcome).2.map f =
      ((state.map f).resolve key assignment (f outcome)).2 := by
  cases atKey : state key with
  | unknown => simp [map, resolve, atKey, EntryOf.map]
  | pending current =>
    by_cases authorized : some assignment = current
    · simp [map, resolve, atKey, authorized, EntryOf.map, Function.comp_update]
    · simp [map, resolve, atKey, authorized, EntryOf.map]
  | terminal assigned recorded =>
    by_cases authorized : assignment = assigned
    · by_cases same : outcome = recorded <;>
        by_cases sameF : f outcome = f recorded <;>
        simp [map, resolve, atKey, authorized, same, sameF, EntryOf.map]
    · simp [map, resolve, atKey, authorized, EntryOf.map]

end Resolve

end StateOf

/-- Completion authority is scoped independently to each request generation. -/
public abbrev State := StateOf Outcome

namespace State

/-- Before a reservation there is neither an assignment nor a decision. -/
public abbrev empty : State := StateOf.empty

/-- Interpret the state as the caller's completion history. -/
public abbrev history (state : State) : History := StateOf.history state

/-- Observe a generation's completion. -/
public abbrev read (state : State) (key : Key) : Observation := StateOf.read state key

/-- Reserve an unknown generation without granting authority to any attempt. -/
public abbrev reserve (state : State) (key : Key) : State := StateOf.reserve state key

/-- Grant a fresh assignment for a pending generation if the expected assignment
agrees with the current one. An expectation of `none` grants the first assignment. -/
public abbrev assign (state : State) (key : Key) (expected : Option Assignment) :
    Option Assignment × State :=
  StateOf.assign state key expected

/-- Check authority and record a first terminal decision in one transition.
Replaying the decision requires the recorded assignment and the same outcome. -/
public abbrev resolve (state : State) (key : Key) (assignment : Assignment) (outcome : Outcome) :
    ResolveResult × State :=
  StateOf.resolve state key assignment outcome

/-- Reservation commutes with interpretation into the caller's history. -/
public theorem history_reserve (state : State) (key : Key) :
    (state.reserve key).history = state.history.reserve key :=
  StateOf.history_reserve state key

/-- Assignment and replacement leave the entire caller's history unchanged. -/
public theorem history_assign (state : State) (key : Key) (expected : Option Assignment) :
    (state.assign key expected).2.history = state.history :=
  StateOf.history_assign state key expected

/-- An authorized proposal refines the caller's resolution, including its receipt.
A stale proposal denotes no resolution and leaves the history unchanged. -/
public theorem resolve_history (state : State) (key : Key) (assignment : Assignment)
    (outcome : Outcome) :
    let result := (state.resolve key assignment outcome).1
    let after := (state.resolve key assignment outcome).2
    (result.toHistory, after.history) =
      if result = .stale then (none, state.history)
      else (state.history.resolve key outcome).map some id :=
  StateOf.resolve_history state key assignment outcome

/-- A known generation rejects a proposal from any assignment it does not recognize. -/
public theorem resolve_stale (state : State) (key : Key) (assignment : Assignment) (outcome : Outcome)
    (known : state key ≠ .unknown) (different : some assignment ≠ (state key).assignment) :
    state.resolve key assignment outcome = (.stale, state) :=
  StateOf.resolve_stale state key assignment outcome known different

/-- Assignment replaces the current pending authority with its successor. -/
public theorem assign_successor (state : State) (key : Key) (assignment : Assignment)
    (current : state key = .pending (some assignment)) :
    (state.assign key (some assignment)).1 = some assignment.succ ∧
      (state.assign key (some assignment)).2 key = .pending (some assignment.succ) :=
  StateOf.assign_successor state key assignment current

public abbrev assignmentCount (state : State) (key : Key) : Nat :=
  StateOf.assignmentCount state key

end State

end Hydra.Completion.Authorized
