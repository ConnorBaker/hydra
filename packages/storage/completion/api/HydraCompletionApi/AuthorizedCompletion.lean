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

/-- The authority and terminal receipt of one generation. -/
public inductive Entry where
  | unknown
  | pending (assignment : Option Assignment)
  | terminal (assignment : Assignment) (outcome : Outcome)
  deriving DecidableEq, Repr

/-- The caller's observation forgets assignments and their turnover. -/
@[expose] public def Entry.observe : Entry → Observation
  | .unknown => .unknown
  | .pending _ => .pending
  | .terminal _ outcome => .terminal outcome

/-- The assignment most recently granted for the generation. -/
@[expose] public def Entry.assignment : Entry → Option Assignment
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
@[expose] public def ResolveResult.toHistory : ResolveResult → Option Completion.ResolveResult
  | .committed => some .committed
  | .alreadyCommitted => some .alreadyCommitted
  | .conflict => some .conflict
  | .unknown => some .unknown
  | .stale => none

/-- Completion authority is scoped independently to each request generation. -/
public abbrev State := Key → Entry

namespace State

/-- Before a reservation there is neither an assignment nor a decision. -/
@[expose] public def empty : State := fun _ => .unknown

/-- Interpret the state as the caller's completion history. -/
@[expose] public def history (state : State) : History := Entry.observe ∘ state

/-- Observe a generation's completion. -/
@[expose] public def read (state : State) (key : Key) : Observation := state.history.read key

/-- Reserve an unknown generation without granting authority to any attempt. -/
@[expose] public def reserve (state : State) (key : Key) : State :=
  match state key with
  | .unknown => Function.update state key (.pending none)
  | _ => state

/-- Grant a fresh assignment for a pending generation if the expected assignment
agrees with the current one. An expectation of `none` grants the first assignment. -/
@[expose] public def assign (state : State) (key : Key) (expected : Option Assignment) :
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
@[expose] public def resolve (state : State) (key : Key) (assignment : Assignment) (outcome : Outcome) :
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

/-- Assignment replaces the current pending authority with its successor. -/
public theorem assign_successor (state : State) (key : Key) (assignment : Assignment)
    (current : state key = .pending (some assignment)) :
    (state.assign key (some assignment)).1 = some assignment.succ ∧
      (state.assign key (some assignment)).2 key = .pending (some assignment.succ) := by
  simp [assign, current]

@[expose] public def assignmentCount (state : State) (key : Key) : Nat :=
  (state key).assignment.elim 0 Nat.succ

end State

end Hydra.Completion.Authorized
