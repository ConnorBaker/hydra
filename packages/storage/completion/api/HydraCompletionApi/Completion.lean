module

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Completion history

A caller observes the resolution of a request generation. A reservation creates a
pending generation. The first accepted terminal decision for that generation
fixes its result. A replay reports whether it agrees with the recorded decision.
The request policy supplies a decision after interpreting attempt reports and
cancellation requests.
-/

namespace Hydra.Completion

/-- The logical request and the particular generation being resolved. -/
public structure Key where
  /-- The identity of the logical request. -/
  request : UInt64
  /-- The generation allocated for the request. -/
  generation : UInt64
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr

/-- A terminal decision about a request generation. -/
public inductive Outcome where
  /-- The generation resolved successfully. -/
  | succeeded
  /-- The generation resolved with failure. -/
  | failed
  /-- The generation was cancelled. -/
  | cancelled
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- The current observation of a request generation, parameterized over the
terminal outcome type. -/
public inductive ObservationOf (Outcome : Type*) where
  /-- No reservation has been made for this key. -/
  | unknown
  /-- The reservation exists and awaits a terminal decision. -/
  | pending
  /-- The reservation has the given terminal decision. -/
  | terminal (outcome : Outcome)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- Functorial action on the terminal outcome carried by an observation. -/
@[expose] public def ObservationOf.map {α β : Type*} (f : α → β) :
    ObservationOf α → ObservationOf β
  | .unknown => .unknown
  | .pending => .pending
  | .terminal outcome => .terminal (f outcome)

/-- The current observation of a request generation. -/
public abbrev Observation := ObservationOf Outcome

/-- How the history responds to a proposed terminal decision. -/
public inductive ResolveResult where
  /-- This decision was accepted for a pending generation. -/
  | committed
  /-- This decision agrees with the existing terminal decision. -/
  | alreadyCommitted
  /-- A different terminal decision has already been recorded. -/
  | conflict
  /-- No reservation has been made for this key. -/
  | unknown
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- A completion history assigns an observation to each request generation. -/
public abbrev HistoryOf (Outcome : Type*) := Key → ObservationOf Outcome

namespace HistoryOf

variable {Outcome : Type*}

/-- Before any reservations, every request generation is unknown. -/
@[expose] public def empty : HistoryOf Outcome := fun _ => .unknown

/-- Observe the requested generation. -/
@[expose] public def read (history : HistoryOf Outcome) (key : Key) : ObservationOf Outcome :=
  history key

/-- Functorial projection on the terminal outcomes recorded in a history. -/
@[expose] public def map {Outcome' : Type*} (f : Outcome → Outcome')
    (history : HistoryOf Outcome) : HistoryOf Outcome' :=
  ObservationOf.map f ∘ history

/-- Create a pending reservation for an unknown generation. Existing reservations remain. -/
@[expose] public def reserve (history : HistoryOf Outcome) (key : Key) : HistoryOf Outcome :=
  match history.read key with
  | .unknown => Function.update history key .pending
  | _ => history

/-- Reserving a key makes an unknown generation pending and preserves every other answer for it. -/
public theorem read_reserve (history : HistoryOf Outcome) (key : Key) :
    (history.reserve key).read key =
      match history.read key with
      | .unknown => .pending
      | observation => observation := by
  cases observed : history.read key <;> simp only [reserve, observed]
  exact Function.update_self _ _ _

/-- No reservation for one generation changes the observation of a different key. -/
public theorem read_reserve_of_ne (history : HistoryOf Outcome) {key other : Key}
    (different : other ≠ key) :
    (history.reserve key).read other = history.read other := by
  cases observed : history.read key <;> simp only [reserve, observed]
  exact Function.update_of_ne different _ _

/-- The terminal decisions established by the history. -/
@[expose] public def decisions (history : HistoryOf Outcome) : Set (Key × Outcome) :=
  { decision | history.read decision.1 = .terminal decision.2 }

/-- Reserving any generation preserves all terminal decisions. -/
public theorem decisions_subset_reserve (history : HistoryOf Outcome) (key : Key) :
    history.decisions ⊆ (history.reserve key).decisions := by
  rintro ⟨other, outcome⟩ recorded
  change history.read other = .terminal outcome at recorded
  change (history.reserve key).read other = .terminal outcome
  by_cases same : other = key
  · subst other
    rw [read_reserve, recorded]
  · exact (read_reserve_of_ne history same).trans recorded

section Resolve

variable [DecidableEq Outcome]

/-- Propose a terminal decision and return its receipt together with the revised history. -/
@[expose] public def resolve (history : HistoryOf Outcome) (key : Key) (outcome : Outcome) :
    ResolveResult × HistoryOf Outcome :=
  match history.read key with
  | .unknown => (.unknown, history)
  | .pending => (.committed, Function.update history key (.terminal outcome))
  | .terminal recorded =>
    (if outcome = recorded then .alreadyCommitted else .conflict, history)

/-- A terminal decision changes the observation precisely when the generation is pending. -/
public theorem read_resolve (history : HistoryOf Outcome) (key : Key) (outcome : Outcome) :
    (history.resolve key outcome).2.read key =
      match history.read key with
      | .pending => .terminal outcome
      | observation => observation := by
  cases observed : history.read key <;> simp only [resolve, observed]
  exact Function.update_self _ _ _

/-- A resolution leaves every other request generation's observation intact. -/
public theorem read_resolve_of_ne (history : HistoryOf Outcome) {key other : Key}
    (different : other ≠ key) (outcome : Outcome) :
    (history.resolve key outcome).2.read other = history.read other := by
  cases observed : history.read key <;> simp only [resolve, observed]
  exact Function.update_of_ne different _ _

/-- A pending generation accepts the decision and exposes it to subsequent reads. -/
public theorem resolve_commits (history : HistoryOf Outcome) (key : Key) (outcome : Outcome)
    (pending : history.read key = .pending) :
    (history.resolve key outcome).1 = .committed ∧
      (history.resolve key outcome).2.read key = .terminal outcome := by
  rw [resolve, pending]
  exact ⟨rfl, Function.update_self _ _ _⟩

/-- Resolution without a reservation is rejected and preserves the history. -/
public theorem resolve_unknown (history : HistoryOf Outcome) (key : Key) (outcome : Outcome)
    (unknown : history.read key = .unknown) :
    history.resolve key outcome = (.unknown, history) := by
  simp [resolve, unknown]

/-- Replaying the recorded decision succeeds and leaves the history unchanged. -/
public theorem resolve_replay (history : HistoryOf Outcome) (key : Key) (outcome : Outcome)
    (recorded : history.read key = .terminal outcome) :
    history.resolve key outcome = (.alreadyCommitted, history) := by
  simp [resolve, recorded]

/-- A different decision conflicts and leaves the history unchanged. -/
public theorem resolve_conflict (history : HistoryOf Outcome) (key : Key) {outcome recorded : Outcome}
    (known : history.read key = .terminal recorded) (different : outcome ≠ recorded) :
    history.resolve key outcome = (.conflict, history) := by
  simp [resolve, known, different]

/-- Proposing a resolution preserves all decisions already recorded, even across generations. -/
public theorem decisions_subset_resolve (history : HistoryOf Outcome) (key : Key) (outcome : Outcome) :
    history.decisions ⊆ (history.resolve key outcome).2.decisions := by
  rintro ⟨other, previousOutcome⟩ recorded
  change history.read other = .terminal previousOutcome at recorded
  change (history.resolve key outcome).2.read other = .terminal previousOutcome
  by_cases same : other = key
  · subst other
    rw [read_resolve, recorded]
  · exact (read_resolve_of_ne history same outcome).trans recorded

end Resolve

end HistoryOf

/-- A completion history assigns an observation to each request generation. -/
public abbrev History := HistoryOf Outcome

namespace History

/-- Before any reservations, every request generation is unknown. -/
public abbrev empty : History := HistoryOf.empty

/-- Observe the requested generation. -/
public abbrev read (history : History) (key : Key) : Observation :=
  HistoryOf.read history key

/-- Create a pending reservation for an unknown generation. Existing reservations remain. -/
public abbrev reserve (history : History) (key : Key) : History :=
  HistoryOf.reserve history key

/-- Propose a terminal decision and return its receipt together with the revised history. -/
public abbrev resolve (history : History) (key : Key) (outcome : Outcome) :
    ResolveResult × History :=
  HistoryOf.resolve history key outcome

/-- Reserving a key makes an unknown generation pending and preserves every other answer for it. -/
public theorem read_reserve (history : History) (key : Key) :
    (history.reserve key).read key =
      match history.read key with
      | .unknown => .pending
      | observation => observation := by
  have h := HistoryOf.read_reserve history key
  cases observed : history.read key <;>
    simpa [History.read, History.reserve, observed] using h

/-- No reservation for one generation changes the observation of a different key. -/
public theorem read_reserve_of_ne (history : History) {key other : Key} (different : other ≠ key) :
    (history.reserve key).read other = history.read other :=
  HistoryOf.read_reserve_of_ne history different

/-- A terminal decision changes the observation precisely when the generation is pending. -/
public theorem read_resolve (history : History) (key : Key) (outcome : Outcome) :
    (history.resolve key outcome).2.read key =
      match history.read key with
      | .pending => .terminal outcome
      | observation => observation := by
  have h := HistoryOf.read_resolve history key outcome
  cases observed : history.read key <;>
    simpa [History.read, History.resolve, observed] using h

/-- A resolution leaves every other request generation's observation intact. -/
public theorem read_resolve_of_ne (history : History) {key other : Key} (different : other ≠ key)
    (outcome : Outcome) : (history.resolve key outcome).2.read other = history.read other :=
  HistoryOf.read_resolve_of_ne history different outcome

/-- A pending generation accepts the decision and exposes it to subsequent reads. -/
public theorem resolve_commits (history : History) (key : Key) (outcome : Outcome)
    (pending : history.read key = .pending) :
    (history.resolve key outcome).1 = .committed ∧
      (history.resolve key outcome).2.read key = .terminal outcome :=
  HistoryOf.resolve_commits history key outcome pending

/-- Resolution without a reservation is rejected and preserves the history. -/
public theorem resolve_unknown (history : History) (key : Key) (outcome : Outcome)
    (unknown : history.read key = .unknown) :
    history.resolve key outcome = (.unknown, history) :=
  HistoryOf.resolve_unknown history key outcome unknown

/-- Replaying the recorded decision succeeds and leaves the history unchanged. -/
public theorem resolve_replay (history : History) (key : Key) (outcome : Outcome)
    (recorded : history.read key = .terminal outcome) :
    history.resolve key outcome = (.alreadyCommitted, history) :=
  HistoryOf.resolve_replay history key outcome recorded

/-- A different decision conflicts and leaves the history unchanged. -/
public theorem resolve_conflict (history : History) (key : Key) {outcome recorded : Outcome}
    (known : history.read key = .terminal recorded) (different : outcome ≠ recorded) :
    history.resolve key outcome = (.conflict, history) :=
  HistoryOf.resolve_conflict history key known different

/-- The terminal decisions established by the history. -/
public abbrev decisions (history : History) : Set (Key × Outcome) :=
  HistoryOf.decisions history

/-- Reserving any generation preserves all terminal decisions. -/
public theorem decisions_subset_reserve (history : History) (key : Key) :
    history.decisions ⊆ (history.reserve key).decisions :=
  HistoryOf.decisions_subset_reserve history key

/-- Proposing a resolution preserves all decisions already recorded, even across generations. -/
public theorem decisions_subset_resolve (history : History) (key : Key) (outcome : Outcome) :
    history.decisions ⊆ (history.resolve key outcome).2.decisions :=
  HistoryOf.decisions_subset_resolve history key outcome

end History

end Hydra.Completion
