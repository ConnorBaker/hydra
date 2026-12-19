module

public import HydraAuthorityLaws.Execution.BackendSubstitution
import all HydraAuthorityLaws.Execution.BackendSubstitution
import all HydraCompletionApi.Completion

/-! Two ports with disjoint event tags. Compare finite visible histories
from specified initial states. Independent implementations are one sufficient
case. A shared authority may constrain the order of different ports. -/

namespace Hydra.BackendSubstitution

open Cslib

variable {X Y A B : Type*}

/-- Accept arbitrary actions of the other port without touching this state.
Private steps remain private and local to the original backend. -/
private def listen (A : Type*) (right : LTS Y (Option B)) : LTS Y (Option (A ⊕ B)) where
  Tr s event t := match event with
    | none => right.Tr s none t
    | some (.inl _) => s = t
    | some (.inr b) => right.Tr s (some b) t

private theorem observes_listen (right : LTS Y (Option B)) (s t : Y) (events : List (A ⊕ B)) :
    Observes (listen A right) s events t ↔ Observes right s (events.filterMap Sum.getRight?) t := by
  induction events generalizing s with
  | nil => rw [observes_nil, List.filterMap_nil, observes_nil]; rfl
  | cons label events ih =>
    cases label with
    | inl a =>
      simp only [List.filterMap_cons, Sum.getRight?_inl, observes_cons, ih, visible_step_iff]
      constructor
      · rintro ⟨_, ⟨_, _, before, eq, after⟩, rest⟩
        change _ = _ at eq
        subst_vars
        exact ((observes_nil right _ _).mpr (before.trans after)).comp rest
      · exact fun rest => ⟨s, ⟨s, s, .refl, rfl, .refl⟩, rest⟩
    | inr b =>
      simp only [List.filterMap_cons, Sum.getRight?_inr, observes_cons, ih, visible_step_iff]
      rfl

/-- Independent interleaving. As in `connect`, the listening state comes
first in the state pair and the shared action comes first in the event sum. -/
public def ports (left : LTS X (Option A)) (right : LTS Y (Option B)) :
    LTS (Y × X) (Option (A ⊕ B)) :=
  connect (listen A right) left

/-- The endpoints are the actual derivatives of these two runs, even
when one projection contains only silent steps. -/
public theorem observes_ports_iff (left : LTS X (Option A)) (right : LTS Y (Option B))
    (s t : Y × X) (events : List (A ⊕ B)) :
    Observes (ports left right) s events t ↔
      Observes left s.2 (events.filterMap Sum.getLeft?) t.2 ∧
      Observes right s.1 (events.filterMap Sum.getRight?) t.1 := by
  rw [ports, observes_connect_iff, observes_listen, and_comm]

/-- Every proposed port history has a legal explanation.
The two explanations may come from different specification runs. -/
@[expose] public def Portwise (actual legal : Set (List (A ⊕ B))) : Prop :=
  List.filterMap Sum.getLeft? '' actual ⊆ List.filterMap Sum.getLeft? '' legal ∧
  List.filterMap Sum.getRight? '' actual ⊆ List.filterMap Sum.getRight? '' legal

/-- Exactly when checking ports separately suffices for arbitrary sets of
candidate traces. The two projections must permit their proposed joint
ordering, including the case where both came from one legal trace. -/
public theorem portwise_sound_iff (legal : Set (List (A ⊕ B))) :
    (∀ actual, Portwise actual legal → actual ⊆ legal) ↔
    ∀ events : List (A ⊕ B),
      events.filterMap Sum.getLeft? ∈ List.filterMap Sum.getLeft? '' legal →
      events.filterMap Sum.getRight? ∈ List.filterMap Sum.getRight? '' legal →
      events ∈ legal := by
  constructor
  · intro sound events l r
    apply sound {events} _ (Set.mem_singleton events)
    simpa [Portwise] using And.intro l r
  · intro closed _ checked events seen
    exact closed events (checked.1 ⟨events, seen, rfl⟩) (checked.2 ⟨events, seen, rfl⟩)

/-- For an independent specification the implementation may have arbitrary
internal coupling. It suffices to check each entire port history. -/
public theorem refines_ports_iff (left : LTS X (Option A)) (right : LTS Y (Option B))
    (x : X) (y : Y) (actual : Set (List (A ⊕ B))) :
    actual ⊆ observations (ports left right) (y, x) ↔
      List.filterMap Sum.getLeft? '' actual ⊆ observations left x ∧
      List.filterMap Sum.getRight? '' actual ⊆ observations right y := by
  constructor
  · intro refines
    constructor <;> rintro _ ⟨events, seen, rfl⟩ <;>
      obtain ⟨t, trace⟩ := refines seen <;>
      obtain ⟨l, r⟩ := (observes_ports_iff left right _ _ _).mp trace
    · exact ⟨_, l⟩
    · exact ⟨_, r⟩
  · rintro ⟨l, r⟩ events seen
    obtain ⟨a, lrun⟩ := l ⟨events, seen, rfl⟩
    obtain ⟨b, rrun⟩ := r ⟨events, seen, rfl⟩
    exact ⟨(b, a), (observes_ports_iff left right _ _ _).mpr ⟨lrun, rrun⟩⟩

/-- Independence of the specification is sufficient for the two tests to
recover joint inclusion. There is no independence assumption on the caller
or on the generator of the candidate language. -/
public theorem portwise_independent (left : LTS X (Option A)) (right : LTS Y (Option B))
    (x : X) (y : Y) (actual : Set (List (A ⊕ B))) :
    Portwise actual (observations (ports left right) (y, x)) ↔
      actual ⊆ observations (ports left right) (y, x) := by
  constructor
  · obtain ⟨l, r⟩ := (refines_ports_iff left right x y _).mp Set.Subset.rfl
    exact fun h => (refines_ports_iff _ _ _ _ _).mpr ⟨h.1.trans l, h.2.trans r⟩
  · exact fun h => ⟨Set.image_mono h, Set.image_mono h⟩

/-- Replacing both independent ports in a fixed client preserves its
projected observations. A live handoff needs the inclusions at the actual
handoff states. Agreement at startup alone concerns runs from startup. -/
public theorem ports_substitution {Client Local Public U V : Type*}
    (client : LTS Client (Option ((A ⊕ B) ⊕ Local))) (start : Client)
    (publish : (A ⊕ B) ⊕ Local → Option Public)
    {left : LTS X (Option A)} {right : LTS Y (Option B)} {x : X} {y : Y}
    {leftSpec : LTS U (Option A)} {rightSpec : LTS V (Option B)} {u : U} {v : V}
    (l : observations left x ⊆ observations leftSpec u)
    (r : observations right y ⊆ observations rightSpec v) :
    List.filterMap publish '' observations (connect client (ports left right)) (start, y, x) ⊆
      List.filterMap publish '' observations (connect client (ports leftSpec rightSpec))
        (start, v, u) := by
  apply projected_observations_connect_mono
  obtain ⟨a, b⟩ := (refines_ports_iff left right x y _).mp Set.Subset.rfl
  exact (refines_ports_iff _ _ _ _ _).mpr ⟨a.trans l, b.trans r⟩

open Completion

/-- One generation, no other writers. The left event means a successful
commit. The right event means reading that success. -/
public def completionPorts (key : Key) : LTS History (Option (Unit ⊕ Unit)) where
  Tr before event after := match event with
    | none => False
    | some (.inl _) => before.resolve key .succeeded = (.committed, after)
    | some (.inr _) => before.read key = .terminal .succeeded ∧ after = before

/-- From a pending generation, reporting success before the only commit
passes both separate checks, even on every prefix. The combined trace
cannot be explained. Both projections of the full trace match a single
valid execution, but they have lost its ordering. -/
public theorem read_before_commit (key : Key) (history : History)
    (pending : history.read key = .pending) :
    let legal := observations (completionPorts key) history
    let write : Unit ⊕ Unit := .inl ()
    let read : Unit ⊕ Unit := .inr ()
    [write, read] ∈ legal ∧
      Portwise {events | events <+: [read, write]} legal ∧
      [read, write] ∉ legal := by
  intro legal write read
  let next := (history.resolve key .succeeded).2
  obtain ⟨commit, observed⟩ := history.resolve_commits key .succeeded pending
  have action : (completionPorts key).Tr history (some write) next := by
    change history.resolve key .succeeded = (.committed, next)
    exact Prod.ext commit rfl
  have good : [write, read] ∈ legal :=
    ⟨next, .stepL (.tr .refl action .refl)
      (.stepL (.tr .refl ⟨observed, rfl⟩ .refl) (.refl _ _))⟩
  have empty : [] ∈ legal := ⟨history, .refl _ _⟩
  refine ⟨good, ?_, ?_⟩
  · have prefixes : ∀ events : List (Unit ⊕ Unit), events <+: [read, write] →
        events = [] ∨ events = [read] ∨ events = [read, write] := by
      intro events prior
      obtain ⟨suffix, eq⟩ := prior
      match events with
      | [] => exact Or.inl rfl
      | [_] => simp at eq; simp [eq]
      | [_, _] => simp at eq; simp [eq]
      | _ :: _ :: _ :: _ => simp at eq
    constructor <;> rintro _ ⟨events, prior, rfl⟩ <;>
      rcases prefixes events prior with rfl | rfl | rfl
    · exact ⟨_, empty, rfl⟩
    · exact ⟨_, empty, rfl⟩
    · exact ⟨_, good, rfl⟩
    · exact ⟨_, empty, rfl⟩
    · exact ⟨_, good, rfl⟩
    · exact ⟨_, good, rfl⟩
  · rintro ⟨t, bad⟩
    obtain ⟨_, first, _⟩ := (observes_cons _ _ _ _ _).mp bad
    obtain ⟨s, _, quiet, seen, _⟩ := (visible_step_iff _ _ _ _).mp first
    have eq : s = history := by
      induction quiet with
      | refl => rfl
      | tail _ step _ => exact False.elim step
    subst s
    have wrong : history.read key = .terminal .succeeded := seen.1
    rw [pending] at wrong
    contradiction

end Hydra.BackendSubstitution
