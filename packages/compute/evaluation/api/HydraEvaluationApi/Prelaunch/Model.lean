module

public import HydraEvaluationApi.Journal

/-!
# One producer or an unused-attempt seal

Replay the commands competing for first use of each attempt. A created
ordinary binding confers launch permission. An exact retry only observes
the binding. Success of a prelaunch operation records a zero-report terminal
and a distinct origin in the same decision. An ordinary producer may later
publish an indistinguishable terminal without changing that origin.

Protect the winning command before relying on its result, even when its
reply is lost. Adapters must enforce a single order, fence replaced writers,
and issue launch permission only for ordinary creation. This model does not
establish that a producer which already acquired permission is quiescent.
-/

namespace Hydra.Evaluation.Prelaunch

open Hydra.Evaluator.Journal

/-- The immutable observation established by the first binding operation. -/
public inductive Winner (Source Outcome : Type) where
  /-- An ordinary begin acquired the right to launch, even if it never did. -/
  | producer (source : Source)
  /-- The unused attempt was bound and sealed atomically before any begin. -/
  | stopped (source : Source) (outcome : Outcome)
  deriving DecidableEq

universe u
variable {Source Outcome : Type} {Id : Type u}

/-- A replacement can fill an unused attempt but must preserve any existing
winner, including its original source and the origin of the terminal. -/
@[expose] public def Extends (before after : Option (Winner Source Outcome)) : Prop :=
  ∀ winner, before = some winner → after = some winner

/-- A page exposes a producer's ordinary terminal or the zero-report marker
installed by prelaunch. The page alone does not identify the winner. -/
@[expose] public def terminal (winner : Winner Source Outcome)
    (ordinary : Option (Terminal Outcome)) : Option (Terminal Outcome) :=
  match winner with
  | .producer _ => ordinary
  | .stopped _ outcome => some ⟨0, outcome⟩

variable [DecidableEq Source]

/-- Ordinary begin creates launch permission only for an unused attempt. -/
@[expose] public def begin (before : Option (Winner Source Outcome)) (source : Source) :
    BeginResult × type_of% before :=
  match before with
  | none => (.created, some (.producer source))
  | some (.producer original) | some (.stopped original _) =>
    (if source = original then .replayed else .conflict, before)

variable [DecidableEq Outcome]

/-- Binding, installing the zero-report seal and recording prelaunch
provenance have a single linearization point. -/
@[expose] public def prelaunch (before : Option (Winner Source Outcome)) (source : Source)
    (outcome : Outcome) : PrelaunchResult × type_of% before :=
  match before with
  | none => (.created, some (.stopped source outcome))
  | some (.producer original) => (if source = original then .occupied else .conflict, before)
  | some (.stopped original result) =>
    (if source = original ∧ outcome = result then .replayed else .conflict, before)

variable [DecidableEq Id]

/-- A command proposes the indicated winner for this attempt. Replay
computes the committed binding using the same two authority operations. -/
private def applyCommand (attempt : Id) (before : Option (Winner Source Outcome))
    (command : Id × Winner Source Outcome) : type_of% before :=
  if command.1 = attempt then
    match command.2 with
    | .producer source => (begin before source).2
    | .stopped source outcome => (prelaunch before source outcome).2
  else before

/-- Recover one attempt's decision from the ordered authority journal. -/
public def replay (attempt : Id) (log : List (Id × Winner Source Outcome)) : Option (Winner Source Outcome) :=
  log.foldl (applyCommand attempt) none

end Hydra.Evaluation.Prelaunch
