module

/-!
A role-local session for one assignment and its worker report. The identity can
include both the request generation and the assignment. Querying or replaying a
recorded result observes the terminal phase. Credentials, assignment replacement,
and durability belong to the protocols interpreting this exchange.
-/

namespace Hydra.Protocol.CompletionSession

/-- The states of the session before assignment, during work, and after its report. -/
public inductive Phase (Identity : Type u) (Outcome : Type v) where
  /-- The session awaits an assignment. -/
  | ready
  /-- The issued assignment awaits its worker report. -/
  | assigned (identity : Identity)
  /-- The matching worker report supplies the terminal outcome. -/
  | completed (identity : Identity) (outcome : Outcome)

variable {Identity : Type u} {Outcome : Type v}

/-- Issuing an assignment and accepting its report are the two local transitions. -/
public inductive Message : Phase Identity Outcome → Phase Identity Outcome → Type (max u v) where
  /-- Issue an assignment with the identity used to correlate its report. -/
  | assign (identity : Identity) : Message .ready (.assigned identity)
  /-- Accept a terminal report for the issued assignment's identity. -/
  | complete (identity : Identity) (outcome : Outcome) :
      Message (.assigned identity) (.completed identity outcome)

/-- A transition for which there is a well-typed message. -/
public abbrev Step (source target : Phase Identity Outcome) : Prop := Nonempty (Message source target)

/-- Reachability via a nonempty finite sequence of session transitions. -/
public abbrev Path : Phase Identity Outcome → Phase Identity Outcome → Prop := Relation.TransGen Step

/-- A worker report cannot skip the assignment transition. -/
public theorem completion_requires_assignment (identity : Identity) (outcome : Outcome) :
    ¬ Step .ready (.completed identity outcome) := by
  rintro ⟨message⟩
  cases message

/-- An accepted report has the same identity as the issued assignment. -/
public theorem completion_keeps_identity {assigned reported : Identity} {outcome : Outcome}
    (message : Message (.assigned assigned) (.completed reported outcome)) : assigned = reported := by
  cases message
  rfl

private theorem no_path_to_ready {source : Phase Identity Outcome} : ¬ Path source .ready := by
  intro path
  cases path with
  | single step | tail _ step =>
    obtain ⟨message⟩ := step
    cases message

private theorem source_of_assigned_path {source : Phase Identity Outcome} {identity : Identity}
    (path : Path source (.assigned identity)) : source = .ready := by
  cases path with
  | single step =>
    obtain ⟨message⟩ := step
    cases message
    rfl
  | tail earlier step =>
    obtain ⟨message⟩ := step
    cases message
    exact (no_path_to_ready earlier).elim

/-- A terminal phase admits no subsequent session transition, even as part of a longer path. -/
public theorem terminal_has_no_path (identity : Identity) (outcome : Outcome)
    (target : Phase Identity Outcome) : ¬ Path (.completed identity outcome) target := by
  intro path
  cases path with
  | single step =>
    obtain ⟨message⟩ := step
    cases message
  | tail before step =>
    obtain ⟨message⟩ := step
    cases message with
    | assign => exact no_path_to_ready before
    | complete => cases source_of_assigned_path before

/-- Every intermediate phase between a session start and a completed report is
the assignment for the same identity. -/
public theorem completion_path_middle {middle : Phase Identity Outcome} {identity : Identity}
    {outcome : Outcome} (before : Path .ready middle)
    (after : Path middle (.completed identity outcome)) : middle = .assigned identity := by
  cases after with
  | single step =>
    obtain ⟨message⟩ := step
    cases message
    rfl
  | tail earlier step =>
    obtain ⟨message⟩ := step
    cases message
    rw [source_of_assigned_path earlier] at before
    exact (no_path_to_ready before).elim

/-- Issuing an assignment and accepting a matching report reaches completion. -/
public theorem completion_path (identity : Identity) (outcome : Outcome) :
    Path .ready (.completed identity outcome) :=
  .tail (.single ⟨.assign identity⟩) ⟨.complete identity outcome⟩

end Hydra.Protocol.CompletionSession
