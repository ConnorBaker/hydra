module

public import HydraAuthoritySession.Protocol.CompletionSession

namespace Hydra.Protocol.CompletionSession

variable {Identity : Type u} {Outcome : Type v}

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
  induction path with
  | single step =>
    obtain ⟨message⟩ := step
    cases message
  | tail _ _ ih => exact ih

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
