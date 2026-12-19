module

import HydraEvaluationLaws.Execution.JobPublication
import all HydraEvaluationLaws.MembershipHistory

open Hydra
open Hydra.JobPublication

private abbrev Source := Evaluation.InputObservation Bool Unit Unit
private abbrev History := Evaluation.MembershipHistory Bool Bool Unit Unit Unit Bool Unit
private abbrev Derivation := Bool × Bool

private def source (attempt : Bool) : Source := ⟨attempt, (), ()⟩

private def history : History :=
  fun attempt => some ⟨source attempt, ⟨fun _ => some (.ok attempt), ∅⟩⟩

private theorem observed (attempt : Bool) :
    history.lookup attempt () = some (source attempt, attempt) := rfl

private def root (job : Bool) : Derivation := (false, job)

private def generated (artifact : Bool) : Option Derivation := some (true, artifact)

private def interpretation : Realization.Interpretation Derivation Unit Bool :=
  fun derivation => some (fun _ => some derivation.2)

private def allowed (_ : Source) (_ : Bool) :
    Demand Unit (Realization.Interpretation Derivation Unit Bool) :=
  fun _ => {interpretation}

private def names : Set Unit := Set.univ

private def output (_ : names) : Bool := false

private def destination : DestinationObservation Bool Bool :=
  ⟨fun artifact => if artifact then ∅ else {true}, some, Set.univ⟩

private def observe (attempt : Bool) (view : DestinationObservation Bool Bool) (input : Source) :
    Prop :=
  (input, output) ∈ citedResults history attempt ()
    (fun source job => directResults (allowed source job) generated (root job) [()] names view) ∅

private theorem published : observe false destination (source false) := by
  apply (mem_cited_publication_iff history false () allowed root generated [()]
    destination ∅ (source false) output).mpr
  refine ⟨false, observed false, ⟨interpretation, Set.mem_singleton _, (true, false), ?_, ?_⟩,
    Set.univ, Set.subset_univ _, Set.Subset.rfl, ?_⟩
  · simp [Realization.Interpretation.resolveChain_cons, Realization.Interpretation.resolveChain_nil,
      Realization.Interpretation.output_eq, interpretation, root, generated]
  · intro _
    simp [Realization.Interpretation.output_eq, interpretation, output]
  · intro _ _ address _
    exact ⟨address, Set.mem_univ _, rfl⟩

example : (source false).effectiveInputs = (source true).effectiveInputs ∧
    observe false destination (source false) ∧ ¬ observe true destination (source false) := by
  refine ⟨rfl, published, ?_⟩
  intro stale
  obtain ⟨_, wrong, _, _⟩ := (mem_cited_publication_iff history true () allowed root generated [()]
    destination ∅ (source false) output).mp stale
  have same := congrArg (fun pair : Source × Bool => pair.1.id)
    (Option.some.inj ((observed true).symm.trans wrong))
  cases same

example : observe false destination (source false) ∧
    ¬ observe false { destination with accepted := {false} } (source false) ∧
    ¬ observe false { destination with accepted := {true} } (source false) := by
  refine ⟨published, ?_, ?_⟩
  · let view := { destination with accepted := {false} }
    intro missing
    obtain ⟨_, _, _, certificate, roots, accepts, closed⟩ :=
      (mem_cited_publication_iff history false () allowed root generated [()]
        view ∅ (source false) output).mp missing
    have rootIn : false ∈ certificate :=
      roots (Set.mem_range_self ⟨(), Set.mem_univ ()⟩)
    obtain ⟨dependency, included, resolved⟩ :=
      closed rootIn (address := true) (by simp [view, destination])
    have isTrue : dependency = true := (Option.some.inj resolved).symm
    subst dependency
    have impossible := accepts included
    change true ∈ ({false} : Set Bool) at impossible
    simp at impossible
  · let view := { destination with accepted := {true} }
    intro missing
    obtain ⟨_, _, _, _, roots, accepts, _⟩ :=
      (mem_cited_publication_iff history false () allowed root generated [()]
        view ∅ (source false) output).mp missing
    have impossible : false ∈ view.accepted :=
      accepts (roots (Set.mem_range_self ⟨(), Set.mem_univ ()⟩))
    change false ∈ ({true} : Set Bool) at impossible
    simp at impossible
