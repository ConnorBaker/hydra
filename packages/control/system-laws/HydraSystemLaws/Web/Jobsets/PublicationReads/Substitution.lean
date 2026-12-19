module

public import HydraEvaluationLaws.Execution.JobPublication.Substitution
public import HydraSystemLaws.Web.Jobsets.PublicationReads
import HydraEvaluationLaws.Execution.JobPublication.Reads
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraSystemLaws.Web.Jobsets.PublicationReads

/-! A replacement test for the exact artifact identities of one registered job.
Candidate cuts can depend on the whole answer. They must already respect the
source, destination and observation policy. This does not validate a cut. -/

namespace Hydra.Web.Jobsets.PublicationReads

open Hydra.Jobset Hydra.Evaluator Hydra.Store.PublicationEvidence Hydra.JobPublication

local notation "Input" => Evaluation.InputObservation Nat String (Array String)
local notation "History" => Evaluation.MembershipHistory Journal.Attempt Nat String (Array String)
  (List String) Iets.Job Iets.Diagnostic

/-- A successful display provides a complete test order for each job. The
display supplies query names without justifying a path or a publication. -/
public theorem display_order {run : DurableReceipt} {evaluation : EvaluationStatus}
    {builds : Array Build} {accounting : DurableEvaluator.Accounting} {message : Option String}
    (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    (name : List String) (job : Iets.Job) :
    let names := (request run name job).names
    ∃ order : List names,
      order.map Subtype.val =
        (builds.toList.filter (·.selection.name == name)).map (·.selection.output) ∧
      ∀ (replacement original : Set (Input × (names → Artifact))) source,
        reads replacement source order ⊆ reads original source order ↔
          ∀ queries, reads replacement source queries ⊆ reads original source queries := by
  intro names
  let rows := builds.toList.filter (·.selection.name == name)
  have inventory := selected_outputs success name job
  let output (b : {b // b ∈ rows}) : names :=
    ⟨b.val.selection.output, (inventory _).mpr ⟨_, b.property, rfl⟩⟩
  refine ⟨rows.attach.map output, ?_, fun replacement original source =>
    covering_reads_iff _ _ _ _ ?_⟩
  · rw [List.map_map]
    exact List.attach_map_val (l := rows) (f := fun b : Build => b.selection.output)
  · intro n
    obtain ⟨b, member, same⟩ := (inventory _).mp n.property
    exact List.mem_map.mpr ⟨⟨b, member⟩, List.mem_attach .., Subtype.ext same⟩

/-- Fix the registered input and interpretation policy. A replacement introduces
no new finite replies exactly when every publishable admitted table can also
be served at one original cut. Other objects and cuts need not agree. -/
public theorem destination_substitution_iff {Fact : Type*}
    {run : DurableReceipt} {name : List String} {job : Iets.Job} {history : History}
    (member : history.lookup run.attempt name =
      some (⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩, job))
    (records : List (Journal.Attempt × Evaluation.Result Nat String (Array String)
      (List String) Iets.Job Iets.Diagnostic))
    (allowed : Input → Iets.Job → Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact)
    (replacement original : ((request run name job).names → Artifact) →
      Set (DestinationObservation Artifact String)) :
    let names := (request run name job).names
    let input : Input := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
    let results := fun (h : History)
        (cuts : (names → Artifact) → Set (DestinationObservation Artifact String)) =>
      citedResults h run.attempt name (fun source j supplied =>
        {answer | ∃ view ∈ cuts answer, answer ∈ directResults (allowed source j)
          (fun _ => none) j.drvPath [] names view supplied}) facts
    let later := records.foldl (fun h (i, r) => h.record i r) history
    (∀ source queries, reads (results later replacement) source queries ⊆
      reads (results history original) source queries) ↔
      ∀ answer ∈ Realization.admissibleResults (allowed input job)
        (fun _ => none) job.drvPath [] names facts,
      ∀ next ∈ replacement answer,
        AddressedClosure.usable next.references next.resolve next.accepted (Set.range answer) →
        ∃ prev ∈ original answer, ∀ n : names,
          AddressedClosure.usable prev.references prev.resolve prev.accepted {answer n} := by
  intro names input results later
  have unchanged : results later replacement = results history replacement :=
    citedResults_foldl_record history records _ facts member
  rw [unchanged]
  constructor
  · intro refines answer admissible next possible usable
    have valid : (input, answer) ∈ results history replacement :=
      ⟨job, member, next, possible, admissible, usable⟩
    obtain ⟨other, kept, agrees⟩ := (reads_subset_iff ..).mp
      (refines input names.attach.toList) answer valid
    have equal : other = answer := funext fun n => agrees n (by simp)
    subst other
    obtain ⟨_, _, prev, permitted, _, accepted⟩ := kept
    exact ⟨prev, permitted, (usable_range_iff ..).mp accepted⟩
  · intro keep source queries
    apply (reads_subset_iff ..).mpr
    rintro answer ⟨j, bound, next, possible, admissible, usable⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (bound.symm.trans member))
    obtain ⟨prev, permitted, accepted⟩ := keep answer admissible next possible usable
    exact ⟨answer, ⟨_, member, prev, permitted, admissible, (usable_range_iff ..).mpr accepted⟩,
      by simp⟩

end Hydra.Web.Jobsets.PublicationReads
