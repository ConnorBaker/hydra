module

public import HydraNixReportApi.Report
public import HydraQueue.NamedEvaluationMaterialization.Selection
public import HydraRegistryLaws.ReportMaterializationRefinement
import all HydraQueue.NamedEvaluationMaterialization.Selection
import all HydraEvaluationLaws.Protocol.ReportMaterialization

/-! A one-page selection model. The caller fixes the producer's rules, evidence
function and previously accepted prefix. Framing and attribution alone permit
an empty batch even when this page introduces a selected job. -/

namespace Hydra.Controller.NamedEvaluationMaterialization

open Hydra.Controller.ReportMaterialization (Checkpoint)
open Hydra.Evaluation (InputObservation Prefix)
open Hydra.Evaluator.Iets (Job Diagnostic)
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Protocol.ReportMaterialization (Batch Path recoverable)
open Hydra.Realization.Registration (Intent)

/-- The actual selector used for a newly inserted positive report selects
exactly configured outputs present in that report, regardless of path resolution. -/
public theorem mem_selectedOutputs_iff (rules : Array Rule) (name : List String) (job : Job)
    (output : String) :
    output ∈ selectedOutputs rules name job ↔
      (∃ rule ∈ rules, rule.name = name ∧ rule.output = output) ∧
      ∃ path, (output, path) ∈ job.outputs := by
  rw [selectedOutputs, Array.mem_filterMap]
  constructor
  · rintro ⟨rule, member, selected⟩
    split at selected
    · rename_i h
      obtain ⟨same, found⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨i, bound, present⟩ := Array.any_eq_true.mp found
      obtain rfl := Option.some.inj selected
      refine ⟨⟨rule, member, eq_of_beq same, rfl⟩, job.outputs[i].2, ?_⟩
      rw [← eq_of_beq present]
      exact Array.getElem_mem bound
    · contradiction
  · rintro ⟨⟨rule, member, same, rfl⟩, path, present⟩
    obtain ⟨i, bound, equal⟩ := Array.mem_iff_getElem.mp present
    refine ⟨rule, member, ite_eq_left (Bool.and_eq_true_iff.mpr ⟨by simp [same], ?_⟩)⟩
    exact Array.any_eq_true.mpr ⟨i, bound, by simp [equal]⟩

variable {Source Id InputKey Provenance Outcome Evidence : Type}

public abbrev Answer := List String × Except Diagnostic Job
public abbrev Item (Evidence : Type) := Intent Attempt (List String) String Evidence
public abbrev ReportBatch (Source Outcome Evidence : Type) :=
  Batch Source Answer Outcome (List String) String Evidence
public abbrev AcceptedPrefix (Id InputKey Provenance Outcome : Type) :=
  Prefix Id InputKey Provenance (List String) Job Diagnostic Outcome

/-- The first occurrence in the whole accepted stream. An answer from a
prior page or earlier on this page excludes another citation at this name. -/
public def First (before : AcceptedPrefix Id InputKey Provenance Outcome)
    (rows : Array (ReportAt Answer)) (i : Fin rows.size) : Prop :=
  before.report rows[i].report.1 = none ∧
    ∀ j : Fin rows.size, j < i → rows[j].report.1 ≠ rows[i].report.1

/-- The independent obligation described by a configured rule and the first
positive binding. This reads neither the consumer's intents nor its justification. -/
public def Required (rules : Array Rule) (evidence : Nat → List String → Job → String → Evidence)
    (before : AcceptedPrefix Id InputKey Provenance Outcome)
    (batch : ReportBatch Source Outcome Evidence) (intent : Item Evidence) : Prop :=
  ∃ (i : Fin batch.page.reports.size) (job : Job) (rule : Rule) (path : Option String),
    let row := batch.page.reports[i]
    First before batch.page.reports i ∧ row.report.2 = .ok job ∧
      rule ∈ rules ∧ rule.name = row.report.1 ∧ (rule.output, path) ∈ job.outputs ∧
      intent = ⟨⟨batch.cursor.attempt, row.report.1, rule.output⟩, row.ordinal,
        evidence row.ordinal row.report.1 job rule.output⟩

/-- All obligations for one name cite the same first row, even when
several outputs are selected or the page repeats a positive answer. -/
public theorem Required.same_ordinal {rules : Array Rule}
    {evidence : Nat → List String → Job → String → Evidence}
    {before : AcceptedPrefix Id InputKey Provenance Outcome}
    {batch : ReportBatch Source Outcome Evidence} {left right : Item Evidence}
    (first : Required rules evidence before batch left)
    (second : Required rules evidence before batch right)
    (same : left.origin.name = right.origin.name) :
    left.ordinal = right.ordinal := by
  obtain ⟨i, _, _, _, a, _, _, _, _, rfl⟩ := first
  obtain ⟨j, _, _, _, b, _, _, _, _, rfl⟩ := second
  have equal : i = j := le_antisymm
    (le_of_not_gt (fun h => a.2 j h same.symm)) (le_of_not_gt (fun h => b.2 i h same))
  subst j
  rfl

private def atRow (rules : Array Rule) (evidence : Nat → List String → Job → String → Evidence)
    (attempt : Attempt) (row : ReportAt Answer) : List (Item Evidence) :=
  match row.report.2 with
  | .error _ => []
  | .ok job => (selectedOutputs rules row.report.1 job).toList.map fun output =>
      ⟨⟨attempt, row.report.1, output⟩, row.ordinal, evidence row.ordinal row.report.1 job output⟩

/-- The page's registration list for this fixed selector. Only first rows
contribute. Page acceptance separately checks compatibility of all duplicates. -/
public noncomputable def pageIntents (rules : Array Rule) (evidence : Nat → List String → Job → String → Evidence)
    (before : AcceptedPrefix Id InputKey Provenance Outcome)
    (batch : ReportBatch Source Outcome Evidence) : List (Item Evidence) := by
  classical
  exact (List.finRange batch.page.reports.size).flatMap fun i =>
    if First before batch.page.reports i then
      atRow rules evidence batch.cursor.attempt batch.page.reports[i]
    else []

/-- The policy-generated list is exact. In particular no prior or later
duplicate contributes another registration, even when several outputs match. -/
public theorem mem_pageIntents_iff (rules : Array Rule) (evidence : Nat → List String → Job → String → Evidence)
    (before : AcceptedPrefix Id InputKey Provenance Outcome)
    (batch : ReportBatch Source Outcome Evidence) (intent : Item Evidence) :
    intent ∈ pageIntents rules evidence before batch ↔ Required rules evidence before batch intent := by
  classical
  simp only [pageIntents, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, found⟩
    split at found
    · rename_i first
      unfold atRow at found
      split at found
      · contradiction
      · rename_i job positive
        obtain ⟨output, selected, equal⟩ := List.mem_map.mp found
        obtain ⟨⟨rule, member, same, rfl⟩, path, present⟩ :=
          (mem_selectedOutputs_iff rules batch.page.reports[i].report.1 job output).mp
            (by simpa using selected)
        exact ⟨i, job, rule, path, first, positive, member, same, present, equal.symm⟩
    · contradiction
  · rintro ⟨i, job, rule, path, first, positive, member, same, present, rfl⟩
    refine ⟨i, ?_⟩
    rw [ite_eq_left first, atRow, positive]
    refine List.mem_map.mpr ⟨rule.output, ?_, rfl⟩
    simpa using (mem_selectedOutputs_iff rules batch.page.reports[i].report.1 job rule.output).mpr
      ⟨⟨rule, member, same, rfl⟩, path, present⟩

/-- The consumer uses the configured list, independently of the frame's
original intents or justification. Each selected output cites its exact row. -/
public noncomputable def configure (rules : Array Rule) (evidence : Nat → List String → Job → String → Evidence)
    (before : AcceptedPrefix Id InputKey Provenance Outcome)
    (batch : ReportBatch Source Outcome Evidence) : ReportBatch Source Outcome Evidence :=
  { batch with
    intents := pageIntents rules evidence before batch
    justifies := fun _ answer intent =>
      ∃ job, answer = (intent.origin.name, .ok job) ∧
        intent.origin.selection ∈ selectedOutputs rules intent.origin.name job ∧
        intent.evidence = evidence intent.ordinal intent.origin.name job intent.origin.selection
    attributed := by
      intro intent found
      obtain ⟨i, job, rule, path, _, positive, member, same, present, rfl⟩ :=
        (mem_pageIntents_iff ..).mp found
      refine ⟨rfl, i, rfl, job, ?_, ?_, rfl⟩
      · exact Prod.ext rfl positive
      · exact (mem_selectedOutputs_iff ..).mpr ⟨⟨rule, member, same, rfl⟩, path, present⟩ }

/-- The configured batch covers every required intent, and only those.
There is no assumption on the intents present in the input frame. -/
public theorem selected_iff_required (rules : Array Rule) (evidence : Nat → List String → Job → String → Evidence)
    (before : AcceptedPrefix Id InputKey Provenance Outcome)
    (batch : ReportBatch Source Outcome Evidence) (intent : Item Evidence) :
    intent ∈ (configure rules evidence before batch).selected ↔ Required rules evidence before batch intent :=
  mem_pageIntents_iff rules evidence before batch intent

/-- Erasing every intent still satisfies the generic attribution field,
but cannot secure an empty checkpoint under the configured selector when
even one output is required. -/
public theorem no_empty_checkpoint_of_required
    {rules : Array Rule} {evidence : Nat → List String → Job → String → Evidence}
    {before after : AcceptedPrefix Id InputKey Provenance Outcome}
    {batch : ReportBatch Source Outcome Evidence}
    {encodeSource : InputObservation Id InputKey Provenance → Source} {intent : Item Evidence}
    (required : Required rules evidence before batch intent) :
    let erased := { batch with intents := [], attributed := by simp }
    ¬ Checkpoint (configure rules evidence before erased) encodeSource before after ∅ := by
  intro erased checked
  exact checked.covered ((selected_iff_required rules evidence before erased intent).mpr required)

/-- After a successful page exchange each configured output present on a
first positive answer has an exact receipt or retained reconstruction.
The trusted prior prefix and evidence function are fixed independently.
The guarded checkpoint here uses exact answer equality. Extending it to
the runtime comparison modulo output order is a separate obligation. -/
public theorem checkpoint_required_recoverable
    {rules : Array Rule} {evidence : Nat → List String → Job → String → Evidence}
    {before after : AcceptedPrefix Id InputKey Provenance Outcome}
    {batch : ReportBatch Source Outcome Evidence}
    {encodeSource : InputObservation Id InputKey Provenance → Source}
    {recorded : Item Evidence → Hydra.Completion.Key → Prop} {retained : Item Evidence → Prop}
    {requested secured : Set (Item Evidence)}
    (checked : Checkpoint (configure rules evidence before batch) encodeSource before after secured)
    (working : Path (configure rules evidence before batch).selected recorded retained
      .ready (.working requested secured)) :
    {intent | Required rules evidence before batch intent} ⊆ recoverable recorded retained := by
  intro intent required
  exact (checked.project working).checkpoint_recoverable ((selected_iff_required ..).mpr required)

end Hydra.Controller.NamedEvaluationMaterialization
