module

public import HydraNixApi.Report
public import HydraQueue.NamedEvaluationMaterialization.Joint
import all HydraQueue.NamedEvaluationMaterialization.Joint
import HydraNixApi.Outputs
public import HydraQueue.NamedEvaluationMaterialization.Selection
public import HydraQueue.NamedEvaluationMaterialization.Codec
import all HydraQueue.NamedEvaluationMaterialization.Codec
public import HydraRegistryLaws.Protocol.ReportMaterialization
public import HydraQueue.ReportMaterialization
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueue.NamedEvaluationMaterialization.Selection
import HydraFoundation.Distinct
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraQueue.ReportMaterialization.Core
import all HydraIngestion.Ingestion
import all HydraIngestion.EvaluationIngestion
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime

/-! One-page selection model, pre-registration open-prefix selection, and
runtime request-list specialization for named Iets jobs. -/

namespace Hydra.Controller.NamedEvaluationMaterialization

/-- With one distinct policy per selected name and output, an explicit
request agrees exactly up to reordering. In particular the retained binding
cannot repeat a selection to hide a missing one. -/
public theorem verifySelections_iff {binding : ByteArray} {text : String} {value : Lean.Json}
    {requested : Array Selection} {rules : Array Rule}
    (decoded : String.fromUTF8? binding = some text) (parsed : Lean.Json.parse text = .ok value)
    (explicit : Selection.read value = .ok (some requested))
    (distinct : (rules.toList.map fun r => Selection.mk r.name r.output).Nodup) :
    verifySelections binding rules = .ok () ↔
      (rules.toList.map fun r => Selection.mk r.name r.output).Perm requested.toList := by
  simp only [verifySelections, decoded, parsed, explicit, Bind.bind, Except.bind, Array.withMembership_eq,
    Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem, Array.contains_iff_mem]
  split
  · rename_i h
    have sub : (rules.toList.map fun r => Selection.mk r.name r.output) ⊆ requested.toList := by
      simpa [List.subset_def] using h.2
    exact iff_of_true rfl ((distinct.subperm sub).perm_of_length_le (by simp [h.1]))
  · rename_i h
    exact iff_of_false (by intro e; cases e) (fun p => h ⟨by simpa using p.length_eq.symm,
      by simpa [List.subset_def] using p.subset⟩)

namespace Joint

open Hydra.Evaluator

/-- An ordered request with an exact witness returns that very projection.
No distinctness assumption on unrelated declarations is required. -/
public theorem project_complete (rule : Rule) (job : Iets.Job) (p : Projection rule job)
    (ordered : rule.outputs ≠ [] ∧ rule.outputs.Pairwise (· < ·)) : project rule job = .ok p := by
  have flat : (rule.outputs.flatMap fun name => job.outputs.toList.filter (·.1 == name)) = p.entries := by
    have aux (ys : List (String × Option String))
        (h : ∀ row ∈ ys, job.outputs.toList.filter (·.1 == row.1) = [row]) :
        ((ys.map Prod.fst).flatMap fun name => job.outputs.toList.filter (·.1 == name)) = ys := by
      induction ys with
      | nil => rfl
      | cons row rows ih =>
        rw [List.forall_mem_cons] at h
        simp only [List.map_cons, List.flatMap_cons, h.1, ih h.2, List.singleton_append]
    simpa only [p.names] using aux p.entries p.unique
  have order := (Outputs.ordered_iff _).mpr ordered
  have law := (Outputs.prepare job.outputs rule.outputs.length).get_eq
  simp only [project, order, ↓reduceIte, law, flat]
  split
  · rfl
  · rename_i bad
    exact False.elim (bad ⟨p.names, p.unique⟩)

end Joint

section Refinement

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
  simp only [selectedOutputs, Array.lookupByKey_eq, Array.mem_filter, Array.mem_map,
    Array.find?_isSome, Prod.exists, beq_iff_eq, and_assoc]
  simp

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

end Refinement

namespace OpenPrefix

section OpenPrefix

open Hydra.Evaluator.Ingestion (ReportTable)
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Evaluator.Iets (Job Diagnostic)
open Hydra.Controller.ReportMaterialization (observeJob)
open Hydra.Controller.ReportMaterialization.Core (AcceptedReport selectRow)
open Hydra.Controller.ReportMaterialization.Runtime (selectRow_cited_iff selectRow_success)

variable {Id Input Provenance Terminal Evidence : Type}
local notation "Table" => ReportTable Id Input Provenance Job Diagnostic Terminal
local notation "Citation" => AcceptedReport Id Input Provenance Job

/-- The actual classifier and selector's registration arguments, before
evidence validation, parent remapping or any registry effect. -/
public def Offers (rules : Array Rule) (evidence : Citation → String → Evidence)
    (attempt : Attempt) (table : Table) (row : ReportAt Answer) (intent : Item Evidence) : Prop :=
  ∃ report output, (∃ next, selectRow observeJob attempt table row = (next, .ok (some report))) ∧
    output ∈ selectedOutputs rules report.name report.job ∧ intent = report.intent evidence output

/-- Exact first-citation law. No terminal marker or known output path is required. -/
public theorem offers_iff (rules : Array Rule) (evidence : Citation → String → Evidence)
    (attempt : Attempt) (table : Table) (row : ReportAt Answer) (intent : Item Evidence) :
    Offers rules evidence attempt table row intent ↔
    table.phase = .open ∧ table.reports[row.report.1]? = none ∧
      ∃ (job : Job) (rule : Rule) (path : Option String), row.report.2 = .ok job ∧ rule ∈ rules ∧
        rule.name = row.report.1 ∧ (rule.output, path) ∈ job.outputs ∧
        intent = ⟨⟨attempt, row.report.1, rule.output⟩, row.ordinal,
          evidence ⟨attempt, table.source, row.ordinal, row.report.1, job⟩ rule.output⟩ := by
  constructor
  · rintro ⟨_, _, cited, selected, rfl⟩
    obtain ⟨phase, fresh, job, positive, rfl⟩ := selectRow_cited_iff.mp cited
    obtain ⟨⟨rule, member, same, rfl⟩, path, present⟩ := (mem_selectedOutputs_iff ..).mp selected
    exact ⟨phase, fresh, job, rule, path, positive, member, same, present, rfl⟩
  · rintro ⟨phase, fresh, job, rule, path, positive, member, same, present, rfl⟩
    exact ⟨_, _, selectRow_cited_iff.mpr ⟨phase, fresh, job, positive, rfl⟩,
      (mem_selectedOutputs_iff ..).mpr ⟨⟨rule, member, same, rfl⟩, path, present⟩, rfl⟩

/-- The classifier has consumed just the rows before `k`. Its open state
retains the input observation and remembers every name, including diagnostics. -/
private theorem after_prefix (attempt : Attempt) (rows : Array (ReportAt Answer))
    (tables : Nat → Table) (initial : (tables 0).phase = .open) (k : Nat) (bound : k ≤ rows.size)
    (steps : ∀ j : Fin rows.size, j.val < k → ∃ selected,
      selectRow observeJob attempt (tables j.val) rows[j] = (tables (j.val + 1), .ok selected)) (name : List String) :
    (tables k).phase = .open ∧ (tables k).source = (tables 0).source ∧
      ((tables k).reports[name]? = none ↔ (tables 0).reports[name]? = none ∧
        ∀ j : Fin rows.size, j.val < k → rows[j].report.1 ≠ name) := by
  induction k with
  | zero => simp [initial]
  | succ k ih =>
    obtain ⟨_, source, earlier⟩ := ih (by omega) (fun j h => steps j (by omega))
    obtain ⟨_, step⟩ := steps ⟨k, bound⟩ (Nat.lt_succ_self k)
    obtain ⟨_, phase, input, lookup, _⟩ := selectRow_success step
    refine ⟨phase, input.trans source, ?_⟩; rw [lookup, Option.or_eq_none_iff, earlier]
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
    exact ⟨fun ⟨⟨a, b⟩, l⟩ => ⟨a, fun j h => if e : j.val = k then (Fin.ext e : j = ⟨k, bound⟩) ▸ l else b j (by omega)⟩,
      fun ⟨a, b⟩ => ⟨⟨a, fun j h => b j (by omega)⟩, b ⟨k, bound⟩ (Nat.lt_succ_self k)⟩⟩

/-- Pointwise selection at the frontier. Only earlier decisions have to
succeed. The page need not end here, and no later decision is assumed. -/
private theorem offers_after_prefix_iff (rules : Array Rule) (evidence : Citation → String → Evidence)
    (attempt : Attempt) (rows : Array (ReportAt Answer)) (tables : Nat → Table) (initial : (tables 0).phase = .open) (i : Fin rows.size)
    (steps : ∀ j : Fin rows.size, j < i → ∃ selected,
      selectRow observeJob attempt (tables j.val) rows[j] = (tables (j.val + 1), .ok selected)) (intent : Item Evidence) :
    Offers rules evidence attempt (tables i.val) rows[i] intent ↔
      First (tables 0).interpret rows i ∧
      ∃ (job : Job) (rule : Rule) (path : Option String), rows[i].report.2 = .ok job ∧
        rule ∈ rules ∧ rule.name = rows[i].report.1 ∧ (rule.output, path) ∈ job.outputs ∧
        intent = ⟨⟨attempt, rows[i].report.1, rule.output⟩, rows[i].ordinal,
          evidence ⟨attempt, (tables 0).source, rows[i].ordinal, rows[i].report.1, job⟩ rule.output⟩ := by
  obtain ⟨phase, source, fresh⟩ := after_prefix attempt rows tables initial i.val i.isLt.le steps rows[i].report.1
  rw [offers_iff, fresh, source, and_iff_right phase]; rfl

/-- Over a page of successful classifier steps, exactly the independent
`Required` obligations are offered. This concerns membership, independently
of the order of registration effects and whether they succeed. -/
public theorem offered_iff_required {Source : Type} (rules : Array Rule)
    (evidence : Citation → String → Evidence) (tables : Nat → Table)
    (initial : (tables 0).phase = .open) (batch : ReportBatch Source Terminal Evidence)
    (steps : ∀ j : Fin batch.page.reports.size, ∃ selected,
      selectRow observeJob batch.cursor.attempt (tables j.val) batch.page.reports[j] = (tables (j.val + 1), .ok selected))
    (intent : Item Evidence) :
    (∃ i : Fin batch.page.reports.size, Offers rules evidence batch.cursor.attempt (tables i.val) batch.page.reports[i] intent) ↔
    Required rules (fun ordinal name job => evidence ⟨batch.cursor.attempt, (tables 0).source, ordinal, name, job⟩)
      (tables 0).interpret batch intent := by
  apply exists_congr; intro i
  rw [offers_after_prefix_iff rules evidence batch.cursor.attempt batch.page.reports tables initial i (fun j _ => steps j)]
  simp only [← exists_and_left]

end OpenPrefix

end Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix
