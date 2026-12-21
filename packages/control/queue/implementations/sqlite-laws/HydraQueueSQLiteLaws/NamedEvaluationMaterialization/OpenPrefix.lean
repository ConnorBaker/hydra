module

public import HydraNixApi.Report
public import HydraQueue.NamedEvaluationMaterialization.Selection
public import HydraRegistryLaws.ReportMaterializationRefinement
public import HydraQueue.ReportMaterialization
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueue.NamedEvaluationMaterialization.Selection
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraQueue.ReportMaterialization.Core
import all HydraIngestion.Ingestion
import all HydraIngestion.EvaluationIngestion
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime

/-! One-page selection model, pre-registration open-prefix selection, and
runtime request-list specialization for named Iets jobs. -/

namespace Hydra.Controller.NamedEvaluationMaterialization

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
  rw [selectedOutputs, Array.mem_filterMap]; constructor
  · rintro ⟨rule, member, selected⟩; split at selected
    · rename_i h; obtain ⟨same, found⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨i, bound, present⟩ := Array.any_eq_true.mp found; obtain rfl := Option.some.inj selected
      refine ⟨⟨rule, member, eq_of_beq same, rfl⟩, job.outputs[i].2, ?_⟩
      rw [← eq_of_beq present]; exact Array.getElem_mem bound
    · contradiction
  · rintro ⟨⟨rule, member, same, rfl⟩, path, present⟩
    obtain ⟨i, bound, equal⟩ := Array.mem_iff_getElem.mp present
    exact ⟨rule, member, ite_eq_left (Bool.and_eq_true_iff.mpr ⟨by simp [same], Array.any_eq_true.mpr ⟨i, bound, by simp [equal]⟩⟩)⟩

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
  have equal : i = j := le_antisymm (le_of_not_gt fun h => a.2 j h same.symm) (le_of_not_gt fun h => b.2 i h same)
  subst j; rfl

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

end Refinement

namespace OpenPrefix

section OpenPrefix

open Hydra.Evaluator.Ingestion (ReportTable)
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Evaluator.Iets (Job Diagnostic)
open Hydra.Controller.ReportMaterialization (observeJob)
open Hydra.Controller.ReportMaterialization.Core (AcceptedReport selectRow)

variable {Id Input Provenance Terminal Evidence : Type}
local notation "Table" => ReportTable Id Input Provenance Job Diagnostic Terminal
local notation "Citation" => AcceptedReport Id Input Provenance Job

/-- The actual classifier and selector's registration arguments, before
evidence validation, parent remapping or any registry effect. -/
public def Offers (rules : Array Rule) (evidence : Citation → String → Evidence)
    (attempt : Attempt) (table : Table) (row : ReportAt Answer) (intent : Item Evidence) : Prop :=
  ∃ report output, (∃ next, selectRow observeJob attempt table row = .ok (next, some report)) ∧
    output ∈ selectedOutputs rules report.name report.job ∧ intent = report.intent evidence output

private theorem cited_iff (attempt : Attempt) (table : Table) (row : ReportAt Answer)
    (report : Citation) :
    (∃ next, selectRow observeJob attempt table row = .ok (next, some report)) ↔
    table.phase = .open ∧ table.reports[row.report.1]? = none ∧
      ∃ job, row.report.2 = .ok job ∧
        report = ⟨attempt, table.source, row.ordinal, row.report.1, job⟩ := by
  obtain ⟨ordinal, name, answer⟩ := row
  cases p : table.phase with
  | sealed => simp [selectRow, ReportTable.offer, p, Hydra.Evaluation.Phase.offerDisposition]
  | «open» =>
    cases h : table.reports[name]? with
    | none =>
      cases answer <;> simp [selectRow, ReportTable.offer, p, h, Hydra.Evaluation.Phase.offerDisposition,
        Except.toOption, eq_comm]
    | some old =>
      cases old <;> cases answer <;>
        simp [selectRow, ReportTable.offer, p, h, Hydra.Evaluation.Phase.offerDisposition] <;>
        split_ifs <;> simp_all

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
  · rintro ⟨report, output, cited, selected, rfl⟩
    obtain ⟨phase, fresh, job, positive, rfl⟩ := (cited_iff ..).mp cited
    obtain ⟨⟨rule, member, same, rfl⟩, path, present⟩ := (mem_selectedOutputs_iff ..).mp selected
    exact ⟨phase, fresh, job, rule, path, positive, member, same, present, rfl⟩
  · rintro ⟨phase, fresh, job, rule, path, positive, member, same, present, rfl⟩
    let report : Citation := ⟨attempt, table.source, row.ordinal, row.report.1, job⟩
    exact ⟨report, rule.output, (cited_iff ..).mpr ⟨phase, fresh, job, positive, rfl⟩,
      (mem_selectedOutputs_iff ..).mpr ⟨⟨rule, member, same, rfl⟩, path, present⟩, rfl⟩

private theorem advance {attempt : Attempt} {table next : Table} {row : ReportAt Answer}
    {selected : Option Citation}
    (step : selectRow observeJob attempt table row = .ok (next, selected))
    (isOpen : table.phase = .open) (name : List String) :
    next.phase = .open ∧ next.source = table.source ∧
      (next.reports[name]? = none ↔ table.reports[name]? = none ∧ row.report.1 ≠ name) := by
  obtain ⟨ordinal, n, answer⟩ := row
  cases h : table.reports[n]? with
  | none =>
    simp [selectRow, ReportTable.offer, isOpen, h, Hydra.Evaluation.Phase.offerDisposition] at step
    rw [← step.1]
    by_cases e : n = name <;> simp [Std.HashMap.getElem?_insert, e]
  | some prior =>
    have same : next = table := by
      cases prior <;> cases answer <;>
        simp [selectRow, ReportTable.offer, isOpen, h, Hydra.Evaluation.Phase.offerDisposition] at step <;>
        split_ifs at step <;> simp_all
    subst next
    refine ⟨isOpen, rfl, ?_⟩
    by_cases e : n = name <;> simp_all

/-- The classifier has consumed just the rows before `k`. Its open state
retains the input observation and remembers every name, including diagnostics. -/
public theorem after_prefix (attempt : Attempt) (rows : Array (ReportAt Answer))
    (tables : Nat → Table) (initial : (tables 0).phase = .open) (k : Nat)
    (bound : k ≤ rows.size)
    (steps : ∀ j : Fin rows.size, j.val < k → ∃ selected,
      selectRow observeJob attempt (tables j.val) rows[j] = .ok (tables (j.val + 1), selected))
    (name : List String) :
    (tables k).phase = .open ∧ (tables k).source = (tables 0).source ∧
      ((tables k).reports[name]? = none ↔ (tables 0).reports[name]? = none ∧
        ∀ j : Fin rows.size, j.val < k → rows[j].report.1 ≠ name) := by
  induction k with
  | zero => simp [initial]
  | succ k ih =>
    obtain ⟨phase, source, earlier⟩ := ih (by omega) (fun j h => steps j (by omega))
    obtain ⟨selected, step⟩ := steps ⟨k, bound⟩ (Nat.lt_succ_self k)
    obtain ⟨phase', source', fresh⟩ := advance step phase name
    refine ⟨phase', source'.trans source, ?_⟩
    rw [fresh, earlier]
    constructor
    · rintro ⟨⟨absent, before⟩, last⟩
      refine ⟨absent, fun j h => ?_⟩
      by_cases e : j.val = k
      · have eq : j = ⟨k, bound⟩ := Fin.ext e
        subst j
        exact last
      · exact before j (by omega)
    · exact fun ⟨absent, before⟩ =>
        ⟨⟨absent, fun j h => before j (by omega)⟩, before ⟨k, bound⟩ (Nat.lt_succ_self k)⟩

/-- Pointwise selection at the frontier. Only earlier decisions have to
succeed. The page need not end here, and no later decision is assumed. -/
public theorem offers_after_prefix_iff (rules : Array Rule) (evidence : Citation → String → Evidence)
    (attempt : Attempt) (rows : Array (ReportAt Answer)) (tables : Nat → Table)
    (initial : (tables 0).phase = .open) (i : Fin rows.size)
    (steps : ∀ j : Fin rows.size, j < i → ∃ selected,
      selectRow observeJob attempt (tables j.val) rows[j] = .ok (tables (j.val + 1), selected))
    (intent : Item Evidence) :
    Offers rules evidence attempt (tables i.val) rows[i] intent ↔
      First (tables 0).interpret rows i ∧
      ∃ (job : Job) (rule : Rule) (path : Option String), rows[i].report.2 = .ok job ∧
        rule ∈ rules ∧ rule.name = rows[i].report.1 ∧ (rule.output, path) ∈ job.outputs ∧
        intent = ⟨⟨attempt, rows[i].report.1, rule.output⟩, rows[i].ordinal,
          evidence ⟨attempt, (tables 0).source, rows[i].ordinal, rows[i].report.1, job⟩ rule.output⟩ := by
  obtain ⟨phase, source, fresh⟩ :=
    after_prefix attempt rows tables initial i.val i.isLt.le steps rows[i].report.1
  rw [offers_iff, fresh, source, and_iff_right phase]
  rfl

/-- Over a page of successful classifier steps, exactly the independent
`Required` obligations are offered. This concerns membership, independently
of the order of registration effects and whether they succeed. -/
public theorem offered_iff_required {Source : Type} (rules : Array Rule)
    (evidence : Citation → String → Evidence) (tables : Nat → Table)
    (initial : (tables 0).phase = .open) (batch : ReportBatch Source Terminal Evidence)
    (steps : ∀ j : Fin batch.page.reports.size, ∃ selected,
      selectRow observeJob batch.cursor.attempt (tables j.val) batch.page.reports[j] =
        .ok (tables (j.val + 1), selected))
    (intent : Item Evidence) :
    (∃ i : Fin batch.page.reports.size, Offers rules evidence batch.cursor.attempt
      (tables i.val) batch.page.reports[i] intent) ↔
    Required rules (fun ordinal name job =>
      evidence ⟨batch.cursor.attempt, (tables 0).source, ordinal, name, job⟩)
      (tables 0).interpret batch intent := by
  apply exists_congr; intro i
  rw [offers_after_prefix_iff rules evidence batch.cursor.attempt batch.page.reports tables
    initial i (fun j _ => steps j)]
  simp only [← exists_and_left]

/-- A repeated positive answer is compared by the actual job observation.
A match leaves the first answer intact and offers no new citation. -/
public theorem repeat_positive (attempt : Attempt) (table : Table) (ordinal : Nat)
    (name : List String) (prior offered : Job) (isOpen : table.phase = .open)
    (known : table.reports[name]? = some (.ok prior)) :
    selectRow observeJob attempt table ⟨ordinal, name, .ok offered⟩ =
      if observeJob prior = observeJob offered then .ok (table, none)
      else .error (.conflictingReport ordinal name) := by
  by_cases same : prior = offered
  · subst offered; simp [selectRow, ReportTable.offer, isOpen, known, Hydra.Evaluation.Phase.offerDisposition]
  · simp [selectRow, ReportTable.offer, isOpen, known, Hydra.Evaluation.Phase.offerDisposition, same]

end OpenPrefix

end Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix

namespace Hydra.Controller.ReportMaterialization.Runtime

section Runtime

open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Realization.Registration (Intent)
open Hydra.Controller.NamedEvaluationMaterialization (Rule selectedOutputs Answer First)
open Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix (Offers offers_after_prefix_iff)

variable {Evidence : Type} (attempt : Attempt)
variable {JId JInput JProvenance Outcome : Type}
local notation "IetsTable" => Ingestion.ReportTable JId JInput JProvenance Iets.Job Iets.Diagnostic Outcome

/-- Specialize the exact request list used by `appendRow` to named Iets
selections. At this frontier no later step, seal or output path resolution
is required. The caller supplies the rules for this producer. -/
public theorem requests_iff (rules : Array Rule)
    (make : Core.AcceptedReport JId JInput JProvenance Iets.Job → String → Evidence)
    (rows : Array (ReportAt Answer)) (tables : Nat → IetsTable)
    (initial : (tables 0).phase = .open) (i : Fin rows.size)
    (steps : ∀ j : Fin rows.size, j < i → ∃ selected,
      Core.selectRow observeJob attempt (tables j.val) rows[j] = .ok (tables (j.val + 1), selected))
    (report : Option (Core.AcceptedReport JId JInput JProvenance Iets.Job))
    (here : Core.selectRow observeJob attempt (tables i.val) rows[i] =
      .ok (tables (i.val + 1), report))
    (item : Intent Attempt (List String) String Evidence) :
    item ∈ requests (fun r => selectedOutputs rules r.name r.job) make report ↔
      First (tables 0).interpret rows i ∧
      ∃ (job : Iets.Job) (rule : Rule) (path : Option String), rows[i].report.2 = .ok job ∧
        rule ∈ rules ∧ rule.name = rows[i].report.1 ∧ (rule.output, path) ∈ job.outputs ∧
        item = ⟨⟨attempt, rows[i].report.1, rule.output⟩, rows[i].ordinal,
          make ⟨attempt, (tables 0).source, rows[i].ordinal, rows[i].report.1, job⟩ rule.output⟩ := by
  rw [← offers_after_prefix_iff rules make attempt rows tables initial i steps item]
  simp only [Offers, here]; cases report <;> simp [requests, eq_comm]

end Runtime

end Hydra.Controller.ReportMaterialization.Runtime
