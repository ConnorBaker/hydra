module

public import Hydra.Controller.NamedEvaluationMaterialization.Refinement
public import Hydra.Controller.ReportMaterialization
import all Hydra.Controller.NamedEvaluationMaterialization.Refinement
import all Hydra.Controller.ReportMaterialization.Core
import all Hydra.Evaluator.Ingestion
import all Hydra.Denotation.EvaluationIngestion

/-! Selection before registration. Rows are already framed and rules
restricted to the producer. An open table describes consumption and
does not establish that the producer is still running. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix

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
  apply exists_congr
  intro i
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
  · subst offered
    simp [selectRow, ReportTable.offer, isOpen, known, Hydra.Evaluation.Phase.offerDisposition]
  · simp [selectRow, ReportTable.offer, isOpen, known, Hydra.Evaluation.Phase.offerDisposition, same]

end Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix
