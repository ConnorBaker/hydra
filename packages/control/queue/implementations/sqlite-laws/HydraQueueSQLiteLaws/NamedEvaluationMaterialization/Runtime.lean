module

public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime

/-! Interpret the generic registration loop's request list for named Iets jobs. -/

namespace Hydra.Controller.ReportMaterialization.Runtime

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
  simp only [Offers, here]
  cases report <;> simp [requests, eq_comm]

end Hydra.Controller.ReportMaterialization.Runtime
