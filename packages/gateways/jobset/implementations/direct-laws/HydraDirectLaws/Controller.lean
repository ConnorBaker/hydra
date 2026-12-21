module

public import HydraDirect.Controller
public import HydraDirect.Scheduler
import HydraIngestion.Ingestion
import HydraIngestion.EvaluationIngestion
import all HydraDirect.Scheduler

/-! Conformance proofs for direct jobset controller sealing and output admission. -/

namespace Hydra.Controller

open Hydra.Evaluation
open Hydra.Evaluator
open Hydra.Evaluator.Ingestion (ReportTable)

/-- Any suffix of reports offered after sealing leaves the invocation unchanged.
Each offer in that suffix takes the closed branch, before selection or observation. -/
public theorem sealed_reports {Id Key Provenance Job Diagnostic : Type}
    [DecidableEq (Except Diagnostic Job)]
    (table : ReportTable Id Key Provenance Job Diagnostic Unit)
    (events : List (List String × Except Diagnostic Job)) :
    events.foldl (fun t e => (t.offer e.1 e.2).2) (table.finish ()) = table.finish () ∧
    ∀ name answer, ((table.finish ()).offer name answer).1 = .closed := by
  have step (name answer) : (table.finish ()).offer name answer = (.closed, table.finish ()) := by
    cases h : table.phase <;>
      simp [ReportTable.offer, ReportTable.finish, h, Evaluation.Phase.finish,
        Evaluation.Phase.offerDisposition]
  exact ⟨List.foldlRecOn (motive := (· = table.finish ())) events _ rfl
    fun _ closed _ _ => by rw [closed, step], fun name answer => by rw [step]⟩

end Hydra.Controller

namespace Hydra.Scheduler

open Hydra.Evaluator Hydra.Evaluation

variable {Id Key Provenance Terminal : Type*}

/-- Admission depends on the accepted job binding and its output names. -/
public theorem admit_iff (selection : Selection)
    (table : Ingestion.ReportTable Id Key Provenance Iets.Job Iets.Diagnostic Terminal)
    (job : Iets.Job) :
    admit selection table = some ⟨table.interpret.result.source, selection, job⟩ ↔
      table.interpret.discovery.lookup selection.name = .present job ∧
      ∃ path, (selection.output, path) ∈ job.outputs := by
  rw [Discovery.lookup_present_iff]
  have declares (reported : Iets.Job) :
      reported.outputs.any (fun entry => entry.1 == selection.output) = true ↔
        ∃ path, (selection.output, path) ∈ reported.outputs := by
    rw [Array.any_eq_true']; simp [Prod.exists]
  cases found : table.interpret.discovery.report selection.name with
  | none => simp [admit, found]
  | some answer => cases answer with
    | error => simp [admit, found]
    | ok reported =>
      by_cases same : reported = job <;> simp [admit, found, same, declares]

/-- A finish and its coverage certificate leave positive admission unchanged. -/
public theorem admit_finish (selection : Selection)
    (table : Ingestion.ReportTable Id Key Provenance Iets.Job Iets.Diagnostic Terminal)
    (terminal : Terminal) (certificate : Option (Set (List String))) :
    admit selection (table.finish terminal certificate) = admit selection table := by
  have ⟨source, reports⟩ := Prefix.finish_preserves_source_and_reports table.interpret terminal certificate
  simp only [admit, Ingestion.ReportTable.interpret_finish, source, reports]

end Hydra.Scheduler
