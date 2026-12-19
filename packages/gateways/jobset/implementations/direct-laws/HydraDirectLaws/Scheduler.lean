module

public import HydraDirect.Scheduler
import all HydraDirect.Scheduler

/-! Conformance proofs for direct jobset output admission. -/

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
    rw [Array.any_eq_true']
    simp [Prod.exists]
  cases found : table.interpret.discovery.report selection.name with
  | none => simp [admit, found]
  | some answer =>
    cases answer with
    | error diagnostic => simp [admit, found]
    | ok reported =>
      by_cases same : reported = job
      · subst reported
        simp [admit, found, declares]
      · simp [admit, found, same]

/-- A finish and its coverage certificate leave positive admission unchanged. -/
public theorem admit_finish (selection : Selection)
    (table : Ingestion.ReportTable Id Key Provenance Iets.Job Iets.Diagnostic Terminal)
    (terminal : Terminal) (certificate : Option (Set (List String))) :
    admit selection (table.finish terminal certificate) = admit selection table := by
  have ⟨source, reports⟩ := Prefix.finish_preserves_source_and_reports table.interpret terminal certificate
  simp only [admit, Ingestion.ReportTable.interpret_finish, source, reports]
