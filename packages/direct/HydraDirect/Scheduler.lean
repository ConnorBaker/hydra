module

public import HydraIngestion.Ingestion
public import HydraNixReportApi.Report

/-!
Admission for one requested job output. A positive accepted binding establishes
eligibility once its named output is declared. The output path may still be
unknown. The admission retains the invocation's input observation so later
work can cite the evidence that justified it.
-/

namespace Hydra.Scheduler

open Hydra.Evaluator Hydra.Evaluation

/-- An attribute path and one requested output of its job. -/
public structure Selection where
  /-- The attribute path as separate names. -/
  name : List String
  /-- The requested output name. -/
  output : String

/-- The selected job and the source of its accepted report. -/
public structure Admission (Id Key Provenance : Type*) where
  /-- The input observation supplying the accepted job. -/
  source : InputObservation Id Key Provenance
  /-- The selection justified by that report. -/
  selection : Selection
  /-- The job reported by the evaluator. -/
  job : Iets.Job

variable {Id Key Provenance Terminal : Type*}

/-- Admit a named output as soon as the accepted report supplies it. -/
public def admit (selection : Selection)
    (table : Ingestion.ReportTable Id Key Provenance Iets.Job Iets.Diagnostic Terminal) :
    Option (Admission Id Key Provenance) :=
  let accepted := table.interpret
  match accepted.discovery.report selection.name with
  | some (.ok job) =>
    if job.outputs.any (fun entry => entry.1 == selection.output) then
      some ⟨accepted.result.source, selection, job⟩
    else
      none
  | _ => none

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
    rw [Array.any_eq_true]
    constructor
    · rintro ⟨index, bound, test⟩
      have name := beq_iff_eq.mp test
      refine ⟨reported.outputs[index].2, Array.mem_iff_getElem.mpr ⟨index, bound, ?_⟩⟩
      exact Prod.ext name rfl
    · rintro ⟨path, member⟩
      obtain ⟨index, bound, entry⟩ := Array.mem_iff_getElem.mp member
      exact ⟨index, bound, beq_iff_eq.mpr (congrArg Prod.fst entry)⟩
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

end Hydra.Scheduler
