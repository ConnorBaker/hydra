module

public import HydraIngestion.Ingestion
public import HydraNixApi.Report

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

end Hydra.Scheduler
