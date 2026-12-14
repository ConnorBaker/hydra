module

public import HydraQueue.ReportMaterialization.Core
public import HydraEvaluation.IetsJournal.Terminal
public import HydraNixReportApi.Report

/-! The Iets interpretation of the report journal and registration loop. -/

namespace Hydra.Controller.ReportMaterialization

open Hydra.Evaluation (InputObservation)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt Reader)
open Hydra.Realization.Registration (Intent)
open Hydra.Controller.RealizationHandoff (Registry)

variable {Source Id InputKey Provenance Selection Evidence : Type}

/-- A positive Iets binding with the identity of the original journal row. -/
public abbrev AcceptedReport (Id InputKey Provenance : Type) := Core.AcceptedReport Id InputKey Provenance Iets.Job

/-- The consumed Iets prefix and its accepted observation. -/
public abbrev State (Source Id InputKey Provenance : Type) :=
  Core.State Source Id InputKey Provenance (Iets.Report × String) Iets.Job Iets.Diagnostic IetsJournal.TerminalOutcome

/-- Start or replay from ordinal zero with the verified input observation. -/
public abbrev State.initial (attempt : Attempt) (source : InputObservation Id InputKey Provenance)
    (encodeSource : InputObservation Id InputKey Provenance → Source) : State Source Id InputKey Provenance :=
  Core.State.initial attempt source encodeSource

/-- The consumed Iets prefix and the registrations acknowledged while applying a page. -/
public abbrev Progress (Source Id InputKey Provenance Selection Evidence : Type) :=
  Core.Progress Source Id InputKey Provenance (Iets.Report × String) Iets.Job Iets.Diagnostic
    IetsJournal.TerminalOutcome Selection Evidence

/-- At a name, observe the derivation and the mapping from output names to
paths. Preserve the original job for citation and registration evidence. The
JSON decoder supplies unique output names. Leave malformed typed input with
repeated output names in its original order. -/
public def observeJob (job : Iets.Job) : Iets.Job :=
  if (job.outputs.map Prod.fst).toList.Nodup then
    { job with outputs := job.outputs.qsort (fun left right => left.1 < right.1) }
  else job

/-- Apply the shared report materializer using the Iets job and diagnostic
observations. The retained journal row still includes its exact original line. -/
public def step [DecidableEq Source]
    (reader : Reader Source (Iets.Report × String) IetsJournal.TerminalOutcome)
    (registry : Registry Attempt (List String) Selection Evidence)
    (state : State Source Id InputKey Provenance) (limit : Nat)
    (select : AcceptedReport Id InputKey Provenance → Array Selection)
    (evidence : AcceptedReport Id InputKey Provenance → Selection → Evidence)
    (onReceipt : Intent Attempt (List String) Selection Evidence → Hydra.Completion.Key → IO Unit :=
      fun _ _ => pure ()) :
    IO (Except Error (Progress Source Id InputKey Provenance Selection Evidence)) :=
  Core.step reader (fun (report, _) => (report.name, report.result)) observeJob
    registry state limit select evidence onReceipt

end Hydra.Controller.ReportMaterialization
