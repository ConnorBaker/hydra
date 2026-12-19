module

public import HydraIngestion.EvaluationIngestion
public import Std.Data.HashMap.Lemmas

/-!
The evaluator records accepted answers in a finite map keyed by attribute path.
Lookup interprets that representation as a partial function on names.
-/

namespace Hydra.Evaluator.Ingestion

open Hydra.Evaluation

/-- Accepted reports from one invocation, keyed by segmented attribute paths. -/
public structure ReportTable (Id Key Provenance Job Diagnostic Terminal : Type*) where
  /-- The input observation to which these reports are attributed. -/
  source : InputObservation Id Key Provenance
  /-- A job or diagnostic for each accepted name. -/
  reports : Std.HashMap (List String) (Except Diagnostic Job)
  /-- Whether the invocation is open or has recorded a terminal outcome. -/
  phase : Phase (List String) Terminal

namespace ReportTable

variable {Id Key Provenance Job Diagnostic Terminal : Type*}

/-- Interpret the table by lookup while preserving its source and phase. -/
@[expose] public def interpret (table : ReportTable Id Key Provenance Job Diagnostic Terminal) :
    Prefix Id Key Provenance (List String) Job Diagnostic Terminal :=
  ⟨table.source, fun name => table.reports[name]?, table.phase⟩

/-- Start an invocation with no accepted reports. -/
@[expose] public def initial (source : InputObservation Id Key Provenance) :
    ReportTable Id Key Provenance Job Diagnostic Terminal :=
  ⟨source, {}, .open⟩

/-- Classify an offered answer and insert it if its name is fresh and the invocation is open. -/
@[expose] public def offer [DecidableEq (Except Diagnostic Job)]
    (table : ReportTable Id Key Provenance Job Diagnostic Terminal) (name : List String)
    (answer : Except Diagnostic Job) :
    OfferDisposition × ReportTable Id Key Provenance Job Diagnostic Terminal :=
  let disposition := table.phase.offerDisposition table.reports[name]? answer
  (disposition, if disposition = .inserted then
    { table with reports := table.reports.insert name answer }
  else table)

/-- Seal the invocation. A supplied coverage certificate applies to missing names. -/
@[expose] public def finish (table : ReportTable Id Key Provenance Job Diagnostic Terminal)
    (terminal : Terminal) (certificate : Option (Set (List String)) := none) :
    ReportTable Id Key Provenance Job Diagnostic Terminal :=
  { table with phase := table.phase.finish terminal certificate }

private theorem report_insert (reports : Std.HashMap (List String) (Except Diagnostic Job))
    (name : List String) (answer : Except Diagnostic Job) :
    (fun key => (reports.insert name answer)[key]?) =
      Function.update (fun key => reports[key]?) name (some answer) := by
  funext key
  simp only [Std.HashMap.getElem?_insert, beq_iff_eq, Function.update_apply,
    @eq_comm (List String) name key]

/-- The empty table denotes the initial evaluation prefix. -/
public theorem interpret_initial (source : InputObservation Id Key Provenance) :
    (initial (Job := Job) (Diagnostic := Diagnostic) (Terminal := Terminal) source).interpret =
      Prefix.initial source := by
  simp [initial, interpret, Prefix.initial]

/-- Looking up the resulting table preserves both the decision and the next prefix. -/
public theorem interpret_offer [DecidableEq (Except Diagnostic Job)]
    (table : ReportTable Id Key Provenance Job Diagnostic Terminal) (name : List String)
    (answer : Except Diagnostic Job) :
    (table.offer name answer).map id interpret = table.interpret.offer name answer := by
  by_cases inserted : table.phase.offerDisposition table.reports[name]? answer = .inserted <;>
    simp [offer, Prefix.offer, interpret, inserted, report_insert]

/-- Finishing a table preserves the corresponding terminal observation of an evaluation. -/
public theorem interpret_finish (table : ReportTable Id Key Provenance Job Diagnostic Terminal)
    (terminal : Terminal) (certificate : Option (Set (List String))) :
    (table.finish terminal certificate).interpret = table.interpret.finish terminal certificate := by
  simp only [finish, interpret, Prefix.finish]

end ReportTable

end Hydra.Evaluator.Ingestion
