module

public import Batteries.Data.Except
public import Hydra.Evaluator.Backend
public import Hydra.Scheduler

/-!
Run one evaluation for one selected output. The controller accepts evidence
through the evaluator's report table and delegates the selected work to a
caller-supplied agent. The evaluation outcome and work result are observations
of separate operations.
-/

namespace Hydra.Controller

open Hydra.Evaluation (InputObservation)
open Hydra.Evaluator
open Hydra.Evaluator.Ingestion (ReportTable)

/-- Accepted reports and the separate observations of evaluation and selected work. -/
public structure BackendResult
    (Id Key Provenance Job Diagnostic Outcome Admission Output : Type) where
  /-- The terminal table with all accepted reports and no coverage certificate. -/
  table : ReportTable Id Key Provenance Job Diagnostic Unit
  /-- The backend outcome, or an I/O error that escaped the invocation. -/
  evaluation : Except IO.Error Outcome
  /-- The admission evidence and result of the selected work, if dispatched. -/
  work : Option (Admission × Except IO.Error Output)

/-- Accept reports for an attributed invocation and dispatch at most one task.

The caller supplies the source attribution. After each fresh binding, the
selection policy can use the accepted table to justify work. The controller
spawns the worker task before invoking the observer. Earlier bindings survive
a conflicting report. Even when evaluation fails, the controller joins any
spawned task and returns its result separately.
-/
public def runWith {Id Key Provenance Event Job Diagnostic Outcome Admission Output : Type}
    [DecidableEq (Except Diagnostic Job)]
    (backend : Backend Event Job Diagnostic Outcome)
    (source : InputObservation Id Key Provenance)
    (select : List String → ReportTable Id Key Provenance Job Diagnostic Unit → Option Admission)
    (dispatch : Admission → IO Output) (onReport : Event → IO Unit := fun _ => pure ()) :
    IO (BackendResult Id Key Provenance Job Diagnostic Outcome Admission Output) := do
  let table ← IO.mkRef
    (ReportTable.initial (Job := Job) (Diagnostic := Diagnostic) (Terminal := Unit) source)
  let worker ← IO.mkRef (none : Option (Admission × Task (Except IO.Error Output)))
  let evaluation : Except IO.Error Outcome ← try
    let outcome ← backend.run fun event => do
      let (name, answer) := backend.interpret event
      let (disposition, accepted) := (← table.get).offer name answer
      match disposition with
      | .inserted =>
        table.set accepted
        if (← worker.get).isNone then
          if let some admission := select name accepted then
            let task ← IO.asTask (prio := .dedicated) (dispatch admission)
            worker.set (some (admission, task))
        onReport event
      | .duplicate => pure ()
      | .conflict => throw (IO.userError s!"conflicting evaluator reports for {repr name}")
      | .closed => throw (IO.userError "evaluator reported after its invocation closed")
    pure (.ok outcome)
  catch cause =>
    pure (.error cause)
  let work ← (← worker.get).mapM fun (admission, task) => do
    return (admission, ← IO.wait task)
  return ⟨(← table.get).finish (), evaluation, work⟩

/-- Observations of an evaluation and its optional selected work. -/
public structure RunResult (Id Key Provenance Output : Type) where
  /-- The terminal table with all accepted reports and no coverage certificate. -/
  table : ReportTable Id Key Provenance Iets.Job Iets.Diagnostic Unit
  /-- The terminal observation of the evaluator invocation. -/
  evaluation : Except Iets.RunError Unit
  /-- The admission evidence and result of the selected work, if it was dispatched. -/
  work : Option (Scheduler.Admission Id Key Provenance × Except IO.Error Output)

/-- Dispatch on the first accepted report that meets the selection while the
evaluator continues reading. The observer receives each inserted report after
any task for it has been spawned. A conflicting report terminates the invocation,
preserving the earlier binding. Once the evaluator returns, wait for any work
already dispatched, including when evaluation fails. -/
public def runOne {Id Key Provenance Output : Type}
    (executable : String) (args : Array String) (source : InputObservation Id Key Provenance)
    (selection : Scheduler.Selection) (dispatch : Scheduler.Admission Id Key Provenance → IO Output)
    (onReport : Iets.Report → String → IO Unit := fun _ _ => pure ()) :
    IO (RunResult Id Key Provenance Output) := do
  let result ← runWith (Iets.backend executable args) source
    (fun name table => if name == selection.name then Scheduler.admit selection table else none)
    dispatch (fun (report, line) => onReport report line)
  let evaluation := match result.evaluation with
    | .ok outcome => outcome
    | .error cause => .error (.processFailed cause)
  return ⟨result.table, evaluation, result.work⟩

end Hydra.Controller
