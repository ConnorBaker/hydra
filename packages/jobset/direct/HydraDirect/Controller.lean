module

public import Batteries.Data.Except
public import HydraEvaluationApi.Backend
public import HydraDirect.Scheduler
public import HydraNix.Iets
import all HydraIngestion.Ingestion
import all HydraIngestion.EvaluationIngestion
import Std.Sync.Mutex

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

/-- Any suffix of reports offered after sealing leaves the invocation unchanged.
Each offer in that suffix takes the closed branch, before selection or observation. -/
public theorem sealed_reports {Id Key Provenance Job Diagnostic : Type}
    [DecidableEq (Except Diagnostic Job)]
    (table : ReportTable Id Key Provenance Job Diagnostic Unit)
    (events : List (List String × Except Diagnostic Job)) :
    events.foldl (fun t e => (t.offer e.1 e.2).2) (table.finish ()) = table.finish () ∧
    ∀ name answer, ((table.finish ()).offer name answer).1 = .closed := by
  have step (name answer) :
      (table.finish ()).offer name answer = (.closed, table.finish ()) := by
    cases h : table.phase <;>
      simp [ReportTable.offer, ReportTable.finish, h, Evaluation.Phase.finish,
        Evaluation.Phase.offerDisposition]
  refine ⟨?_, fun name answer => by rw [step]⟩
  exact List.foldlRecOn (motive := (· = table.finish ())) events _ rfl
    fun _ closed _ _ => by rw [closed, step]

/-- Accept reports for an attributed invocation and dispatch at most one task.

The caller supplies the source attribution. After each fresh binding, the
selection policy can use the accepted table to justify work. The controller
spawns the worker task before invoking the observer. Earlier bindings survive
a conflicting report. On either backend exit, seal the table and wait for
accepted observers and the selected worker, even when evaluation fails.

The backend must still serialize delivery for ordered observations and propagate
consumer errors. Overlapping emissions can run observers concurrently. Each
observer and worker must be able to finish without waiting for this call to return. -/
public def runWith {Id Key Provenance Event Job Diagnostic Outcome Admission Output : Type}
    [DecidableEq (Except Diagnostic Job)]
    (backend : Backend Event Job Diagnostic Outcome)
    (source : InputObservation Id Key Provenance)
    (select : List String → ReportTable Id Key Provenance Job Diagnostic Unit → Option Admission)
    (dispatch : Admission → IO Output) (onReport : Event → IO Unit := fun _ => pure ()) :
    IO (BackendResult Id Key Provenance Job Diagnostic Outcome Admission Output) := do
  let initial := ReportTable.initial (Job := Job) (Diagnostic := Diagnostic) (Terminal := Unit) source
  let gate ← Std.Mutex.new (initial, (none : Option (Admission × Task (Except IO.Error Output))), 0)
  let drained ← IO.Promise.new (α := Unit)
  let evaluation ← (backend.run fun event => do
    let (name, answer) := backend.interpret event
    let inserted ← gate.atomically do
      let (table, worker, active) ← get
      let (disposition, accepted) := table.offer name answer
      match disposition with
      | .inserted =>
        let mut selected := worker
        if worker.isNone then
          if let some admission := select name accepted then
            let task ← IO.asTask (prio := .dedicated) (dispatch admission)
            selected := some (admission, task)
        set (accepted, selected, active + 1)
        return true
      | .duplicate => return false
      | .conflict => throw (IO.userError s!"conflicting evaluator reports for {repr name}")
      | .closed => throw (IO.userError "evaluator reported after its invocation closed")
    if inserted then
      try onReport event
      finally
        gate.atomically do
          let (table, worker, active) ← get
          set (table, worker, active - 1)
          if let .sealed .. := table.phase then
            if active == 1 then drained.resolve ()).toBaseIO
  let (table, worker, active) ← gate.atomically do
    let (table, worker, active) ← get
    let closed := (table.finish (), worker, active)
    set closed
    return closed
  if active != 0 then IO.wait drained.result!
  let work ← worker.mapM fun (admission, task) => do
    return (admission, ← IO.wait task)
  return ⟨table, evaluation, work⟩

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
