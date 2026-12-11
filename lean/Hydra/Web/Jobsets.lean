import Hydra.Agent
import Hydra.Controller
import Std.Sync.Mutex

/-!
A process-local service for operator-configured jobsets. An invocation has one
input binding and can start work for each configured named output as its report
arrives. The service retains the latest invocation for each jobset.
-/

namespace Hydra.Web.Jobsets

open Lean
open Hydra.Evaluator

/-- The explicit evaluator, realization tools, and shared store used by this service. -/
structure Tools where
  iets : String
  nix : System.FilePath
  nixStore : System.FilePath
  store : String
  storeDir : System.FilePath
  deriving FromJson

/-- A selected output at an attribute path, with its path segments preserved. -/
structure Selection where
  name : List String
  output : String
  deriving FromJson, ToJson, BEq, Repr

/-- A trusted operator's resolved target, evaluator options, and output selections. -/
structure Jobset where
  project : String
  name : String
  enabled : Bool := true
  source : String
  evaluationArgs : Array String := #[]
  selections : Array Selection
  deriving FromJson

/-- Immutable configuration for the process's jobset service. -/
structure Config where
  tools : Tools
  jobsets : Array Jobset
  deriving FromJson

inductive Status where
  | running
  | succeeded
  | failed
  deriving BEq, Repr

instance : ToJson Status := ⟨fun status => toJson (match status with
  | .running => "running"
  | .succeeded => "succeeded"
  | .failed => "failed")⟩

/-- The outcome of the evaluator process, observed independently of realizations. -/
structure EvaluationStatus where
  status : Status
  message : Option String := none
  deriving ToJson

/-- A selected output becomes visible here after admission from an accepted report. -/
structure Build where
  selection : Selection
  status : Status
  derivationPath : String
  outputPath : Option String := none
  message : Option String := none
  deriving ToJson

/-- One process-local invocation and its independently observed outcomes. -/
structure Run where
  id : Nat
  source : String
  status : Status := .running
  evaluation : EvaluationStatus := ⟨.running, none⟩
  builds : Array Build := #[]
  message : Option String := none
  deriving ToJson

/-- One row in the configured jobset inventory. -/
structure Summary where
  project : String
  name : String
  enabled : Bool
  runId : Option Nat
  deriving ToJson

/-- The selected configuration and latest process-local invocation, when present. -/
structure Detail where
  project : String
  name : String
  enabled : Bool
  source : String
  selections : Array Selection
  latest : Option Run
  deriving ToJson

inductive TriggerResult where
  | unknown
  | disabled
  | accepted (runId : Nat) (reused : Bool)
  deriving Repr

/-- The run identity, configured source, and actual evaluator arguments. -/
abbrev Invocation := Evaluation.InputObservation Nat String (Array String)

/-- One selected output with its accepted Iets report and invocation binding. -/
abbrev Admission := Scheduler.Admission Nat String (Array String)

/-- Evaluation and realization effects used by the jobset workflow. -/
structure Runtime where
  evaluate : Invocation → Backend (Iets.Report × String) Iets.Job Iets.Diagnostic (Except Iets.RunError Unit)
  dispatch : Admission → IO Hydra.Store.Realization.Bundle

/-- Invoke Iets and realize through the configured Nix store. -/
def Tools.runtime (tools : Tools) : Runtime where
  evaluate input := Iets.backend tools.iets input.provenance
  dispatch admission := Agent.realize tools.nix ⟨tools.nixStore, tools.store⟩ tools.storeDir
    admission.job admission.selection.output

private structure Entry where
  jobset : Jobset
  latest : Option Run := none
  task : Option (Task (Except IO.Error Unit)) := none

private structure State where
  entries : Array Entry
  nextRunId : Nat := 1

/-- The service holds one process-local record and at most one active invocation per jobset. -/
structure Service where
  private mk ::
  private runtime : Runtime
  private state : Std.Mutex State

private def validateJobsets (jobsets : Array Jobset) : IO Unit := do
  let mut identities : Std.HashSet (String × String) := {}
  for jobset in jobsets do
    let identity := (jobset.project, jobset.name)
    unless !jobset.project.trimAscii.isEmpty && !jobset.name.trimAscii.isEmpty do
      throw (IO.userError "each jobset requires a project and name")
    if identities.contains identity then
      throw (IO.userError s!"duplicate jobset {jobset.project}/{jobset.name}")
    identities := identities.insert identity
    unless !jobset.source.trimAscii.isEmpty && !jobset.source.startsWith "-" && !jobset.selections.isEmpty do
      throw (IO.userError s!"jobset {jobset.project}/{jobset.name} requires a source and selected outputs")
    let mut selections : Std.HashSet (List String × String) := {}
    for selection in jobset.selections do
      unless !selection.name.isEmpty && !selection.name.any String.isEmpty &&
          !selection.output.trimAscii.isEmpty && !selection.output.contains ',' &&
          !selection.output.contains '^' && !selection.output.contains '#' && selection.output != "*" do
        throw (IO.userError s!"invalid output selection in {jobset.project}/{jobset.name}")
      let pair := (selection.name, selection.output)
      if selections.contains pair then
        throw (IO.userError s!"duplicate output selection in {jobset.project}/{jobset.name}")
      selections := selections.insert pair

/-- Start with a validated inventory and caller-supplied evaluation and realization effects. -/
def openWith (jobsets : Array Jobset) (runtime : Runtime) : IO Service := do
  validateJobsets jobsets
  let entries := jobsets.map (fun jobset : Jobset => ({ jobset } : Entry))
  return ⟨runtime, ← Std.Mutex.new { entries }⟩

/-- Check the static operator configuration and use the configured Iets and Nix tools. -/
def openService (config : Config) : IO Service := do
  let tools := config.tools
  unless (System.FilePath.mk tools.iets).isAbsolute && tools.nix.isAbsolute &&
      tools.nixStore.isAbsolute && tools.storeDir.isAbsolute && !tools.store.trimAscii.isEmpty do
    throw (IO.userError "provide absolute tool and store directory paths and a nonempty store selector")
  openWith config.jobsets tools.runtime

/-- Observe the configured jobsets and their current process-local run IDs. -/
def Service.list (service : Service) : IO (Array Summary) := service.state.atomically do
  return (← get).entries.map fun entry =>
    ⟨entry.jobset.project, entry.jobset.name, entry.jobset.enabled, entry.latest.map (·.id)⟩

/-- Read the latest observed invocation for an exact configured jobset. -/
def Service.read (service : Service) (project name : String) : IO (Option Detail) :=
  service.state.atomically do
    let entry ← pure ((← get).entries.find? (fun entry => entry.jobset.project == project && entry.jobset.name == name))
    return entry.map fun entry =>
      ⟨entry.jobset.project, entry.jobset.name, entry.jobset.enabled, entry.jobset.source,
        entry.jobset.selections, entry.latest⟩

private def Service.updateRun (service : Service) (index id : Nat) (update : Run → Run) : IO Unit :=
  service.state.atomically do
    modify fun state => { state with entries := state.entries.modify index fun entry =>
      { entry with latest := entry.latest.map fun run => if run.id == id then update run else run } }

private def evaluationStatus : Except IO.Error (Except Iets.RunError Unit) → EvaluationStatus
  | .ok (.ok ()) => ⟨.succeeded, none⟩
  | .error cause | .ok (.error (.processFailed cause)) | .ok (.error (.callbackFailed cause)) =>
    ⟨.failed, some cause.toString⟩
  | .ok (.error (.commandFailed code diagnostic)) => ⟨.failed, some s!"Iets exited with code {code}: {diagnostic}"⟩
  | .ok (.error (.invalidReport line cause)) => ⟨.failed, some s!"Iets report line {line}: {cause}"⟩

private def Service.realize (service : Service) (index id : Nat) (selection : Selection)
    (admission : Admission) : IO Unit := do
  let (status, path, message) ← try
    let bundle ← service.runtime.dispatch admission
    unless bundle.derivationPath == admission.job.drvPath do
      throw (IO.userError "the realization observation belongs to a different derivation")
    let some path := bundle.output? selection.output
      | throw (IO.userError "the selected output was absent from its realization observation")
    pure (Status.succeeded, some path, none)
  catch cause => pure (Status.failed, none, some cause.toString)
  service.updateRun index id fun run => { run with builds := run.builds.map fun build =>
    if build.selection == selection then { build with status, outputPath := path, message } else build }

private def Service.evaluate (service : Service) (index : Nat) (jobset : Jobset) (run : Run) : IO Unit := do
  let arguments := jobset.evaluationArgs.push jobset.source
  let source : Invocation := ⟨run.id, jobset.source, arguments⟩
  let tasks ← IO.mkRef (#[] : Array (Task (Except IO.Error Unit)))
  let backend := service.runtime.evaluate source
  let result ← Controller.runWith (Admission := Unit) (Output := Unit) backend source
    (fun _ _ => none) (fun _ => pure ()) fun (report, _) => do
      -- The controller invokes this callback only for the first accepted report for the name.
      let selections := jobset.selections.filter (·.name == report.name)
      unless selections.isEmpty do
        let initial := Ingestion.ReportTable.initial (Terminal := Unit) source
        let (_, accepted) := initial.offer report.name report.result
        for selection in selections do
          if let some admission := Scheduler.admit ⟨selection.name, selection.output⟩ accepted then
            service.updateRun index run.id fun run =>
              { run with builds := run.builds.push ⟨selection, .running, admission.job.drvPath, none, none⟩ }
            let task ← IO.asTask (prio := .dedicated) (service.realize index run.id selection admission)
            tasks.modify (·.push task)
  service.updateRun index run.id fun run => { run with evaluation := evaluationStatus result.evaluation }
  let mut failure := none
  for task in ← tasks.get do
    if let .error cause ← IO.wait task then
      failure := failure.or (some cause)
  if let some cause := failure then throw cause

private def Service.execute (service : Service) (index : Nat) (jobset : Jobset) (run : Run) : IO Unit := do
  let evaluated ← (service.evaluate index jobset run).toBaseIO
  service.state.atomically do
    modify fun state => { state with entries := state.entries.modify index fun entry =>
      let latest := entry.latest.map fun observed =>
        let missing := observed.builds.size != jobset.selections.size
        let failed := observed.evaluation.status != .succeeded || observed.builds.any (·.status != .succeeded)
        let message := match evaluated with
          | .error cause => some cause.toString
          | .ok () => if missing then some "Some selected outputs have no accepted admission" else none
        let status : Status := if evaluated.isOk && !missing && !failed then .succeeded else .failed
        let evaluation : EvaluationStatus :=
          if observed.evaluation.status == .running then ⟨.failed, message⟩ else observed.evaluation
        { observed with status, evaluation, message }
      { entry with latest, task := none } }

/-- Start an invocation in the background. While it is active, repeat triggers
return the same process-local ID. After it ends, the next trigger creates a new
invocation and its observation replaces the previous one. `force` bypasses the
configured enabled flag and leaves active-run coalescing in effect. -/
def Service.trigger (service : Service) (project name : String) (force : Bool) : IO TriggerResult :=
  service.state.atomically do
    let state ← get
    let some index := state.entries.findIdx? (fun entry => entry.jobset.project == project && entry.jobset.name == name)
      | return .unknown
    let some entry := state.entries[index]? | return .unknown
    if !entry.jobset.enabled && !force then return .disabled
    if let some run := entry.latest then
      if run.status == .running then return .accepted run.id true
    let run : Run := { id := state.nextRunId, source := entry.jobset.source }
    let task ← IO.asTask (prio := .dedicated) (service.execute index entry.jobset run)
    let entries := state.entries.set! index { entry with latest := some run, task := some task }
    set (⟨entries, state.nextRunId + 1⟩ : State)
    return .accepted run.id false

end Hydra.Web.Jobsets
