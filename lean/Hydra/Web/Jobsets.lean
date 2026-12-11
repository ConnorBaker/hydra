module

public import Hydra.Agent
public import Hydra.Controller
public import Hydra.Controller.JobsetDispatch
public import Hydra.Jobset.Service
import Std.Sync.Mutex

/-!
A process-local service for operator-configured jobsets. An invocation has one
input binding and can start work for each configured named output as its report
arrives. The service retains the latest invocation for each jobset.
-/

namespace Hydra.Web.Jobsets

open Lean
open Hydra.Evaluator
open Hydra.Jobset
open Hydra.Controller.JobsetDispatch (Pool Worker)

/-- The explicit evaluator, realization tools, and shared store used by this service. -/
public structure Tools where
  iets : String
  nix : System.FilePath
  nixStore : System.FilePath
  store : String
  storeDir : System.FilePath
  deriving FromJson

/-- A trusted operator's resolved target, evaluator options, and output selections. -/
public structure Jobset where
  project : String
  name : String
  enabled : Bool := true
  source : String
  evaluationArgs : Array String := #[]
  selections : Array Selection

public instance : FromJson Jobset where
  fromJson? json := do
    let fields ← json.getObj?
    let enabled ← (fields.get? "enabled").mapM fromJson?
    let evaluationArgs ← (fields.get? "evaluationArgs").mapM fromJson?
    return {
      project := ← json.getObjValAs? String "project"
      name := ← json.getObjValAs? String "name"
      enabled := enabled.getD true
      source := ← json.getObjValAs? String "source"
      evaluationArgs := evaluationArgs.getD #[]
      selections := ← json.getObjValAs? (Array Selection) "selections" }

/-- The configured evaluator options followed by the resolved input target. -/
public def Jobset.arguments (jobset : Jobset) : Array String :=
  jobset.evaluationArgs.push jobset.source

/-- Immutable configuration for the process's jobset service. -/
public structure Config where
  tools : Tools
  jobsets : Array Jobset
  workers : Option (Array Worker) := none

public instance : FromJson Config where
  fromJson? json := do
    let fields ← json.getObj?
    return {
      tools := ← json.getObjValAs? Tools "tools"
      jobsets := ← json.getObjValAs? (Array Jobset) "jobsets"
      workers := ← (fields.get? "workers").mapM fromJson? }

/-- The run identity, configured source, and actual evaluator arguments. -/
public abbrev Invocation := Evaluation.InputObservation Nat String (Array String)

/-- One selected output with its accepted Iets report and invocation binding. -/
public abbrev Admission := Scheduler.Admission Nat String (Array String)

/-- Evaluation and realization effects used by the jobset workflow. -/
public structure Runtime where
  evaluate : Invocation → Backend (Iets.Report × String) Iets.Job Iets.Diagnostic (Except Iets.RunError Unit)
  dispatch : Admission → IO Hydra.Store.Realization.Bundle
  workerName : Hydra.Store.Realization.Bundle → Option String := fun _ => none

/-- A successful realization observation at its configured worker. -/
public structure Realized where
  path : String
  worker : Option String

/-- Check that the runtime observed this admission's derivation, selected output,
and any output path already established by the accepted evaluator report. -/
public def Runtime.realize (runtime : Runtime) (admission : Admission) : IO Realized := do
  let bundle ← runtime.dispatch admission
  unless bundle.derivationPath == admission.job.drvPath do
    throw (IO.userError "the realization observation belongs to a different derivation")
  let output := admission.selection.output
  let some path := bundle.output? output
    | throw (IO.userError "the selected output was absent from its realization observation")
  if let some (_, some expected) := admission.job.outputs.find? (·.1 == output) then
    unless path == expected do
      throw (IO.userError "the realized output path differs from the accepted report")
  return ⟨path, runtime.workerName bundle⟩

/-- Invoke Iets and realize through the configured Nix store. -/
public def Tools.runtime (tools : Tools) : Runtime where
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

/-- The caller-facing jobset operations supplied by the local implementation. -/
public abbrev Service := Hydra.Jobset.Service

private structure LocalService where
  runtime : Runtime
  state : Std.Mutex State

private def routeName (name : String) : Bool :=
  !name.trimAscii.isEmpty && name != "." && name != ".." && !name.contains '/'

/-- Check the configured jobset identities, targets, and selected named outputs. -/
public def validateJobsets (jobsets : Array Jobset) : IO Unit := do
  let mut identities : Std.HashSet (String × String) := {}
  for jobset in jobsets do
    let identity := (jobset.project, jobset.name)
    unless routeName jobset.project && routeName jobset.name do
      throw (IO.userError "each project and jobset name must be a nonempty path component")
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

/-- Configure Iets and the Nix realization effect. A configured pool is shared
by all jobsets. Its worker stores receive derivations from the evaluation store. -/
public def Config.runtime (config : Config) : IO Runtime := do
  let tools := config.tools
  unless (System.FilePath.mk tools.iets).isAbsolute && tools.nix.isAbsolute &&
      tools.nixStore.isAbsolute && tools.storeDir.isAbsolute && !tools.store.trimAscii.isEmpty do
    throw (IO.userError "provide absolute tool and store directory paths and a nonempty store selector")
  let runtime := tools.runtime
  let some workers := config.workers | return runtime
  let pool ← Pool.open workers
  return { runtime with
    dispatch := pool.dispatch tools.nix ⟨tools.nixStore, tools.store⟩ tools.storeDir
    workerName := fun bundle => (workers.find? (·.store == bundle.client.store)).map (·.name) }

private def LocalService.list (service : LocalService) : IO (Array Summary) := service.state.atomically do
  return (← get).entries.map fun entry =>
    ⟨entry.jobset.project, entry.jobset.name, entry.jobset.enabled, entry.latest.map (·.id)⟩

private def LocalService.read (service : LocalService) (project name : String) : IO (Option Detail) :=
  service.state.atomically do
    let entry ← pure ((← get).entries.find? (fun entry => entry.jobset.project == project && entry.jobset.name == name))
    return entry.map fun entry =>
      ⟨entry.jobset.project, entry.jobset.name, entry.jobset.enabled, entry.jobset.source,
        entry.jobset.selections, entry.latest⟩

private def LocalService.updateRun (service : LocalService) (index id : Nat) (update : Run → Run) : IO Unit :=
  service.state.atomically do
    modify fun state => { state with entries := state.entries.modify index fun entry =>
      { entry with latest := entry.latest.map fun run => if run.id == id then update run else run } }

private def evaluationStatus : Except IO.Error (Except Iets.RunError Unit) → EvaluationStatus
  | .ok (.ok ()) => ⟨.succeeded, none⟩
  | .error cause | .ok (.error (.processFailed cause)) | .ok (.error (.callbackFailed cause)) =>
    ⟨.failed, some cause.toString⟩
  | .ok (.error (.commandFailed code diagnostic)) => ⟨.failed, some s!"Iets exited with code {code}: {diagnostic}"⟩
  | .ok (.error (.invalidReport line cause)) => ⟨.failed, some s!"Iets report line {line}: {cause}"⟩

private def LocalService.realize (service : LocalService) (index id : Nat) (selection : Selection)
    (admission : Admission) : IO Unit := do
  service.updateRun index id fun run =>
    { run with builds := run.builds.push { selection, status := .running, derivationPath := admission.job.drvPath } }
  let (status, path, message, worker) ← try
    let realized ← service.runtime.realize admission
    pure (Status.succeeded, some realized.path, none, realized.worker)
  catch cause => pure (Status.failed, none, some cause.toString, none)
  service.updateRun index id fun run => { run with builds := run.builds.map fun build =>
    if build.selection == selection then { build with status, outputPath := path, message, worker } else build }

private def LocalService.evaluate (service : LocalService) (index : Nat) (jobset : Jobset) (run : Run) : IO Unit := do
  let source : Invocation := ⟨run.id, jobset.source, jobset.arguments⟩
  let tasks ← IO.mkRef (#[] : Array (Task (Except IO.Error Unit)))
  let backend := service.runtime.evaluate source
  let result ← Controller.runWith (Admission := Unit) (Output := Unit) backend source
    (fun _ _ => none) (fun _ => pure ()) fun event => do
      -- The controller invokes this callback only for the first accepted report for the name.
      let (name, answer) := backend.interpret event
      let selections := jobset.selections.filter (·.name == name)
      unless selections.isEmpty do
        let initial := Ingestion.ReportTable.initial (Terminal := Unit) source
        let (_, accepted) := initial.offer name answer
        for selection in selections do
          if let some admission := Scheduler.admit ⟨selection.name, selection.output⟩ accepted then
            let task ← IO.asTask (prio := .dedicated) (service.realize index run.id selection admission)
            tasks.modify (·.push task)
  service.updateRun index run.id fun run => { run with evaluation := evaluationStatus result.evaluation }
  let mut failure := none
  for task in ← tasks.get do
    if let .error cause ← IO.wait task then
      failure := failure.or (some cause)
  if let some cause := failure then throw cause

private def LocalService.execute (service : LocalService) (index : Nat) (jobset : Jobset) (run : Run) : IO Unit := do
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

private def LocalService.trigger (service : LocalService) (project name : String) (force : Bool) : IO TriggerResult :=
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

/-- Open a process-local service with caller-supplied evaluation and realization.
Accepted triggers share the active invocation while it is running. The next
trigger after termination creates a new invocation and replaces that observation.
Forcing a trigger bypasses the enabled policy. -/
public def openWith (jobsets : Array Jobset) (runtime : Runtime) : IO Service := do
  validateJobsets jobsets
  let entries := jobsets.map (fun jobset : Jobset => ({ jobset } : Entry))
  let service : LocalService := ⟨runtime, ← Std.Mutex.new { entries }⟩
  return ⟨service.list, service.read, fun project name force _ => service.trigger project name force⟩

/-- Check the static operator configuration and use the configured Iets and Nix tools. -/
public def openService (config : Config) : IO Service := do
  openWith config.jobsets (← config.runtime)

end Hydra.Web.Jobsets
