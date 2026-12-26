module

public import HydraJobsetApi.AttemptLogs
public import HydraJobsetApi.Service
public import HydraNix.Direct
public import HydraNixApi.Outputs
public import HydraDirect.Controller
public import HydraDirect.JobsetDispatch
public import HydraPlacementRpc.RemotePlanner
public import HydraStoreApi.Evaluation
public import HydraWebLocal.Jobsets.Definition
public import HydraWebLocal.Parity
public import Std.Data.TreeMap
import HydraFoundation.Config
import HydraFoundation.Hex
import HydraFoundation.PureStep
import HydraNix.Nix.Log
import Std.Sync.Mutex
import Std.Time.DateTime.Timestamp

/-!
A process-local service for operator-configured jobsets. An invocation has one
input binding and can start work for each configured named output as its report
arrives. The service retains all invocations for its lifetime.
-/

namespace Hydra.Web.Jobsets

open Lean

open Hydra.Evaluator

open Hydra.Jobset

open Hydra.Controller.JobsetDispatch (Failure Planner Pool Worker)

/-- Two successive clock reads at a local observation boundary. Only
the wall reading is meaningful outside this process. -/
public structure Stamp where
  /-- Unix epoch milliseconds, absent if the wall clock could not be read. -/
  wall : Option Int
  /-- Monotonic milliseconds in the local service. -/
  tick : Nat

/-- A failed timestamp read must not change the result of the operation. -/
public def Stamp.now : BaseIO Stamp := do
  let wall ← Std.Time.Timestamp.now.toBaseIO
  return ⟨wall.toOption.map (fun t => t.toMillisecondsSinceUnixEpoch.val), ← IO.monoMsNow⟩

/-- Expose only an available wall reading. -/
public def Stamp.start (s : Stamp) : Option Timing :=
  s.wall.map Timing.started

/-- Close a sample only when both wall observations are available. A
regressing monotonic clock makes the duration unknown. -/
public def Stamp.finish (s e : Stamp) : Option Timing :=
  match s.wall, e.wall with
  | some a, some b =>
    some (.finished a b (if s.tick ≤ e.tick then some (e.tick - s.tick) else none))
  | _, _ => s.start

/-- Observations retained for one jobset in one local service lifetime. -/
public structure LocalHistory where
  /-- Earlier invocations, indexed by their service-assigned number. -/
  previous : Std.TreeMap Nat Run := {}
  /-- The only invocation still eligible for progress updates. -/
  latest : Option Run := none

namespace LocalHistory

/-- Read an invocation within this history. -/
public def lookup (h : LocalHistory) (id : Nat) : Option Run :=
  h.latest.filter (·.id == id) <|> h.previous[id]?

/-- The progress exposed in a local listing. -/
public def summary (h : LocalHistory) (epoch : String) : Option Latest :=
  h.latest.map fun run => .observed run.id epoch run.summary

/-- Return an immediate trigger reply, or proceed to a fresh launch. -/
public def reply (h : LocalHistory) (enabled force : Bool) : Option TriggerResult :=
  if enabled || force then
    h.latest.bind fun run =>
      if run.status == .running then some (.accepted run.id true) else none
  else some .disabled

/-- Retain the preceding observation when installing the new invocation. -/
public def start (h : LocalHistory) (run : Run) : LocalHistory :=
  ⟨h.latest.elim h.previous fun old => h.previous.insert old.id old, some run⟩

/-- Progress and finalization change only the latest observation and keep
its assigned identity. -/
public def update (h : LocalHistory) (f : Run → Run) : LocalHistory :=
  { h with latest := h.latest.map fun run => { f run with id := run.id } }

end LocalHistory

/-- The explicit evaluator, realization tools, and shared store used by this service. -/
public structure Tools where
  iets : String
  nix : System.FilePath
  nixStore : System.FilePath
  store : String
  storeDir : System.FilePath
  deriving FromJson

/-- Immutable configuration for the process's jobset service. -/
public structure Config where
  tools : Tools
  jobsets : Array Jobset
  workers : Option (Array Worker) := none
  /-- Optional advisory planner for the process-local direct worker pool. -/
  realizationPlanner : Option Scheduler.RemotePlanner := none
  /-- Allow log reads from the explicitly trusted local store. -/
  localBuildLogs : Bool := false
  /-- Retain declared direct inputs for local builds without a worker pool. -/
  localBuildInputs : Bool := false
  /-- Publish provisional step snapshots during local realization without a pool. -/
  localBuildProgress : Bool := false

public instance : FromJson Config where
  fromJson? json :=
    Hydra.Config.decodeObj json fun obj =>
      (fun tools jobsets workers realizationPlanner localBuildLogs localBuildInputs localBuildProgress =>
        { tools, jobsets, workers, realizationPlanner,
          localBuildLogs, localBuildInputs, localBuildProgress : Config }) <$>
        Hydra.Config.field obj "tools" <*>
        Hydra.Config.field obj "jobsets" <*>
        Hydra.Config.optField obj "workers" <*>
        Hydra.Config.optField obj "realizationPlanner" <*>
        Hydra.Config.fieldD obj "localBuildLogs" false <*>
        Hydra.Config.fieldD obj "localBuildInputs" false <*>
        Hydra.Config.fieldD obj "localBuildProgress" false

/-- One selected output with its accepted Iets report and invocation binding. -/
public abbrev Admission := Scheduler.Admission Nat String (Array String)

/-- Realize a single admission, optionally reporting its observed activities. -/
public abbrev AdmissionDispatch := Option Store.Realization.Observer → Admission →
  IO (Except Failure Store.Realization.Bundle)

/-- Evaluation and realization effects used by the jobset workflow. -/
public structure Runtime where
  evaluate : Invocation → Backend (Iets.Report × String) Iets.Job Iets.Diagnostic (Except Iets.RunError Unit)
  /-- The same dispatcher handles local admissions with or without an
  activity observer. Providers without activity evidence can ignore it. -/
  dispatch : AdmissionDispatch
  workerName : Hydra.Store.Realization.Bundle → Option String := fun _ => none
  /-- Dispatch work cited from a particular trusted evaluator store. -/
  dispatchFrom : Option (String → AdmissionDispatch) := none
  /-- Configured roles and any live per-route call counters. -/
  machines : BaseIO (Array Machine) := pure #[]
  /-- A custom dispatcher need not reveal its execution paths. -/
  topology : Option Topology := none
  /-- Retain declared inputs from the trusted realization observation. -/
  retainInputs : Bool := false

/-- A successful realization observation at its configured worker. -/
public structure Realized where
  path : String
  worker : Option String

/-- The accepted realization for the exact admitted derivation and named
output, preserving the worker scope needed for publication. -/
public structure ObservedRealization (admission : Admission) where
  /-- The checked bundle and its worker store. -/
  bundle : Hydra.Store.Realization.Bundle
  /-- The selected path and optional worker name. -/
  result : Realized
  /-- The worker named the admitted derivation. -/
  derivation : bundle.derivationPath = admission.job.drvPath
  /-- The bundle named the selected output at this path. -/
  selected : bundle.output? admission.selection.output = some result.path
  /-- Exactly one declaration, with any known literal equal to the observed path. -/
  declared : OutputPath.agrees admission.job.outputs admission.selection.output result.path = true

private def expandStorePath (storeDir : System.FilePath) (base : String) : String :=
  (storeDir / base).toString

/-- Project the checked document in the admission's own invocation. A dynamic
requirement cannot be represented by a flat list of output names. -/
public def ObservedRealization.inputs {a : Admission} (r : ObservedRealization a)
    (project name epoch : String) : Option DeclaredInputs :=
  let d := r.bundle.declaration
  if d.inputDerivations.all (fun row => row.2.dynamicOutputs.isEmpty) then
    some {
      key := ⟨project, name, epoch, a.source.id, ⟨a.selection.name, a.selection.output⟩⟩
      derivationPath := r.bundle.derivationPath
      outputPath := r.result.path
      sources := d.inputSources.map (expandStorePath r.bundle.storeDir)
      derivations := d.inputDerivations.map fun (base, requirements) =>
        ⟨expandStorePath r.bundle.storeDir base, requirements.outputs⟩ }
  else none

private def Runtime.checkRealization (runtime : Runtime) (admission : Admission)
    (bundle : Hydra.Store.Realization.Bundle) : Except Failure (ObservedRealization admission) := do
  if derivation : bundle.derivationPath = admission.job.drvPath then
    let output := admission.selection.output
    match selected : bundle.output? output with
    | none => throw (.unconfirmed "the selected output was absent from its realization observation")
    | some path =>
      if declared : OutputPath.agrees admission.job.outputs output path = true then
        return ⟨bundle, ⟨path, runtime.workerName bundle⟩, derivation, selected, declared⟩
      else throw (.unconfirmed "expected one matching output in the accepted report")
  else throw (.unconfirmed "the realization observation belongs to a different derivation")

/-- Observe the admitted bundle, including the worker store and its exact
derivation and selected output bindings. Pass the optional observer to
the dispatcher selected by the origin. -/
public def Runtime.observeBundleFrom (runtime : Runtime) (store : Option String) (admission : Admission)
    (observer : Option Store.Realization.Observer := none) :
    BaseIO (Except Failure (ObservedRealization admission)) := do
  let dispatch ← match store, runtime.dispatchFrom with
    | none, _ => pure runtime.dispatch
    | some origin, some dispatch => pure (dispatch origin)
    | some _, none => return .error (.unconfirmed "this runtime cannot stage work from the cited evaluator store")
  let observed ← (dispatch observer admission).toBaseIO
  return match observed with
    | .error cause => .error (.unconfirmed cause.toString)
    | .ok outcome => outcome >>= runtime.checkRealization admission

/-- Observe the admitted bundle from the default evaluation store. -/
public def Runtime.observeBundle (runtime : Runtime) (admission : Admission) :
    BaseIO (Except Failure (ObservedRealization admission)) :=
  runtime.observeBundleFrom none admission

/-- Observe realization, maintaining the distinction between a reported
failure and an unavailable or mismatched observation. -/
public def Runtime.observeRealization (runtime : Runtime) (admission : Admission) :
    BaseIO (Except Failure Realized) :=
  Except.map ObservedRealization.result <$> runtime.observeBundle admission

/-- Check the selected output for a process-local caller. -/
public def Runtime.realize (runtime : Runtime) (admission : Admission) : IO Realized := do
  match ← runtime.observeRealization admission with
  | .ok result => return result
  | .error failure => throw (IO.userError failure.message)

private def Tools.localDispatch (tools : Tools) (progress : Option Store.Realization.Progress)
    (capture : Option (String × Agent.NixActivities.Record) := none) :
    AdmissionDispatch := fun observer admission =>
  Except.ok <$> Agent.realize tools.nix ⟨tools.nixStore, tools.store⟩
    tools.storeDir admission.job admission.selection.output observer progress capture

/-- Invoke Iets and realize through the configured Nix store. -/
public def Tools.runtime (tools : Tools) (processes : Option Iets.Processes := none) : Runtime where
  evaluate input := Iets.backend tools.iets input.provenance processes
  dispatch := tools.localDispatch none
  dispatchFrom := some fun origin observer admission => Except.ok <$> Agent.realizeFrom tools.nix
    ⟨tools.nixStore, origin⟩ ⟨tools.nixStore, tools.store⟩ tools.storeDir admission.job admission.selection.output observer

/-- A local dispatcher receiving a provisional sink for this admission
in addition to the final observer. -/
public abbrev ProgressDispatch := Store.Realization.Progress → AdmissionDispatch

/-- Only the opted-in direct store path publishes provisional steps. -/
public def Config.progressDispatch (config : Config) : Option ProgressDispatch :=
  if config.localBuildProgress && config.workers.isNone then
    some fun publish => config.tools.localDispatch (some publish)
  else none

private structure Entry extends LocalHistory where
  jobset : Jobset
  task : Option (Task (Except IO.Error Unit)) := none
  deleted : Bool := false
  /-- Snapshot of configured selections at the time each run was triggered. -/
  runSelections : Std.TreeMap Nat (Array Selection) := {}

private def Entry.isActiveFor (project name : String) (e : Entry) : Bool :=
  !e.deleted && e.jobset.project == project && e.jobset.name == name

private structure State where
  entries : Array Entry
  /-- Entry index at invocation ID minus one. Histories own the observations. -/
  owners : Array Nat := #[]

private def State.findActiveIdx? (st : State) (project name : String) : Option Nat :=
  st.entries.findIdx? (Entry.isActiveFor project name)

private def State.findActive? (st : State) (project name : String) : Option Entry :=
  st.entries.find? (Entry.isActiveFor project name)

/-- The caller-facing jobset operations supplied by the local implementation. -/
public abbrev Service := Hydra.Jobset.Service

private structure LocalService where
  runtime : Runtime
  state : Std.Mutex State
  epoch : String
  progress : Option ProgressDispatch
  archive : Option (Tools × AttemptLogs.Sink)
  parity : Std.Mutex ParityStore
  buildTasks : Std.Mutex (Std.HashMap String (Task (Except IO.Error Unit)))

private def directMachines (workers : Array Worker) (pool : Pool) : BaseIO (Array Machine) := do
  let load ← pool.load
  return workers.mapIdx fun i worker =>
    { role := .realization, name := worker.name, systems := worker.systems, slots := some worker.slots
      inUse := load[i]?.map (·.held) : Machine }

/-- Configure Iets and the Nix realization effect. A configured pool is shared
by all jobsets. Its worker stores receive derivations from the evaluation store. -/
public def Config.runtime (config : Config) (processes : Option Iets.Processes := none)
    (planner : Option Planner := none) : IO Runtime := do
  let tools := config.tools
  unless (System.FilePath.mk tools.iets).isAbsolute && tools.nix.isAbsolute &&
      tools.nixStore.isAbsolute && tools.storeDir.isAbsolute && !tools.store.trimAscii.isEmpty do
    throw (IO.userError "provide absolute tool and store directory paths and a nonempty store selector")
  let runtime := tools.runtime processes
  let some workers := config.workers | do
    if config.realizationPlanner.isSome || planner.isSome then
      throw (IO.userError "realizationPlanner requires a configured direct worker inventory")
    return { runtime with topology := some ⟨.tool, .store, .direct⟩, retainInputs := config.localBuildInputs }
  if config.realizationPlanner.isSome && planner.isNone then
    throw (IO.userError "the gateway must supply its configured planner transport")
  let pool ← planner.elim (Pool.open workers) (Pool.openWith workers)
  return { runtime with
    topology := some ⟨.tool, .pool, if planner.isSome then .advisory else .reference⟩
    machines := directMachines workers pool
    dispatch := pool.dispatch tools.nix ⟨tools.nixStore, tools.store⟩ tools.storeDir
    dispatchFrom := some fun origin => pool.dispatch tools.nix ⟨tools.nixStore, origin⟩ tools.storeDir
    workerName := fun bundle => (workers.find? (·.store == bundle.client.store)).map (·.name) }

private def LocalService.entries (service : LocalService) : IO (Array Entry) :=
  service.state.atomically do return (← get).entries.filter (!·.deleted)

private def LocalService.list (service : LocalService) : IO (Array Summary) := do
  return (← service.entries).map fun entry =>
    ⟨entry.jobset.project, entry.jobset.name, entry.jobset.enabled,
      entry.summary service.epoch⟩

private def LocalService.steps (service : LocalService) : IO (Array StepSummary) := do
  return (← service.entries).map fun entry => StepSummary.ofLatest entry.jobset.project entry.jobset.name
    entry.jobset.enabled service.epoch entry.latest

/-- Number of IDs visible below an optional exclusive bound in the direct
service's dense, append-only index. Position zero owns ID one. -/
public def catalogUpper (owners : Array Nat) (before : Option Nat) : Nat :=
  before.elim owners.size fun id => min owners.size (id - 1)

private def directWork (status : Status) : Work :=
  { status := some (match status with
      | .pending => .pending
      | .running => .running
      | .succeeded => .succeeded
      | .failed => .failed
      | .cancelled => .cancelled
      | .unconfirmed => .unconfirmed) }

/-- Capture the index and histories in one observation. Resolve only this
page's IDs against the same immutable snapshot after releasing the mutex. -/
private def LocalService.catalog (service : LocalService) (query : CatalogQuery) :
    IO CatalogResult := do
  unless query.valid && query.limit ≤ maxHistoryPageSize do
    throw (IO.userError "invalid catalog query")
  let scope := service.epoch
  if query.before.any (·.scope != scope) then return .expired
  let state ← service.state.atomically get
  let upper := catalogUpper state.owners (query.before.map (·.id))
  let count := min upper query.limit
  let mut runs : Array CatalogRun := #[]
  for offset in [:count] do
    let id := upper - offset
    let some entry := state.owners[id - 1]?.bind fun index => state.entries[index]?
      | throw (IO.userError "missing catalog owner")
    let some run := entry.lookup id | throw (IO.userError "missing catalog invocation")
    let builds := run.builds.map fun build =>
      { selection := build.selection, work := directWork build.status : CatalogBuild }
    runs := runs.push {
      project := entry.jobset.project, name := entry.jobset.name,
      handle := ⟨some scope, run.id⟩, evaluation := directWork run.evaluation.status, builds }
  let next : Option CatalogCursor := if count < upper then some ⟨scope, upper - count + 1⟩ else none
  return .page ⟨.direct, scope, runs, next⟩

private def LocalService.snapshot (service : LocalService) (project name : String) : IO (Option Entry) :=
  service.state.atomically do
    return (← get).findActive? project name

private def LocalService.read (service : LocalService) (project name : String) : IO (Option Detail) := do
  return (← service.snapshot project name).map fun entry =>
    ⟨entry.jobset.project, entry.jobset.name, entry.jobset.enabled, entry.jobset.source,
      entry.jobset.selections, entry.latest, entry.latest.map fun _ => service.epoch⟩

private def LocalService.history (service : LocalService) (project name : String) :
    IO (Option History) := OptionT.run do
  let entry ← OptionT.mk <| service.snapshot project name
  let handle := fun (run : Run) => (⟨some service.epoch, run.id⟩ : RunHandle)
  let runs := entry.previous.toArray.map fun (_, run) => handle run
  return ⟨project, name, entry.latest.elim runs fun last => runs.push (handle last)⟩

/-- Seek within one immutable snapshot, outside the mutex. The first
page fixes the last visible run even if subsequent triggers append work. -/
private def Entry.historyPage (entry : Entry) (epoch : String)
    (cursor : Option HistoryCursor) (limit : Nat) : IO HistoryResult := do
  let (project, name) := (entry.jobset.project, entry.jobset.name)
  let some last := entry.latest
    | return if cursor.isSome then .expired else .page ⟨project, name, #[], 0, none, none⟩
  let handle := fun id => (⟨some epoch, id⟩ : RunHandle)
  let after := cursor.elim 0 (·.after)
  let bound := cursor.elim (handle last.id) (·.through)
  if cursor.isSome && (after == 0 || after ≥ bound.id || bound.epoch != some epoch ||
      (bound.id != last.id && !entry.previous.contains bound.id)) then return .expired
  let mut runs := #[]
  for (id, _) in entry.previous[after<...*] do
    if id > bound.id then break
    runs := runs.push (handle id)
    if runs.size == limit then break
  if runs.size < limit && last.id == bound.id then runs := runs.push bound
  historySlice project name cursor limit bound runs

private def LocalService.historyPage (service : LocalService) (project name : String)
    (cursor : Option HistoryCursor) (limit : Nat) : IO HistoryResult := do
  unless 0 < limit && limit ≤ maxHistoryPageSize do throw (IO.userError "invalid history page width")
  let some entry ← service.snapshot project name | return .unknown
  entry.historyPage service.epoch cursor limit

private def LocalService.jobPage (service : LocalService) (project name : String)
    (job : List String) (cursor : Option HistoryCursor) (limit : Nat) : IO JobResult := do
  unless validJob job do throw (IO.userError "invalid job name")
  unless 0 < limit && limit ≤ maxHistoryPageSize do throw (IO.userError "invalid history page width")
  let some entry ← service.snapshot project name | return .unknown
  match ← entry.historyPage service.epoch cursor limit with
  | .unknown => return .unknown
  | .expired => return .expired
  | .page page =>
    let outputs := outputsFor entry.jobset.selections job
    let rows : Array JobRun := page.runs.map fun key =>
      let rowOutputs := outputsFor (entry.runSelections.getD key.id entry.jobset.selections) job
      ⟨key, rowOutputs, (entry.lookup key.id).map (·.observeJob job)⟩
    return .page ⟨job, outputs, page, rows⟩

private def LocalService.run (service : LocalService) (project name epoch : String) (id : Nat) :
    IO (Option RunDetail) := OptionT.run do
  guard (epoch == service.epoch)
  let entry ← OptionT.mk <| service.snapshot project name
  OptionT.mk <| pure <| (entry.lookup id).map fun run =>
    let sels := entry.runSelections.getD id entry.jobset.selections
    ⟨project, name, epoch, sels, run, none⟩

private def LocalService.updateRun (service : LocalService) (index id : Nat) (update : Run → Run) : BaseIO Unit :=
  service.state.atomically do
    modify fun state => { state with entries := state.entries.modify index fun entry =>
      { entry with toLocalHistory := entry.update fun run => if run.id == id then update run else run } }

private def evaluationStatus : Except IO.Error (Except Iets.RunError Unit) → EvaluationStatus
  | .ok (.ok ()) => ⟨.succeeded, none⟩
  | .ok (.error (.prelaunchRejected cause)) => ⟨.failed, some s!"Iets preparation refused: {cause}"⟩
  | .error cause | .ok (.error (.processFailed cause)) | .ok (.error (.callbackFailed cause)) =>
    ⟨.failed, some cause.toString⟩
  | .ok (.error (.commandFailed code diagnostic)) => ⟨.failed, some s!"Iets exited with code {code}: {diagnostic}"⟩
  | .ok (.error (.invalidReport line cause)) => ⟨.failed, some s!"Iets report line {line}: {cause}"⟩

/-- Project one local observation without turning a missing reply into a
worker failure. Only an observed result supplies a path and worker label. -/
public def localBuild (selection : Selection) (derivationPath : String)
    (observation : Except Failure Realized) : Build :=
  match observation with
  | .ok result =>
    { selection, derivationPath, status := .succeeded,
      outputPath := some result.path, worker := result.worker }
  | .error (.failed message) => { selection, derivationPath, status := .failed, message := some message }
  | .error (.unconfirmed message) =>
    { selection, derivationPath, status := .unconfirmed, message := some message }

/-- Only the running admission in this invocation can receive a provisional
trace. Local registration admits each configured selection at most once. -/
public def stepSnapshot (id : Nat) (selection : Selection) (drv : String)
    (rows : Option (Array Store.Realization.Activity)) (run : Run) : Run :=
  { run with builds := run.builds.map fun b =>
    if run.id == id && run.status == .running && b.status == .running &&
        b.status != .cancelled && b.selection == selection && b.derivationPath == drv then
      { b with activities := rows }
    else b }

private structure Capture where
  tools : Tools
  sink : AttemptLogs.Sink
  invocation : String
  record : IO.Ref (Option (UInt32 × Agent.NixActivities.Transcript))

private def archiveWarning : BaseIO Unit := do
  discard <| (IO.eprintln "could not retain direct jobset attempt log").toBaseIO

private def LocalService.capture (service : LocalService) : BaseIO (Option Capture) := OptionT.run do
  let (tools, sink) ← OptionT.mk <| pure service.archive
  let .ok bytes ← OptionT.lift <| (IO.getRandomBytes 32).toBaseIO
    | OptionT.lift archiveWarning
      failure
  return ⟨tools, sink, toString (Hydra.Hex.bytesToNat bytes), ← OptionT.lift <| IO.mkRef none⟩

private def Capture.dispatch (c : Capture) (progress : Option Store.Realization.Progress) :
    AdmissionDispatch :=
  c.tools.localDispatch progress
    (some (c.invocation, fun code transcript => c.record.set (transcript.map (code, ·))))

private def Capture.retain (c : Capture) (service : LocalService) (jobset : Jobset) (id : Nat)
    (admission : Admission) (result : Build) : IO Unit := discard <| OptionT.run do
  let (code, trace) ← OptionT.mk c.record.get
  let drv := admission.job.drvPath
  let selection := result.selection
  let key : LogKey := ⟨jobset.project, jobset.name, service.epoch, id, selection, some ⟨trace.ordinal, drv⟩⟩
  let detail ← OptionT.mk <| service.run key.project key.name key.epoch key.id
  guard (admission.source.id == id && selection.name == admission.selection.name &&
    selection.output == admission.selection.output && result.derivationPath == drv &&
    (result.activities.bind (·[trace.ordinal]?)).any (·.closed) && key.resolve detail == some drv)
  let text ← OptionT.mk <| pure <|
    trace.read? ⟨c.invocation, drv, selection.output⟩ trace.activityId trace.ordinal
  let binding : LogBinding := ⟨key, drv, ⟨c.sink.authority, c.invocation, toString trace.activityId⟩⟩
  OptionT.lift <| c.sink.append binding code result.status text
  OptionT.lift <| service.parity.atomically do
    modify fun st => st.recordAttempt key.project key.name key.epoch key.id selection binding.identity

private def LocalService.realize (service : LocalService) (index id : Nat) (jobset : Jobset) (selection : Selection)
    (admission : Admission) : IO Unit := do
  let derivationPath := admission.job.drvPath
  let began ← Stamp.now
  service.updateRun index id fun run =>
    { run with builds := run.builds.push { selection, status := .running, derivationPath, timing := began.start } }
  let activities ← IO.mkRef none
  let capture ← service.capture
  let publish : Store.Realization.Progress := fun rows =>
    service.updateRun index id (stepSnapshot id selection derivationPath rows)
  let runtime := match capture, service.progress with
    | some c, progress => { service.runtime with dispatch := c.dispatch (progress.map fun _ => publish) }
    | none, some dispatch => { service.runtime with dispatch := dispatch publish }
    | none, none => service.runtime
  let observation ← runtime.observeBundleFrom none admission
    (some fun rows => activities.set (some rows))
  let ended ← Stamp.now
  let observed := localBuild selection derivationPath (observation.map ObservedRealization.result)
  let declaredInputs := if service.runtime.retainInputs then
    observation.toOption.bind fun r => r.inputs jobset.project jobset.name service.epoch
    else none
  if let .ok r := observation then
    let d := r.bundle.declaration
    let expand := expandStorePath r.bundle.storeDir
    let direct : Array DependencyEdge :=
      (d.inputSources.map fun base =>
        ⟨r.bundle.derivationPath, expand base, .directBuild, #[]⟩) ++
      (d.inputDerivations.map fun (base, reqs) =>
        ⟨r.bundle.derivationPath, expand base, .directBuild, reqs.outputs⟩)
    let dynamic : Array DependencyEdge := d.inputDerivations.filterMap fun (base, reqs) =>
      if reqs.dynamicOutputs.isEmpty then none
      else some ⟨r.bundle.derivationPath, expand base, .dynamicBuild, reqs.dynamicOutputs.map (·.1)⟩
    service.parity.atomically do
      modify fun st => st.recordEdges r.bundle.derivationPath ⟨some r.result.path, direct, dynamic⟩
  let result := { observed with declaredInputs, activities := ← activities.get, timing := began.finish ended }
  service.updateRun index id fun run => { run with builds := run.builds.map fun build =>
    if build.selection == selection then
      if build.status == .cancelled then build else result
    else build }
  if let some c := capture then
    if let .error _ ← (c.retain service jobset id admission result).toBaseIO then archiveWarning

private def LocalService.evaluate (service : LocalService) (index : Nat) (jobset : Jobset) (run : Run) : IO Unit := do
  let source : Invocation := ⟨run.id, jobset.source, jobset.arguments⟩
  let tasks ← Std.Mutex.new (#[] : Array (Task (Except IO.Error Unit)))
  let backend := service.runtime.evaluate source
  let began ← Stamp.now
  service.updateRun index run.id fun run => { run with evaluationTiming := began.start }
  let result ← Controller.runWith (Admission := Unit) (Output := Unit) backend source
    (fun _ _ => none) (fun _ => pure ()) fun event => do
      -- The controller invokes this callback only for the first accepted report for the name.
      let (name, answer) := backend.interpret event
      let reportedOutputs : Array String := match answer with
        | .ok job => job.outputs.map (·.1)
        | .error _ => #[]
      service.parity.atomically do
        modify fun st => st.recordEvaluated jobset.project jobset.name name reportedOutputs
      let selections := jobset.selections.filter (·.name == name)
      unless selections.isEmpty do
        let initial := Ingestion.ReportTable.initial (Terminal := Unit) source
        let (_, accepted) := initial.offer name answer
        for selection in selections do
          if let some admission := Scheduler.admit ⟨selection.name, selection.output⟩ accepted then
            let taskKey := (toJson (run.id, selection.name, selection.output)).compress
            let doneRef ← IO.mkRef false
            let task ← IO.asTask (prio := .dedicated) do
              try
                service.realize index run.id jobset selection admission
              finally
                doneRef.set true
                service.buildTasks.atomically do modify (·.erase taskKey)
            service.buildTasks.atomically do
              unless ← doneRef.get do
                modify (·.insert taskKey task)
            tasks.atomically do modify (·.push task)
  let ended ← Stamp.now
  service.updateRun index run.id fun run =>
    { run with evaluation := evaluationStatus result.evaluation, evaluationTiming := began.finish ended }
  let mut failure := none
  for task in ← tasks.atomically get do
    if let .error cause ← IO.wait task then
      failure := failure.or (some cause)
  if let some cause := failure then throw cause

/-- After joining the local tasks, a conclusive failure of any requirement
defeats the run. Otherwise all observations must have succeeded to claim success. -/
public def localStatus (discoveryFailed : Bool) (builds : Array Build) : Status :=
  if discoveryFailed || builds.any (·.status == .failed) then .failed
  else if builds.all (·.status == .succeeded) then .succeeded
  else .unconfirmed

private def LocalService.execute (service : LocalService) (index : Nat) (jobset : Jobset) (run : Run)
    (began : Stamp) : IO Unit := do
  let evaluated ← (service.evaluate index jobset run).toBaseIO
  let ended ← Stamp.now
  service.state.atomically do
    modify fun state => { state with entries := state.entries.modify index fun entry =>
      let history := entry.update fun observed =>
        let missing := !(exactSelections jobset.selections observed.builds)
        let discoveryFailed := !evaluated.isOk || missing || observed.evaluation.status != .succeeded
        let message := match evaluated with
          | .error cause => some cause.toString
          | .ok () => if missing then some "Some selected outputs have no accepted admission" else none
        let status := localStatus discoveryFailed observed.builds
        let evaluation : EvaluationStatus :=
          if observed.evaluation.status == .running then ⟨.failed, message⟩ else observed.evaluation
        { observed with status, evaluation, message, timing := began.finish ended }
      { entry with toLocalHistory := history, task := none } }

private def LocalService.trigger (service : LocalService) (project name : String) (force : Bool) : IO TriggerResult := do
  let paused ← service.parity.atomically do return (← get).evaluationsPaused
  service.state.atomically do
    let state ← get
    let some index := state.findActiveIdx? project name
      | return .unknown
    if paused && !force then return .disabled
    let some entry := state.entries[index]? | return .unknown
    if let some result := entry.reply entry.jobset.enabled force then return result
    let began ← Stamp.now
    let run : Run := { id := state.owners.size + 1, source := entry.jobset.source, timing := began.start }
    let task ← IO.asTask (prio := .dedicated) (service.execute index entry.jobset run began)
    let updated : Entry := {
      entry with
      toLocalHistory := entry.start run
      task := some task
      runSelections := entry.runSelections.insert run.id entry.jobset.selections }
    let entries := state.entries.setIfInBounds index updated
    modify fun current => { entries, owners := current.owners.push index }
    return .accepted run.id false

/-- A trusted reader for the local realization store, keyed by derivation. -/
public abbrev LogReader := String → IO (Option Store.Realization.Log)

private def LocalService.log (service : LocalService) (reader : LogReader) (key : LogKey) :
    IO (Option LogObservation) := OptionT.run do
  let detail ← OptionT.mk <| service.run key.project key.name key.epoch key.id
  -- Only retained activities may select a dependency log.
  guard !(key.step.isSome && detail.run.builds.any (fun b =>
    b.selection == key.selection && b.status == .running))
  let path ← OptionT.mk <| pure <| key.resolve detail
  let result ← OptionT.mk <| reader path
  return ⟨⟨key, path, result.text, result.truncated, "local-store"⟩, .derivation⟩

private def Config.logReader (config : Config) : IO (Option LogReader) := OptionT.run do
  guard config.localBuildLogs
  if config.workers.isSome then
    OptionT.lift <| throw (IO.userError "localBuildLogs requires local realization without a worker pool")
  let tools := config.tools
  OptionT.lift <| Store.Nix.openLogReader tools.nixStore tools.store tools.storeDir

private def LocalService.upsertJobsetEntry (service : LocalService) (cfg : JobsetConfig) :
    IO (Except String Unit) := do
  let jobset : Jobset := {
    project := cfg.project, name := cfg.name, enabled := cfg.enabled
    source := cfg.source, evaluationArgs := cfg.evaluationArgs, selections := cfg.selections }
  let valid ← (validateJobsets #[jobset]).toBaseIO
  if let .error err := valid then return .error err.toString
  service.state.atomically do
    let st ← get
    -- Match only non-deleted entries so tombstoned slots keep their historical runs isolated.
    match st.findActiveIdx? cfg.project cfg.name with
    | some idx =>
      let some entry := st.entries[idx]? | return .error "jobset entry missing"
      if entry.latest.any (·.status == .running) then
        return .error "jobset has an active run"
      set { st with entries := st.entries.setIfInBounds idx { entry with jobset } }
      return .ok ()
    | none =>
      set { st with entries := st.entries.push { jobset } }
      return .ok ()

private def State.insertClonedJobset (st : State) (jobset : Jobset) :
    Except String (Unit × State) := do
  if (st.findActiveIdx? jobset.project jobset.name).isSome then
    throw "target jobset already exists"
  return ((), { st with entries := st.entries.push { jobset } })

private def State.deleteJobset (st : State) (key : String × String) :
    Except String (Unit × State) := do
  let (project, name) := key
  let some idx := st.findActiveIdx? project name | throw "jobset not found"
  let some entry := st.entries[idx]? | throw "jobset not found"
  if entry.latest.any (·.status == .running) then
    throw "jobset has an active run"
  -- Never shift `state.entries`, preserving `state.owners` indices for catalog traversal.
  return ((), { st with entries := st.entries.setIfInBounds idx { entry with deleted := true } })

private def State.deleteProject (st : State) (project : String) :
    Except String (Nat × State) := do
  for entry in st.entries do
    if !entry.deleted && entry.jobset.project == project && entry.latest.any (·.status == .running) then
      throw s!"jobset {project}/{entry.jobset.name} has an active run"
  let mut removed := 0
  let mut nextEntries := #[]
  for entry in st.entries do
    if !entry.deleted && entry.jobset.project == project then
      removed := removed + 1
      nextEntries := nextEntries.push { entry with deleted := true }
    else
      nextEntries := nextEntries.push entry
  return (removed, { st with entries := nextEntries })

private def LocalService.cloneJobsetEntry (service : LocalService) (req : JobsetCloneRequest) :
    IO (Except String Unit) := do
  let cloned : Option Jobset ← service.state.atomically do
    let st ← get
    let some src := st.findActive? req.project req.sourceName
      | return none
    return some { src.jobset with name := req.targetName }
  let some jobset := cloned | return .error "source jobset not found"
  let valid ← (validateJobsets #[jobset]).toBaseIO
  if let .error err := valid then return .error err.toString
  (Hydra.mutexRunPureStepEIO id State.insertClonedJobset service.state jobset).toBaseIO

private def LocalService.deleteJobsetEntry (service : LocalService) (project name : String) :
    IO (Except String Unit) :=
  (Hydra.mutexRunPureStepEIO id State.deleteJobset service.state (project, name)).toBaseIO

private def LocalService.deleteProjectEntries (service : LocalService) (project : String) :
    IO (Except String Nat) :=
  (Hydra.mutexRunPureStepEIO id State.deleteProject service.state project).toBaseIO

private def LocalService.clearNonCurrentEntries (service : LocalService) : IO Nat :=
  service.state.atomically do
    let st ← get
    let mut cleared := 0
    let mut nextEntries := #[]
    for entry in st.entries do
      let mut nextPrev := entry.previous
      for (id, run) in entry.previous.toArray do
        let mut changed := false
        let mut builds := #[]
        for b in run.builds do
          if b.status == .pending then
            changed := true
            cleared := cleared + 1
            builds := builds.push { b with status := .cancelled }
          else
            builds := builds.push b
        if changed then
          nextPrev := nextPrev.insert id { run with builds }
      nextEntries := nextEntries.push { entry with previous := nextPrev }
    set { st with entries := nextEntries }
    return cleared

private def LocalService.cancelBuildEntry (service : LocalService)
    (project name epoch : String) (runId : Nat) (sel : Selection) : IO Bool := do
  if epoch != service.epoch then return false
  let taskKey := (toJson (runId, sel.name, sel.output)).compress
  let maybeTask ← service.buildTasks.atomically do
    let map ← get
    set (map.erase taskKey)
    return map[taskKey]?
  if let some task := maybeTask then
    IO.cancel task
  service.state.atomically do
    let st ← get
    let some idx := st.findActiveIdx? project name
      | return false
    let some entry := st.entries[idx]? | return false
    let some run := entry.latest | return false
    if run.id != runId then return false
    let mut updated := false
    let mut builds := #[]
    for b in run.builds do
      if b.selection == sel && (b.status == .pending || b.status == .running) then
        updated := true
        builds := builds.push { b with status := .cancelled }
      else
        builds := builds.push b
    if updated then
      set { st with entries := st.entries.setIfInBounds idx { entry with latest := some { run with builds } } }
    return updated

/-- Query real NAR metadata for a store path realized by this service via `nix path-info --json`. -/
public def Tools.narInfoReader (tools : Tools) (realizedPath : String) :
    IO (Option NarInfoObservation) := do
  let some hash := storePathHash? tools.storeDir.toString realizedPath | return none
  let .ok out ← (IO.Process.output {
    cmd := tools.nix.toString
    args := #["--extra-experimental-features", "nix-command", "path-info", "--json",
      "--store", tools.store, realizedPath] }).toBaseIO
    | return none
  unless out.exitCode == 0 do return none
  let .ok json := Json.parse out.stdout | return none
  let entry? : Option Json := match json with
    | .arr arr => arr[0]?
    | .obj map => map.get? realizedPath
    | _ => none
  let some entry := entry? | return none
  let some narHash := (entry.getObjValAs? String "narHash").toOption | return none
  let some narSize := (entry.getObjValAs? Nat "narSize").toOption | return none
  let prefixDir := let s := tools.storeDir.toString; if s.endsWith "/" then s else s ++ "/"
  let stripPrefix (p : String) : String :=
    if p.startsWith prefixDir then (p.drop prefixDir.length).toString else p
  let refs := ((entry.getObjValAs? (Array String) "references").toOption.getD #[]).map stripPrefix
  let deriver := (entry.getObjValAs? String "deriver").toOption.map stripPrefix
  return some {
    storeHash := hash
    storePath := realizedPath
    narHash
    narSize
    compression := "none"
    references := refs
    deriver }

private def openLocal (jobsets : Array Jobset) (runtime : Runtime)
    (logReader : Option LogReader) (progress : Option ProgressDispatch)
    (archive : Option (Tools × AttemptLogs.Sink)) (storeDir : String := "/nix/store")
    (narInfoReader : Option (String → IO (Option NarInfoObservation)) := none) : IO Service := do
  validateJobsets jobsets
  let entries := jobsets.map (fun jobset : Jobset => ({ jobset } : Entry))
  let epoch ← freshEpoch false
  let parity ← Std.Mutex.new (ParityStore.init jobsets storeDir)
  let buildTasks ← Std.Mutex.new ({} : Std.HashMap String (Task (Except IO.Error Unit)))
  let service : LocalService := ⟨runtime, ← Std.Mutex.new { entries }, epoch, progress, archive, parity, buildTasks⟩
  let operations : IO Operations := do
    return { mode := .local, topology := runtime.topology,
             machines := ← runtime.machines, jobsets := ← service.list }
  let hooks : ParityHooks := {
    list := service.list
    read := service.read
    history := service.history
    run := service.run
    operations
    trigger := fun p n f => service.trigger p n f
    upsertJobsetEntry := service.upsertJobsetEntry
    cloneJobsetEntry := service.cloneJobsetEntry
    deleteJobsetEntry := service.deleteJobsetEntry
    deleteProjectEntries := service.deleteProjectEntries
    clearNonCurrentEntries := service.clearNonCurrentEntries
    cancelBuildEntry := service.cancelBuildEntry
    narInfoReader
  }
  return ⟨service.list, service.read, (fun project name force _ => service.trigger project name force),
    service.history, service.run, service.historyPage, operations,
    service.steps, service.jobPage, logReader.map service.log, service.catalog, none,
    (fun _ _ _ _ => pure none),
    handleParityQuery parity hooks, handleParityControl parity hooks⟩

/-- Open a process-local service with caller-supplied evaluation and realization.
Accepted triggers share the active invocation while it is running. The next
permitted trigger after observation ends creates a new invocation, even with
the same token and an unconfirmed result. Earlier work can outlive its observation.
When given, the progress dispatcher handles local admissions in place of
the ordinary runtime dispatcher. It must publish snapshots in receipt order.
Forcing a trigger bypasses the enabled policy. -/
public def openWith (jobsets : Array Jobset) (runtime : Runtime)
    (logReader : Option LogReader := none) (progress : Option ProgressDispatch := none)
    (storeDir : String := "/nix/store")
    (narInfoReader : Option (String → IO (Option NarInfoObservation)) := none) : IO Service := do
  openLocal jobsets runtime logReader progress none storeDir narInfoReader

/-- Record only commands launched here by the direct local adapter. -/
public def withAttemptLogs (config : Config) (sink : AttemptLogs.Sink) (use : Service → IO α) : IO α := do
  unless config.workers.isNone && (config.tools.store == "local" || config.tools.store == "daemon") do
    throw (IO.userError "attempt logs require direct realization in a local or daemon store")
  Iets.withProcesses fun processes => do
    use (← openLocal config.jobsets (← config.runtime (some processes)) (← config.logReader)
      config.progressDispatch (some (config.tools, sink)) config.tools.storeDir.toString
      (some (Tools.narInfoReader config.tools)))

/-- Check the static operator configuration and use the configured Iets and Nix tools. -/
public def openService (config : Config) : IO Service := do
  openWith config.jobsets (← config.runtime) (← config.logReader) config.progressDispatch
    config.tools.storeDir.toString (some (Tools.narInfoReader config.tools))

/-- Open the local gateway for one service lifetime and close its Iets launches on exit. -/
public def withLocalService (config : Config) (use : Service → IO α)
    (planner : Option Planner := none) : IO α :=
  Iets.withProcesses fun processes => do
    use (← openWith config.jobsets (← config.runtime (some processes) planner) (← config.logReader)
      config.progressDispatch config.tools.storeDir.toString (some (Tools.narInfoReader config.tools)))

end Hydra.Web.Jobsets
