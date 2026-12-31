module

public import HydraJobsetApi.AttemptLogs
public import HydraJobsetApi.Service
public import HydraNix.Direct
public import HydraNixApi.Outputs
public import HydraDirect.Controller
public import HydraDirect.JobsetDispatch
public import HydraFoundation.Config.Derive
public import HydraPlacementRpc.RemotePlanner
public import HydraStoreApi.Evaluation
public import HydraWebLocal.Jobsets.Definition
public import HydraWebLocal.Parity
public import Std.Data.TreeMap
import HydraFoundation.Config
import HydraFoundation.Hex
import HydraFoundation.PureStep
import HydraNix.Nix.Log
import Std.Data.ExtTreeMap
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
  deriving Hydra.Config.ConfigFromJson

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
  jobset : JobsetConfig
  task : Option (Task (Except IO.Error Unit)) := none
  deleted : Bool := false
  /-- Snapshot of configured selections at the time each run was triggered. -/
  runSelections : Std.TreeMap Nat (Array Selection) := {}

private def Entry.hasRunning (e : Entry) : Bool := e.latest.any (·.status == .running)

-- The catalog needs only the original identity and history after retirement.
private def Entry.retire (e : Entry) : Entry :=
  { e with deleted := true, jobset := { e.jobset with inputs := #[], description := "", evaluationArgs := #[] } }

private structure State extends ParityStore where
  entries : Array Entry := #[]
  /-- Entry index at invocation ID minus one. Histories own the observations. -/
  owners : Array Nat := #[]
  /-- Live slot and its reports. A report must not copy the shared history array. -/
  active : Std.ExtTreeMap (String × String) (Nat × EvaluatedJobs) lexOrd.compare := {}
  /-- Metadata survives the last jobset. Membership is projected, never written. -/
  projects : Std.ExtTreeMap String ProjectInfo compare := {}

private def State.append (st : State) (jobset : JobsetConfig) : State :=
  let p := jobset.project
  let slot := st.entries.size
  { st with
    entries := st.entries.push { jobset }, active := st.active.insert (p, jobset.name) (slot, .ofArray #[])
    projects := st.projects.insertIfNew p { name := p, displayName := p, owner := "operator" } }

private def State.findActive? (st : State) (project name : String) : Option ((Nat × EvaluatedJobs) × Entry) := do
  let live ← st.active[(project, name)]?
  let e ← st.entries[live.1]?
  guard (!e.deleted && e.jobset.project == project && e.jobset.name == name)
  return (live, e)

/-- A local build control may join only the slot that issued that run. The
owner array is append-only, including after deletion and recreation. -/
private def State.owns (st : State) (index id : Nat) : Bool :=
  0 < id && st.owners[id - 1]? == some index

private structure LocalService where
  runtime : Runtime
  state : Std.Mutex State
  epoch : String
  progress : Option ProgressDispatch
  archive : Option (Tools × AttemptLogs.Sink)
  buildTasks : Std.Mutex (Std.ExtTreeMap String (Task (Except IO.Error Unit)) compare)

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

private def State.summaries (st : State) (latest : Entry → Option Latest := fun _ => none) : Array Summary :=
  st.entries.filterMap fun entry => do
    guard !entry.deleted
    return ⟨entry.jobset.project, entry.jobset.name, entry.jobset.enabled, latest entry⟩

private def LocalService.list (service : LocalService) : IO (Array Summary) := do
  return (← service.state.atomically get).summaries (·.summary service.epoch)

/-- Sample the provider outside the mutex. Queue entries, priorities and
pause status must all describe the same local observation afterwards. -/
private def LocalService.operations (service : LocalService) : IO (Operations × ParityStore) := do
  let machines ← service.runtime.machines
  let st ← service.state.atomically get
  let jobsets := st.summaries (·.summary service.epoch)
  return ({ mode := .local, topology := service.runtime.topology, machines, jobsets }, st.toParityStore)

private def LocalService.steps (service : LocalService) : IO (Array StepSummary) := do
  return (← service.state.atomically get).entries.filterMap fun entry => do
    guard !entry.deleted
    return StepSummary.ofLatest entry.jobset.project entry.jobset.name entry.jobset.enabled service.epoch entry.latest

/-- Number of IDs visible below an optional exclusive bound in the direct
service's dense, append-only index. Position zero owns ID one. -/
public def catalogUpper (owners : Array Nat) (before : Option Nat) : Nat :=
  before.elim owners.size fun id => min owners.size (id - 1)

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
      { selection := build.selection, work := { status := some build.status } : CatalogBuild }
    runs := runs.push {
      project := entry.jobset.project, name := entry.jobset.name,
      handle := ⟨some scope, run.id⟩, evaluation := { status := some run.evaluation.status }, builds }
  return .page (Catalog.fromPage .direct scope runs (decide (count < upper)))

private def LocalService.snapshot (service : LocalService) (project name : String) : IO (Option Entry) :=
  service.state.atomically do return ((← get).findActive? project name).map Prod.snd

private def Entry.detail (entry : Entry) (epoch : String) : Detail :=
  ⟨entry.jobset.project, entry.jobset.name, entry.jobset.enabled, entry.jobset.source,
    entry.jobset.selections, entry.latest, entry.latest.map fun _ => epoch⟩

private def LocalService.read (service : LocalService) (project name : String) : IO (Option Detail) := do
  return (← service.snapshot project name).map (·.detail service.epoch)

private def LocalService.query (service : LocalService) (src : Reads)
    (nar : Option (String → IO (Option NarInfoObservation))) (q : ParityQuery) :
    IO (QueryResult q.projection.Payload) :=
  match q with
  | .jobsetConfig p n => do
    return (← service.snapshot p n).elim .notFound fun entry => .found entry.jobset
  | .evaluatedJobs p n => do
    let some ((_, reports), e) := (← service.state.atomically get).findActive? p n | return .notFound
    return .found (reports.observe (e.detail service.epoch))
  | .projects => projects .projects
  | .project p => projects (.project p)
  | .globalQueue => do
    let (ops, st) ← service.operations
    observe { src with operations := pure ops } st .globalQueue
  | q => do observe src (← service.state.atomically do return (← get).toParityStore) q
where
  observe (reads : Reads) (st : ParityStore) (q : ParityQuery) : IO (QueryResult q.projection.Payload) :=
    defaultParityQuery reads (st.overlay reads nar fun key => service.state.atomically do
      return (← get).subscribers.getD key #[]) q
  projects (q : ParityQuery) : IO (QueryResult q.projection.Payload) := do
    let st ← service.state.atomically get
    defaultParityQuery { src with list := pure st.summaries }
      { projects := st.projects, projectOwner := "operator" } q

private def LocalService.history (service : LocalService) (project name : String) :
    IO (Option History) := OptionT.run do
  let entry ← OptionT.mk <| service.snapshot project name
  let handle := fun (run : Run) => (⟨some service.epoch, run.id⟩ : RunHandle)
  let runs := entry.previous.toArray.map fun (_, run) => handle run
  return ⟨project, name, entry.latest.elim runs fun last => runs.push (handle last)⟩

/-- Seek within one immutable snapshot, outside the mutex. The first
page fixes the last visible run even if subsequent triggers append work. -/
private def Entry.historyPage (entry : Entry) (epoch : String)
    (cursor : Option HistoryCursor) (limit : Nat) : IO (PageResult HistoryPage) := do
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
    (cursor : Option HistoryCursor) (limit : Nat) : IO (PageResult HistoryPage) := do
  unless 0 < limit && limit ≤ maxHistoryPageSize do throw (IO.userError "invalid history page width")
  let some entry ← service.snapshot project name | return .unknown
  entry.historyPage service.epoch cursor limit

private def LocalService.jobPage (service : LocalService) (project name : String)
    (job : List String) (cursor : Option HistoryCursor) (limit : Nat) : IO (PageResult JobPage) := do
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
  OptionT.lift <| service.state.atomically do
    modify fun st => { st with
      toParityStore := st.recordAttempt ⟨key.project, key.name, key.epoch, key.id, selection⟩ binding.identity }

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
    service.state.atomically do
      modify fun st => { st with
        toParityStore := st.recordEdges r.bundle.derivationPath ⟨some r.result.path, direct, dynamic⟩ }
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
  let selected := byJob jobset.selections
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
      service.state.atomically do
        modify fun st => { st with
          active := st.active.alter (jobset.project, jobset.name) fun live =>
            live.map (fun row => if row.1 == index then (index, row.2.record name reportedOutputs) else row) }
      let selections := selected.get[name]?.getD []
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

/-- Check pause and any previously observed build’s owner at registration,
not at an earlier lookup. A local restart uses the current settings of that
same slot. It does not copy a historical configuration. -/
private def LocalService.register (service : LocalService) (project name : String) (force : Bool)
    (original : Option Nat := none) : Std.AtomicT State IO TriggerResult := do
  let state ← get
  let some ((index, _), entry) := state.findActive? project name | return .unknown
  if let some id := original then
    unless state.owns index id do return .unknown
  if let some result := entry.reply (entry.jobset.enabled && !state.evaluationsPaused) force then return result
  let began ← Stamp.now
  let run : Run := { id := state.owners.size + 1, source := entry.jobset.source, timing := began.start }
  let jobset : Jobset := { entry.jobset with }
  -- Registration retains the task. Its first progress write takes this lock before backend.run.
  let task ← IO.asTask (prio := .dedicated) (service.execute index jobset run began)
  let updated : Entry := {
    entry with
    toLocalHistory := entry.start run
    task := some task
    runSelections := entry.runSelections.insert run.id entry.jobset.selections }
  modify fun st => { st with entries := st.entries.setIfInBounds index updated, owners := st.owners.push index }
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

private def LocalService.clearNonCurrentEntries (service : LocalService) : IO Nat :=
  service.state.atomically do
    let st ← get
    let (cleared, entries) := st.entries.foldl (init := (0, #[])) fun (c, acc) entry =>
      let (c, prev) := entry.previous.foldl (init := (c, entry.previous)) fun (c, m) id run =>
        let n := run.builds.countP (·.status == .pending)
        if n == 0 then (c, m)
        else (c + n, m.insert id { run with builds := run.builds.map fun b =>
          if b.status == .pending then { b with status := .cancelled } else b })
      (c, acc.push { entry with previous := prev })
    set { st with entries, clearedQueueCount := st.clearedQueueCount + cleared }
    return cleared

private def LocalService.cancelBuildEntry (service : LocalService)
    (project name epoch : String) (runId : Nat) (sel : Selection) : IO Bool := do
  if epoch != service.epoch then return false
  let taskKey := (toJson (runId, sel.name, sel.output)).compress
  if let some task ← service.buildTasks.atomically do
      let map ← get; set (map.erase taskKey); return map[taskKey]? then IO.cancel task
  service.state.atomically do
    let st ← get
    let some ((idx, _), entry) := st.findActive? project name | return false
    let some run := entry.latest | return false
    if run.id != runId then return false
    let hit (b : Build) := b.selection == sel && (b.status == .pending || b.status == .running)
    if !run.builds.any hit then return false
    let builds := run.builds.map fun b => if hit b then { b with status := .cancelled } else b
    set { st with entries := st.entries.setIfInBounds idx { entry with latest := some { run with builds } } }
    return true

private def LocalService.control (service : LocalService) (src : Reads)
    (control : ParityControl) : IO ParityControlResult := do
  unless control.valid do return .invalid "invalid parity control parameters"
  let edit (step : StateT State (Except ParityControlResult) ParityControlResult) : IO ParityControlResult := do
    match ← (service.state.atomically (Hydra.commitStep id step)).toBaseIO with
    | .error reply | .ok reply => return reply
  let withExistingBuild (key : InputKey)
      (k : String → Build → IO ParityControlResult) : IO ParityControlResult := do
    let some (_, build) ← lookupBuild src key | return .notFound
    k key.subscriberBuildKey build
  match control with
  | .upsertProject p => edit fun st => do
    return (.ok s!"project {p.name} saved" 1, { st with projects := st.projects.insert p.name { p with } })
  | .deleteProject name => edit fun st => do
    unless st.projects.contains name do throw .notFound
    let member (e : Entry) := !e.deleted && e.jobset.project == name
    if let some e := st.entries.find? fun e => member e && e.hasRunning then
      throw (.conflict s!"jobset {name}/{e.jobset.name} has an active run")
    let active := st.active.filter fun k _ => k.1 != name
    let removed := st.active.size - active.size
    return (.ok s!"project {name} deleted" (max 1 removed), { st with
      active, projects := st.projects.erase name
      entries := st.entries.map fun e => if member e then e.retire else e })
  | .updateJobset cfg => edit fun st => do
    -- `control.valid` checks the startup constraints plus the trimmed flag prefix.
    let saved := ParityControlResult.ok s!"jobset {cfg.project}/{cfg.name} saved" 1
    let some ((i, _), e) := st.findActive? cfg.project cfg.name | return (saved, st.append cfg)
    if e.hasRunning then throw (.conflict "jobset has an active run")
    return (saved, { st with entries := st.entries.setIfInBounds i { e with jobset := cfg } })
  | .cloneJobset req => edit fun st => do
    let some (_, e) := st.findActive? req.project req.sourceName | throw (.conflict "source jobset not found")
    if st.active.contains (req.project, req.targetName) then throw (.conflict "target jobset already exists")
    -- The source passed startup or edit validation. Only the already checked name changes.
    return (.ok s!"jobset {req.project}/{req.targetName} cloned from {req.sourceName}" 1,
      st.append { e.jobset with name := req.targetName })
  | .deleteJobset p n => edit fun st => do
    let some ((i, _), e) := st.findActive? p n | throw (.conflict "jobset not found")
    if e.hasRunning then throw (.conflict "jobset has an active run")
    return (.ok s!"jobset {p}/{n} deleted" 1, { st with
      active := st.active.erase (p, n), entries := st.entries.setIfInBounds i e.retire })
  | .buildControl input action =>
    let ⟨p, n, e, id, sel⟩ := input
    withExistingBuild input fun key _ => match action with
      | .cancel => do
        if ← service.cancelBuildEntry p n e id sel then
          return .ok s!"build cancelled for {p}/{n} run {id}" 1
        return .ok s!"no active build for {p}/{n} run {id}" 0
      | .reprioritize prio =>
        service.state.atomically <| modifyGet fun st =>
          (.ok s!"build priority set to {prio}" 1, { st with priorities := st.priorities.insert key prio })
      | .restart => service.state.atomically do
        match ← service.register p n false (some id) with
        | .accepted runId _ | .registered runId _ _ => return .ok s!"restart triggered as run {runId}" 1
        | .unknown => return .notFound
        | .disabled =>
          return .conflict (if (← get).evaluationsPaused then "evaluations are paused" else "jobset is disabled")
        | .identityRequired => return .conflict "trigger identity required"
        | .triggerConflict => return .conflict "trigger conflict"
        | .exhausted => return .conflict "run identities exhausted"
  | .registerSubscriber input sub owner occ =>
    withExistingBuild input fun key _ =>
      service.state.atomically <| modifyGet fun st =>
        if st.cancellingSubscribers.contains key then (.conflict "build cancellation in progress", st)
        else
          let cur := st.subscribers.getD key #[]
          match cur.find? (·.subscriberId == sub) with
          | some existing =>
            if existing.state == .active && existing.owner == owner && existing.occurrence == occ then
              (.ok s!"subscriber {sub} replayed" 0, st)
            else (.conflict s!"subscriber {sub} conflicts with existing registration", st)
          | none =>
            (.ok s!"subscriber {sub} registered" 1,
              { st with subscribers := st.subscribers.insert key (cur.push { subscriberId := sub, owner, occurrence := occ }) })
  | .withdrawSubscriberReason input sub owner =>
    withExistingBuild input fun key build => do
      let (result, shouldCancel) ← service.state.atomically <| modifyGet fun st =>
        let cur := st.subscribers.getD key #[]
        match (cur.findIdx? (·.subscriberId == sub)).bind fun idx => cur[idx]?.map (idx, ·) with
        | none => ((.notFound, false), st)
        | some (idx, existing) =>
          if existing.owner != owner then ((.conflict s!"subscriber {sub} owner mismatch", false), st)
          else if existing.state == .withdrawn then ((.ok s!"subscriber {sub} already withdrawn" 0, false), st)
          else
            let updated := cur.setIfInBounds idx { existing with state := .withdrawn }
            let doCancel := build.status == .pending && (updated.filter (·.state == .active)).isEmpty
            ((.ok s!"subscriber {sub} withdrawn" 1, doCancel), { st with
              subscribers := st.subscribers.insert key updated
              cancellingSubscribers := if doCancel then st.cancellingSubscribers.insert key else st.cancellingSubscribers })
      if shouldCancel then
        try discard <| service.cancelBuildEntry input.project input.name input.epoch input.id input.selection
        finally service.state.atomically <| modifyGet fun st => ((), { st with cancellingSubscribers := st.cancellingSubscribers.erase key })
      return result
  | .acknowledgeSubscriberDelivery input sub occ receipt =>
    withExistingBuild input fun key _ =>
      service.state.atomically <| modifyGet fun st =>
        let cur := st.subscribers.getD key #[]
        match (cur.findIdx? (·.subscriberId == sub)).bind fun idx => cur[idx]?.map (idx, ·) with
        | none => (.notFound, st)
        | some (idx, existing) =>
          if existing.occurrence != occ then (.conflict s!"subscriber {sub} occurrence mismatch", st)
          else match existing.acknowledgedReceipt with
            | some saved =>
              (if saved == receipt then .ok s!"subscriber {sub} delivery replayed" 0
               else .conflict s!"subscriber {sub} delivery receipt conflict", st)
            | none =>
              let updated := cur.setIfInBounds idx { existing with acknowledgedReceipt := some receipt }
              (.ok s!"subscriber {sub} delivery acknowledged" 1,
                { st with subscribers := st.subscribers.insert key updated })
  | .upsertAccount acc =>
    service.state.atomically <| modifyGet fun st =>
      (.ok s!"account {acc.username} saved" 1, { st with accounts := st.accounts.insert acc.username acc })
  | .deleteAccount username =>
    service.state.atomically <| modifyGet fun st =>
      if st.accounts.contains username then
        (.ok s!"account {username} deleted" 1, { st with accounts := st.accounts.erase username })
      else (.notFound, st)
  | .setEvaluationsPaused paused =>
    service.state.atomically <| modifyGet fun st =>
      (.ok (if paused then "evaluations paused" else "evaluations resumed") 1,
        { st with evaluationsPaused := paused })
  | .clearNonCurrentQueue =>
    let cleared ← service.clearNonCurrentEntries
    return .ok s!"cancelled {cleared} non-current queued builds" cleared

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
  let state ← Std.Mutex.new (jobsets.foldl (init := ({ storeDir } : State)) fun st j => st.append { j with })
  let epoch ← freshEpoch false
  let buildTasks ← Std.Mutex.new ({} : Std.ExtTreeMap String (Task (Except IO.Error Unit)) compare)
  let service : LocalService := ⟨runtime, state, epoch, progress, archive, buildTasks⟩
  let base : Service := {
    list := service.list, read := service.read, history := service.history, run := service.run
    operations := Prod.fst <$> service.operations
    trigger := fun p n f _ => service.state.atomically (service.register p n f)
    historyPage := service.historyPage, steps := service.steps, jobPage := service.jobPage
    logReader := logReader.map service.log, catalog := service.catalog }
  return { base with parityQuery := service.query base.toReads narInfoReader, parityControl := service.control base.toReads }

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
