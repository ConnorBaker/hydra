module

public import HydraJobsetApi.AttemptLogs
public import HydraNix.Direct
public import HydraDirect.Controller
public import HydraDirect.JobsetDispatch
public import HydraWebLocal.Jobsets.Definition
public import HydraWebLocal.Jobsets.Inventory
public import HydraWebLocal.Jobsets.LocalHistory
public import HydraWebLocal.Jobsets.OutputPath
public import HydraPlacementRpcConfig.RemotePlanner
import HydraNix.Nix.Log
import HydraWebLocal.Jobsets.Timing
import Std.Sync.Mutex
import all Init.System.IO
import all Init.System.ST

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
  fromJson? json := do
    let fields ← json.getObj?
    return {
      tools := ← json.getObjValAs? Tools "tools"
      jobsets := ← json.getObjValAs? (Array Jobset) "jobsets"
      localBuildProgress := (← (fields.get? "localBuildProgress").mapM fromJson?).getD false
      localBuildInputs := (← (fields.get? "localBuildInputs").mapM fromJson?).getD false
      localBuildLogs := (← (fields.get? "localBuildLogs").mapM fromJson?).getD false
      workers := ← (fields.get? "workers").mapM fromJson?
      realizationPlanner := (← (fields.get? "realizationPlanner").mapM
        (fromJson? (α := Option Scheduler.RemotePlanner))).join }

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
      sources := d.inputSources.map fun (base : String) => (r.bundle.storeDir / base).toString
      derivations := d.inputDerivations.map fun (base, requirements) =>
        ⟨(r.bundle.storeDir / base).toString, requirements.outputs⟩ }
  else none

/-- Successful projection preserves every source and requested output in
this document, at the exact admitted derivation and invocation. -/
public theorem ObservedRealization.inputs_exact {a : Admission} (r : ObservedRealization a)
    {project name epoch : String} {inputs : DeclaredInputs}
    (found : r.inputs project name epoch = some inputs) :
    inputs.key = ⟨project, name, epoch, a.source.id, ⟨a.selection.name, a.selection.output⟩⟩ ∧
    inputs.derivationPath = a.job.drvPath ∧ r.bundle.output? a.selection.output = some inputs.outputPath ∧
    r.bundle.declaration.inputDerivations.all (fun row => row.2.dynamicOutputs.isEmpty) ∧
    inputs.sources = r.bundle.declaration.inputSources.map
      (fun (base : String) => (r.bundle.storeDir / base).toString) ∧
    inputs.derivations = r.bundle.declaration.inputDerivations.map (fun (base, requirements) =>
      ⟨(r.bundle.storeDir / base).toString, requirements.outputs⟩) := by
  unfold ObservedRealization.inputs at found
  dsimp only at found
  split at found
  · rename_i flat
    cases found
    exact ⟨rfl, r.derivation, r.selected, flat, rfl, rfl⟩
  · cases found

/-- In particular the original first-match lookup agrees with the path. -/
public theorem ObservedRealization.reported {admission : Admission} (r : ObservedRealization admission) :
    ((admission.job.outputs.find? (·.1 == admission.selection.output)).bind Prod.snd).all
      (· == r.result.path) = true := by
  obtain ⟨expected, unique, valid⟩ := (OutputPath.agrees_iff ..).mp r.declared
  have first := congrArg List.head? unique
  rw [List.head?_map, Array.toList_filter, List.head?_filter, Array.find?_toList] at first
  cases found : admission.job.outputs.find? (·.1 == admission.selection.output) <;>
    simp [found] at first
  subst expected
  simpa [Option.all_eq_true] using valid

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

/-- A successful direct observation comes from a successful call for this
admission. Its selected path has one matching evaluator entry and belongs
to that call's partial interpretation. The origin selects the dispatcher. -/
public theorem Runtime.observeBundleFrom_sound {runtime : Runtime} {store : Option String}
    {observer : Option Store.Realization.Observer} {admission : Admission} {r : ObservedRealization admission}
    {s t : ST.Internal.Void IO.RealWorld}
    (seen : runtime.observeBundleFrom store admission observer s = ⟨.ok r, t⟩) :
    (match store with
    | none => runtime.dispatch observer admission s = .ok (.ok r.bundle) t
    | some origin => ∃ dispatch, runtime.dispatchFrom = some dispatch ∧
        dispatch origin observer admission s = .ok (.ok r.bundle) t) ∧
    r.result.worker = runtime.workerName r.bundle ∧
    r.bundle.interpretation.output admission.job.drvPath admission.selection.output = some r.result.path ∧
    OutputPath.agrees admission.job.outputs admission.selection.output r.result.path = true := by
  have step (call : IO (Except Failure Hydra.Store.Realization.Bundle))
      (ok : (do
        let observed ← call.toBaseIO
        return match observed with
          | .error cause => .error (.unconfirmed cause.toString)
          | .ok outcome => outcome >>= runtime.checkRealization admission : BaseIO (Except Failure (ObservedRealization admission))) s = ⟨.ok r, t⟩) :
      call s = .ok (.ok r.bundle) t ∧ r.result.worker = runtime.workerName r.bundle := by
    change ST.Out.mk (σ := IO.RealWorld) (match (call.toBaseIO s).val with
      | .error cause => Except.error (Failure.unconfirmed cause.toString)
      | .ok outcome => outcome >>= runtime.checkRealization admission) (call.toBaseIO s).state = _ at ok
    unfold EIO.toBaseIO at ok
    cases h : call s with
    | error => rw [h] at ok; cases ok
    | ok value u =>
      rw [h] at ok
      cases value with
      | error => cases ok
      | ok bundle =>
        change ST.Out.mk (σ := IO.RealWorld) (runtime.checkRealization admission bundle) u = _ at ok
        unfold Runtime.checkRealization at ok
        split at ok
        · dsimp only at ok
          split at ok
          · cases ok
          · split at ok <;> cases ok
            exact ⟨rfl, rfl⟩
        · cases ok
  have path := (r.bundle.interpretation_output_iff ..).mpr ⟨r.derivation.symm, r.selected⟩
  cases store with
  | none =>
    obtain ⟨called, worker⟩ := step (runtime.dispatch observer admission) seen
    exact ⟨called, worker, path, r.declared⟩
  | some origin =>
    cases h : runtime.dispatchFrom with
    | none => simp only [observeBundleFrom, h] at seen; cases seen
    | some dispatch =>
      simp only [observeBundleFrom, h] at seen
      obtain ⟨called, worker⟩ := step (dispatch origin observer admission) seen
      exact ⟨⟨dispatch, rfl, called⟩, worker, path, r.declared⟩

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

private structure State where
  entries : Array Entry
  /-- Entry index at invocation ID minus one. Histories own the observations. -/
  owners : Array Nat := #[]

/-- The caller-facing jobset operations supplied by the local implementation. -/
public abbrev Service := Hydra.Jobset.Service

private structure LocalService where
  runtime : Runtime
  state : Std.Mutex State
  epoch : String
  progress : Option ProgressDispatch
  archive : Option (Tools × AttemptLogs.Sink)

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

private def LocalService.list (service : LocalService) : IO (Array Summary) := do
  let entries ← service.state.atomically do return (← get).entries
  return entries.map fun entry =>
    ⟨entry.jobset.project, entry.jobset.name, entry.jobset.enabled,
      entry.summary service.epoch⟩

private def LocalService.steps (service : LocalService) : IO (Array StepSummary) := do
  let entries ← service.state.atomically do return (← get).entries
  return entries.map fun entry => StepSummary.ofLatest entry.jobset.project entry.jobset.name
    entry.jobset.enabled service.epoch entry.latest

/-- Number of IDs visible below an optional exclusive bound in the direct
service's dense, append-only index. Position zero owns ID one. -/
public def catalogUpper (owners : Array Nat) (before : Option Nat) : Nat :=
  before.elim owners.size fun id => min owners.size (id - 1)

/-- After a non-final page, appending any number of registrations preserves
the remaining interval and the owner of each ID in it. Statuses may change. -/
public theorem catalog_continue (owners later : Array Nat) (before : Option Nat) (limit : Nat)
    (positive : 0 < limit) (more : limit < catalogUpper owners before) :
    let high := catalogUpper owners before
    0 < high - limit ∧ high - limit < high ∧
    catalogUpper (owners ++ later) (some (high - limit + 1)) = high - limit ∧
      ∀ id, 0 < id → id ≤ high - limit → (owners ++ later)[id - 1]? = owners[id - 1]? := by
  have bounded : catalogUpper owners before ≤ owners.size := by
    cases before <;> simp [catalogUpper]
    omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · change min _ (_ + 1 - 1) = _
    rw [Nat.add_sub_cancel, Array.size_append, Nat.min_eq_right (by omega)]
  · intro id pos mem
    apply Array.getElem?_append_left
    omega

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

private def LocalService.read (service : LocalService) (project name : String) : IO (Option Detail) :=
  service.state.atomically do
    let entry ← pure ((← get).entries.find? (fun entry => entry.jobset.project == project && entry.jobset.name == name))
    return entry.map fun entry =>
      ⟨entry.jobset.project, entry.jobset.name, entry.jobset.enabled, entry.jobset.source,
        entry.jobset.selections, entry.latest, entry.latest.map fun _ => service.epoch⟩

private def LocalService.history (service : LocalService) (project name : String) :
    IO (Option History) := do
  let some entry ← service.state.atomically do
      return (← get).entries.find? (fun e => (e.jobset.project, e.jobset.name) == (project, name))
    | return none
  let handle := fun (run : Run) => (⟨some service.epoch, run.id⟩ : RunHandle)
  let runs := entry.previous.toArray.map fun (_, run) => handle run
  return some ⟨project, name, entry.latest.elim runs fun last => runs.push (handle last)⟩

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

private def LocalService.snapshot (service : LocalService) (project name : String) : IO (Option Entry) :=
  service.state.atomically do
    return (← get).entries.find? (fun e => (e.jobset.project, e.jobset.name) == (project, name))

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
      ⟨key, outputs, (entry.lookup key.id).map (·.observeJob job)⟩
    return .page ⟨job, outputs, page, rows⟩

private def LocalService.run (service : LocalService) (project name epoch : String) (id : Nat) :
    IO (Option RunDetail) := do
  unless epoch == service.epoch do return none
  let some entry ← service.snapshot project name | return none
  return (entry.lookup id).map fun run => ⟨project, name, epoch, entry.jobset.selections, run, none⟩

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

/-- Even identical diagnostics preserve the distinction between a rejection
or terminal failure and a missing outcome. -/
public theorem localBuild_unconfirmed_iff (selection derivationPath observation) :
    (localBuild selection derivationPath observation).status = .unconfirmed ↔
      ∃ message, observation = .error (.unconfirmed message) := by
  cases observation with
  | ok => simp [localBuild]
  | error failure => cases failure <;> simp [localBuild]

/-- Only the running admission in this invocation can receive a provisional
trace. Local registration admits each configured selection at most once. -/
public def stepSnapshot (id : Nat) (selection : Selection) (drv : String)
    (rows : Option (Array Store.Realization.Activity)) (run : Run) : Run :=
  { run with builds := run.builds.map fun b =>
    if run.id == id && run.status == .running && b.status == .running &&
        b.selection == selection && b.derivationPath == drv then
      { b with activities := rows }
    else b }

/-- At every position the update preserves the build, except for the
activities of the addressed running selection in the running invocation. -/
public theorem stepSnapshot_at (id selection drv rows run) (i : Nat) :
    (stepSnapshot id selection drv rows run).builds[i]? = run.builds[i]?.map fun b =>
      if run.id == id && run.status == .running && b.status == .running &&
          b.selection == selection && b.derivationPath == drv then
        { b with activities := rows }
      else b := by
  simp only [stepSnapshot, Array.getElem?_map]

private structure Capture where
  tools : Tools
  sink : AttemptLogs.Sink
  invocation : String
  record : IO.Ref (Option (UInt32 × Agent.NixActivities.Transcript))

private def archiveWarning : BaseIO Unit := do
  discard <| (IO.eprintln "could not retain direct jobset attempt log").toBaseIO

private def LocalService.capture (service : LocalService) : BaseIO (Option Capture) := do
  let some (tools, sink) := service.archive | return none
  let .ok bytes ← (IO.getRandomBytes 32).toBaseIO | archiveWarning; return none
  let n := bytes.foldl (init := 0) fun n byte => n * 256 + byte.toNat
  return some ⟨tools, sink, toString n, ← IO.mkRef none⟩

private def Capture.dispatch (c : Capture) (progress : Option Store.Realization.Progress) :
    AdmissionDispatch :=
  c.tools.localDispatch progress
    (some (c.invocation, fun code transcript => c.record.set (transcript.map (code, ·))))

private def Capture.retain (c : Capture) (service : LocalService) (jobset : Jobset) (id : Nat)
    (admission : Admission) (result : Build) : IO Unit := do
  let some (code, trace) ← c.record.get | return
  let drv := admission.job.drvPath
  let selection := result.selection
  let key : LogKey := ⟨jobset.project, jobset.name, service.epoch, id, selection, some ⟨trace.ordinal, drv⟩⟩
  let some detail ← service.run key.project key.name key.epoch key.id | return
  unless admission.source.id == id && selection.name == admission.selection.name &&
      selection.output == admission.selection.output && result.derivationPath == drv &&
      (result.activities.bind (·[trace.ordinal]?)).any (·.closed) && key.resolve detail == some drv do return
  let some text := trace.read? ⟨c.invocation, drv, selection.output⟩ trace.activityId trace.ordinal | return
  let binding : LogBinding := ⟨key, drv, ⟨c.sink.authority, c.invocation, toString trace.activityId⟩⟩
  c.sink.append binding code result.status text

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
  let result := { observed with declaredInputs, activities := ← activities.get, timing := began.finish ended }
  service.updateRun index id fun run => { run with builds := run.builds.map fun build =>
    if build.selection == selection then result else build }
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
      let selections := jobset.selections.filter (·.name == name)
      unless selections.isEmpty do
        let initial := Ingestion.ReportTable.initial (Terminal := Unit) source
        let (_, accepted) := initial.offer name answer
        for selection in selections do
          if let some admission := Scheduler.admit ⟨selection.name, selection.output⟩ accepted then
            let task ← IO.asTask (prio := .dedicated) (service.realize index run.id jobset selection admission)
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

/-- An uncertain build leaves a run unconfirmed unless an independent
failure already rules out success. -/
public theorem localStatus_of_unconfirmed (discoveryFailed : Bool) (builds : Array Build)
    (uncertain : ∃ build ∈ builds, build.status = .unconfirmed) :
    localStatus discoveryFailed builds =
      if discoveryFailed || builds.any (·.status == .failed) then .failed else .unconfirmed := by
  obtain ⟨build, member, status⟩ := uncertain
  have h : ¬ builds.all (·.status == .succeeded) := by
    intro all
    obtain ⟨i, bound, rfl⟩ := Array.getElem_of_mem member
    have success := Array.all_eq_true.mp all i bound
    simp [status] at success
  simp [localStatus, h]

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

private def LocalService.trigger (service : LocalService) (project name : String) (force : Bool) : IO TriggerResult :=
  service.state.atomically do
    let state ← get
    let some index := state.entries.findIdx? (fun entry => entry.jobset.project == project && entry.jobset.name == name)
      | return .unknown
    let some entry := state.entries[index]? | return .unknown
    if let some result := entry.reply entry.jobset.enabled force then return result
    let began ← Stamp.now
    let run : Run := { id := state.owners.size + 1, source := entry.jobset.source, timing := began.start }
    let task ← IO.asTask (prio := .dedicated) (service.execute index entry.jobset run began)
    let entries := state.entries.set! index { entry with toLocalHistory := entry.start run, task := some task }
    modify fun current => { entries, owners := current.owners.push index }
    return .accepted run.id false

/-- A trusted reader for the local realization store, keyed by derivation. -/
public abbrev LogReader := String → IO (Option Store.Realization.Log)

private def LocalService.log (service : LocalService) (reader : LogReader) (key : LogKey) :
    IO (Option LogObservation) := do
  let some detail ← service.run key.project key.name key.epoch key.id | return none
  -- Only retained activities may select a dependency log.
  if key.step.isSome && detail.run.builds.any (fun b =>
      b.selection == key.selection && b.status == .running) then return none
  let some path := key.resolve detail | return none
  return (← reader path).map fun result =>
    ⟨⟨key, path, result.text, result.truncated, "local-store"⟩, .derivation⟩

private def Config.logReader (config : Config) : IO (Option LogReader) := do
  unless config.localBuildLogs do return none
  if config.workers.isSome then
    throw (IO.userError "localBuildLogs requires local realization without a worker pool")
  let tools := config.tools
  return some (← Store.Nix.openLogReader tools.nixStore tools.store tools.storeDir)

private def openLocal (jobsets : Array Jobset) (runtime : Runtime)
    (logReader : Option LogReader) (progress : Option ProgressDispatch)
    (archive : Option (Tools × AttemptLogs.Sink)) : IO Service := do
  validateJobsets jobsets
  let entries := jobsets.map (fun jobset : Jobset => ({ jobset } : Entry))
  let epoch ← freshEpoch false
  let service : LocalService := ⟨runtime, ← Std.Mutex.new { entries }, epoch, progress, archive⟩
  return ⟨service.list, service.read, (fun project name force _ => service.trigger project name force),
    service.history, service.run, service.historyPage,
    (do return { mode := .local, topology := runtime.topology,
                 machines := ← runtime.machines, jobsets := ← service.list }),
    service.steps, service.jobPage, logReader.map service.log, service.catalog, none⟩

/-- Open a process-local service with caller-supplied evaluation and realization.
Accepted triggers share the active invocation while it is running. The next
permitted trigger after observation ends creates a new invocation, even with
the same token and an unconfirmed result. Earlier work can outlive its observation.
When given, the progress dispatcher handles local admissions in place of
the ordinary runtime dispatcher. It must publish snapshots in receipt order.
Forcing a trigger bypasses the enabled policy. -/
public def openWith (jobsets : Array Jobset) (runtime : Runtime)
    (logReader : Option LogReader := none) (progress : Option ProgressDispatch := none) : IO Service := do
  openLocal jobsets runtime logReader progress none

/-- Record only commands launched here by the direct local adapter. -/
public def withAttemptLogs (config : Config) (sink : AttemptLogs.Sink) (use : Service → IO α) : IO α := do
  unless config.workers.isNone && (config.tools.store == "local" || config.tools.store == "daemon") do
    throw (IO.userError "attempt logs require direct realization in a local or daemon store")
  Iets.withProcesses fun processes => do
    use (← openLocal config.jobsets (← config.runtime (some processes)) (← config.logReader)
      config.progressDispatch (some (config.tools, sink)))

/-- Check the static operator configuration and use the configured Iets and Nix tools. -/
public def openService (config : Config) : IO Service := do
  openWith config.jobsets (← config.runtime) (← config.logReader) config.progressDispatch

/-- Open the local gateway for one service lifetime and close its Iets launches on exit. -/
public def withLocalService (config : Config) (use : Service → IO α)
    (planner : Option Planner := none) : IO α :=
  Iets.withProcesses fun processes => do
    use (← openWith config.jobsets (← config.runtime (some processes) planner) (← config.logReader) config.progressDispatch)

end Hydra.Web.Jobsets
