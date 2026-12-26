module

public import Init.System.IO
public import HydraJobsetApi.Service.Types.Core
public import HydraJobsetApi.Service.Types.Activity
public import HydraJobsetApi.Service.Types.Scheduled
public import HydraJobsetApi.Service.Types.Catalog
public import HydraJobsetApi.Service.Types.Parity
public import Std.Data.HashMap

/-! Restart requests, decoded gateway commands, and the jobset service interface. -/

namespace Hydra.Jobset

/-- A fresh evaluation linked to an exact retained registration. The occurrence
identity belongs to the new run. A replay resubmits this entire request. -/
public structure Restart where
  epoch : String
  runId : Nat
  force : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

/-- A stale or missing public link cannot select an invocation by number alone. -/
@[expose] public def Restart.valid (parent : Restart) : Bool :=
  !parent.epoch.trimAscii.isEmpty && 0 < parent.runId && parent.runId < UInt64.size

/-- A linked registration supplies its own stable public history key. -/
public inductive RestartResult where
  | unknown
  | disabled
  | conflict
  | exhausted
  | registered (runId : Nat) (epoch : String) (replayed : Bool)

/-- A decoded command for the configured jobset scope. -/
public inductive Command where
  /-- List configured jobsets in this scope. -/
  | list
  /-- Observe configured roles and latest queue summaries. -/
  | operations
  /-- Observe activities for the latest visible runs. -/
  | steps
  /-- Inspect retained registrations across visible jobsets. -/
  | catalog (query : CatalogQuery)
  /-- Read a provider log addressed through a retained invocation. -/
  | log (key : LogKey)
  /-- Read one named jobset's observation. -/
  | read (project name : String)
  /-- List the retained run identities for a jobset. -/
  | history (project name : String)
  /-- Traverse a bounded portion of a retained history. -/
  | historyPage (project name : String) (cursor : Option HistoryCursor) (limit : Nat)
  /-- Observe one segmented job across a bounded history page. -/
  | jobPage (project name : String) (job : List String) (cursor : Option HistoryCursor) (limit : Nat)
  /-- Read an exact invocation in one jobset history. -/
  | run (project name epoch : String) (runId : Nat)
  /-- Trigger one exact jobset with the supplied force request. -/
  | trigger (project name : String) (force : Bool) (triggerId : Option String := none)
  /-- Read-only exact lookup of a previously registered durable trigger identity.
  Optional `force` checks agreement against the stored submission force bit. -/
  | lookupTrigger (project name triggerId : String) (force : Option Bool := none)
  /-- Register independent work after observing a retained scheduled run. -/
  | restart (project name token : String) (request : Restart)
  /-- Read-only parity query covering projects, config, diagnostics, analytics,
  queue/worker health, dependencies, reproduction, results, cache, and admin. -/
  | parityQuery (query : ParityQuery)
  /-- Mutating parity control covering project/jobset CRUD, build controls, and admin. -/
  | parityControl (control : ParityControl)

/-- Callables for one configured jobset scope. The caller establishes
authorization for a trigger. I/O failure can leave its effect uncertain.
Run retention and recovery depend on the service's own guarantees. -/
public structure Service where
  /-- Observe the configured jobsets. -/
  list : IO (Array Summary)
  /-- Observe the exact project and jobset, if configured. -/
  read : String → String → IO (Option Detail)
  /-- Submit a trigger for the exact project and jobset. A durable service correlates
  retries by the supplied identity. A process-local service can coalesce active runs. -/
  trigger : (project name : String) → (force : Bool) → (triggerId : Option String := none) → IO TriggerResult
  /-- Observe one scoped list of retained invocations. -/
  history : String → String → IO (Option History) := fun _ _ => throw (IO.userError "run history unavailable")
  /-- Observe one retained invocation by its full history key. -/
  run : String → String → String → Nat → IO (Option RunDetail) := fun _ _ _ _ => throw (IO.userError "run history unavailable")

  /-- Read at most the requested number of handles from a fixed upper cut. -/
  historyPage : String → String → Option HistoryCursor → Nat → IO HistoryResult :=
    fun _ _ _ _ => throw (IO.userError "history traversal unavailable")

  /-- Read operation settings and observations available to this gateway. -/
  operations : IO Operations := throw (IO.userError "operations unavailable")
  /-- Read step observations available for the latest runs. -/
  steps : IO (Array StepSummary) := throw (IO.userError "step observations unavailable")

  /-- Project the configured and retained selections for one job. -/
  jobPage : String → String → List String → Option HistoryCursor → Nat → IO JobResult :=
    fun _ _ _ _ _ => throw (IO.userError "job history unavailable")

  /-- Optional derivation log provider scoped to this service's observations. -/
  logReader : Option (LogKey → IO (Option LogObservation)) := none

  /-- Read one page of admission history with available work observations. -/
  catalog : CatalogQuery → IO CatalogResult := fun _ => pure .unsupported

  /-- Optional scheduled restart. The caller must authorize the new trigger. -/
  restart : Option (String → String → String → Restart → IO RestartResult) := none

  /-- Optional read-only exact lookup of a previously registered durable trigger.
  Must never allocate a run or fall back to `.latest`. -/
  lookupTrigger : (project name triggerId : String) → (force : Option Bool := none) →
    IO (Option TriggerResult) := fun _ _ _ _ => pure none

  /-- Optional read-only parity query handler. Defaults to `.unsupported`. -/
  parityQuery : ParityQuery → IO ParityResponse := fun _ => pure .unsupported

  /-- Optional mutating parity control handler. Defaults to `.unsupported`. -/
  parityControl : ParityControl → IO ParityControlResult := fun _ => pure .unsupported

/-- Capability alone says nothing about whether a particular log exists. -/
public def Service.logsEnabled (service : Service) : Bool :=
  service.logReader.isSome

/-- A missing provider or absent log supplies no text. A read can also fail. -/
public def Service.log (service : Service) (key : LogKey) : IO (Option LogObservation) :=
  service.logReader.elim (pure none) (· key)

/-- Insert `name` into `project`'s jobset list, initializing the project record if absent. -/
public def ProjectInfo.insertJobset (projects : Std.HashMap String ProjectInfo)
    (project name : String) (owner : String := "") : Std.HashMap String ProjectInfo :=
  let cur := projects.getD project { name := project, displayName := project, owner }
  let js := if cur.jobsets.contains name then cur.jobsets else cur.jobsets.push name
  projects.insert project { cur with jobsets := js }

end Hydra.Jobset

namespace Hydra.Web.Jobsets

open Hydra.Jobset

/-- Read-only service observations shared by `defaultParityQuery` across local and remote gateways. -/
public structure ParityReadSource where
  list : IO (Array Summary)
  read : String → String → IO (Option Detail)
  history : String → String → IO (Option History)
  run : String → String → String → Nat → IO (Option RunDetail)
  operations : IO Operations
  catalog : CatalogQuery → IO CatalogResult := fun _ => pure .unsupported

/-- Optional stateful or backend-specific overrides layered on top of `defaultParityQuery`. -/
public structure ParityReadOverlay where
  storeDir : String := "/nix/store"
  projects? : Option (Array Summary → IO (Array ProjectInfo)) := none
  project? : Option (String → Array Summary → IO (Option ProjectInfo)) := none
  jobsetConfig? : Option (String → String → IO (Option JobsetConfig)) := none
  evaluationsPaused : IO Bool := pure false
  includeBuildPendingReasons : Bool := true
  evaluatedJobs? : Option (String → String → Detail → IO (Array EvaluatedJobRow)) := none
  aggregateConstituents? :
    Option (String → String → List String → Detail → IO (Array (Selection × Option Status))) := none
  attemptBindings : String → String → String → Nat → Selection → IO (Array LogAttempt) :=
    fun _ _ _ _ _ => pure #[]
  dependencies? : Option (RunDetail → Selection → Build → IO DependencyGraph) := none
  globalQueue? : Option (Operations → IO GlobalQueueStatus) := none
  narInfo : String → IO ParityResponse := fun _ => pure .unsupported
  adminStatus : IO ParityResponse := pure .unsupported
  runPendingReasons? : Option (String → String → String → Nat → RunDetail → IO (Array PendingReason)) := none
  subscribers? : Option (String → String → String → Nat → Selection → RunDetail → Build → IO BuildSubscribers) := none

/-- Find the build row matching `sel` within a run detail. -/
public def findBuild? (d : RunDetail) (sel : Selection) : Option Build :=
  d.run.builds.find? (·.selection == sel)

/-- Direct build dependency edges reconstructed from a build's declared inputs. -/
public def defaultDirectEdges (b : Build) : Array DependencyEdge :=
  match b.declaredInputs with
  | none => #[]
  | some di =>
    (di.sources.map fun s => ⟨b.derivationPath, s, .directBuild, #[]⟩) ++
    (di.derivations.map fun dep => ⟨b.derivationPath, dep.path, .directBuild, dep.outputs⟩)

private def buildRepro (d : RunDetail) (sel : Selection) (b : Build) : BuildReproduction :=
  let inputs := match b.declaredInputs with
    | none => #[]
    | some di => di.sources ++ di.derivations.map (·.path)
  {
    project := d.project, name := d.name, epoch := d.epoch, runId := d.run.id
    selection := sel, derivationPath := b.derivationPath
    command := s!"nix-store --realise {b.derivationPath}"
    inputs, substituters := #[]
  }

/-- Project machine snapshots into queue worker health rows. -/
public def workersOfMachines (machines : Array Machine) : Array WorkerHealth :=
  machines.map fun m => {
    name := m.name, role := m.role, alive := true
    activeBuilds := m.inUse.getD 0, slots := m.slots.getD 0 }

/-- Collect pending and running builds across jobset operation summaries into
1-indexed queue entries, optionally decorating each row with priority and pending reason. -/
public def activeJobsetQueueEntries (ops : Operations)
    (decorate : Summary → String → Nat → BuildSummary → Int × Option PendingReason :=
      fun _ _ _ _ => (0, none)) : Array GlobalQueueEntry :=
  Id.run do
    let mut entries : Array GlobalQueueEntry := #[]
    for row in ops.jobsets do
      if let (some ep, some rid, some act) := (row.epoch, row.runId, row.activity) then
        for b in act.builds do
          if b.status == .pending || b.status == .running then
            let (priority, pendingReason) := decorate row ep rid b
            entries := entries.push {
              position := entries.size + 1, project := row.project, name := row.name
              epoch := ep, runId := rid, selection := b.selection, status := b.status
              priority, worker := b.worker, pendingReason }
    return entries

/-- Shared read-only projection for all 18 `ParityQuery` arms. Local and remote
gateways customize only stateful/backend-specific projections via `overlay`. -/
public def defaultParityQuery (src : ParityReadSource) (overlay : ParityReadOverlay := {}) :
    ParityQuery → IO ParityResponse
  | .projects => do
    let summaries ← src.list
    if let some custom := overlay.projects? then
      return .projects (← custom summaries)
    let mut map : Std.HashMap String ProjectInfo := {}
    for row in summaries do
      map := ProjectInfo.insertJobset map row.project row.name
    return .projects (map.toArray.map (·.2) |>.qsort (fun a b => a.name < b.name))
  | .project name => do
    let summaries ← src.list
    if let some custom := overlay.project? then
      return (← custom name summaries).elim .notFound .project
    let js := (summaries.filter (·.project == name)).map (·.name)
    if js.isEmpty then return .notFound
    return .project { name, displayName := name, jobsets := js }
  | .jobsetConfig p n => do
    if let some custom := overlay.jobsetConfig? then
      if let some cfg ← custom p n then return .jobsetConfig cfg
    let some d ← src.read p n | return .notFound
    return .jobsetConfig {
      project := d.project, name := d.name, enabled := d.enabled
      source := d.source, selections := d.selections }
  | .runDiagnostics p n e id => do
    let paused ← overlay.evaluationsPaused
    let some d ← src.run p n e id | return .notFound
    let mut reasons : Array PendingReason := #[]
    if paused && (d.run.evaluation.status == .pending || d.run.status == .pending) then
      reasons := reasons.push .evaluationsPaused
    if d.run.evaluation.status == .pending || d.run.evaluation.status == .running then
      reasons := reasons.push .awaitingEvaluator
    if overlay.includeBuildPendingReasons then
      for b in d.run.builds do
        match b.status with
        | .pending => reasons := reasons.push (.custom s!"build pending: {b.selection.output}")
        | .running =>
          if let some w := b.worker then
            reasons := reasons.push (.awaitingWorker w)
        | _ => pure ()
    if let some extra := overlay.runPendingReasons? then
      reasons := reasons ++ (← extra p n e id d)
    let pubs := d.run.builds.filterMap fun b => b.publication.map (b.selection, ·)
    return .runDiagnostics {
      project := d.project, name := d.name, epoch := d.epoch, id := d.run.id
      status := d.run.status, evaluation := d.run.evaluation
      message := d.run.message, pendingReasons := reasons, publications := pubs }
  | .compareRuns bp bn be bi tp tn te ti => do
    let some b ← src.run bp bn be bi | return .notFound
    let some t ← src.run tp tn te ti | return .notFound
    return .runComparison (compareRunDetails b t)
  | .evaluatedJobs p n => do
    let some d ← src.read p n | return .notFound
    if let some custom := overlay.evaluatedJobs? then
      return .evaluatedJobs (← custom p n d)
    let rows := d.selections.map fun sel =>
      let st := d.latest.bind fun r => (r.builds.find? (·.selection == sel)).map (·.status)
      { name := sel.name, outputs := #[sel.output], selected := true, latestStatus := st : EvaluatedJobRow }
    return .evaluatedJobs rows
  | .aggregateConstituents p n job => do
    let some d ← src.read p n | return .notFound
    let cs ← match overlay.aggregateConstituents? with
      | some custom => custom p n job d
      | none =>
        pure <| (d.latest.map (·.builds) |>.getD #[]).filterMap fun b =>
          if b.selection.name == job then some (b.selection, some b.status) else none
    return .aggregateConstituents { project := p, name := n, aggregate := job, constituents := cs }
  | .jobAnalytics p n job => do
    let some h ← src.history p n | return .notFound
    let mut pts : Array JobSeriesPoint := #[]
    for run in h.runs do
      if let some ep := run.epoch then
        if let some d ← src.run p n ep run.id then
          for b in d.run.builds do
            if b.selection.name == job then
              let elapsed := match b.timing with
                | some (.finished _ _ e) => e
                | _ => none
              pts := pts.push { epoch := ep, runId := run.id, status := b.status, elapsedMs := elapsed }
    return .jobAnalytics { project := p, name := n, job, points := pts }
  | .stepProgress p n e id sel => do
    let some d ← src.run p n e id | return .notFound
    let some b := findBuild? d sel | return .notFound
    let attemptBindings ← overlay.attemptBindings p n e id sel
    return .stepProgress {
      project := p, name := n, epoch := e, id, selection := sel
      live := b.status == .running, activities := b.activities.getD #[]
      attemptBindings }
  | .compareSteps bp bn be bi bs tp tn te ti ts => do
    let some bd ← src.run bp bn be bi | return .notFound
    let some td ← src.run tp tn te ti | return .notFound
    let some bb := findBuild? bd bs | return .notFound
    let some tb := findBuild? td ts | return .notFound
    return .stepComparison (compareBuildSteps (bb.activities.getD #[]) (tb.activities.getD #[]))
  | .globalQueue => do
    let ops ← src.operations
    if let some custom := overlay.globalQueue? then
      return .globalQueue (← custom ops)
    return .globalQueue {
      paused := false
      entries := activeJobsetQueueEntries ops
      workers := workersOfMachines ops.machines }
  | .dependencies p n e id sel => do
    let some d ← src.run p n e id | return .notFound
    let some b := findBuild? d sel | return .notFound
    match overlay.dependencies? with
    | some custom => return .dependencies (← custom d sel b)
    | none =>
      return .dependencies {
        project := p, name := n, epoch := e, runId := id, selection := sel
        derivationPath := b.derivationPath, outputPath := b.outputPath
        direct := defaultDirectEdges b, runtimeReferences := b.outputPath.toArray }
  | .reproduction p n e id sel => do
    let some d ← src.run p n e id | return .notFound
    let some b := findBuild? d sel | return .notFound
    return .reproduction (buildRepro d sel b)
  | .products p n e id sel => do
    let some d ← src.run p n e id | return .notFound
    let some b := findBuild? d sel | return .notFound
    let items := match b.outputPath with
      | none => #[]
      | some path => #[{
          project := p, name := n, epoch := e, runId := id, selection := sel
          productType := "nix-build", subtype := sel.output
          nameLabel := String.intercalate "." sel.name, storePath := path : BuildProduct }]
    return .products items
  | .channels p js => do
    let summaries ← src.list
    let matching := summaries.filter fun s => s.project == p && js.all (· == s.name)
    if matching.isEmpty then return .notFound
    let mut entries : Array ChannelEntry := #[]
    for s in matching do
      if let some d ← src.read s.project s.name then
        if let (some ep, some run) := (d.epoch, d.latest) then
          for b in run.builds do
            if b.status == .succeeded then
              if let some path := b.outputPath then
                entries := entries.push {
                  project := s.project, jobset := js
                  channelName := s!"{s.project}-{s.name}-{b.selection.output}"
                  epoch := ep, runId := run.id, selection := b.selection, storePath := path }
    return .channels entries
  | .cacheInfo => return .cacheInfo { storeDir := overlay.storeDir, wantMassQuery := true, priority := 30 }
  | .narInfo hash => overlay.narInfo hash
  | .adminStatus => overlay.adminStatus
  | .readSubscribers p n e id sel => do
    let some d ← src.run p n e id | return .notFound
    let some b := findBuild? d sel | return .notFound
    match overlay.subscribers? with
    | some load => return .subscribers (← load p n e id sel d b)
    | none =>
      return .subscribers {
        project := p, name := n, epoch := e, runId := id, selection := sel
        activeCount := 0, subscribers := #[] }

end Hydra.Web.Jobsets
