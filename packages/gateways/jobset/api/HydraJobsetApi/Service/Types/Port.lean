module

public import Init.System.IO
public import HydraJobsetApi.Service.Types.Core
public import HydraJobsetApi.Service.Types.Activity
public import HydraJobsetApi.Service.Types.Scheduled
public import HydraJobsetApi.Service.Types.Catalog
public import HydraJobsetApi.Service.Types.Parity
public import Std.Data.ExtTreeMap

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

/-- Observations shared by parity projections and direct reads. The service
chooses the retention and recovery model. -/
public structure Reads where
  /-- Observe the configured jobsets. -/
  list : IO (Array Summary)
  /-- Observe the exact project and jobset, if configured. -/
  read : String → String → IO (Option Detail)
  /-- Observe one scoped list of retained invocations. -/
  history : String → String → IO (Option History) := fun _ _ => throw (IO.userError "run history unavailable")
  /-- Observe one retained invocation by its full history key. -/
  run : String → String → String → Nat → IO (Option RunDetail) := fun _ _ _ _ => throw (IO.userError "run history unavailable")

  /-- Read operation settings and observations available to this gateway. -/
  operations : IO Operations := throw (IO.userError "operations unavailable")

/-- Both direct run replies and build projections must belong to this invocation. -/
@[expose, reducible] public def RunDetail.corresponds (p n epoch : String) (id : Nat) (d : RunDetail) : Prop :=
  d.project = p ∧ d.name = n ∧ d.epoch = epoch ∧ d.run.id = id ∧
    ¬epoch.trimAscii.isEmpty = true ∧ d.validParent

/-- Do not let a crossed response masquerade as absence or authorize a build mutation. -/
public def Reads.checkedRun (src : Reads) (p n epoch : String) (id : Nat) : IO (Option RunDetail) := do
  let some d ← src.run p n epoch id | return none
  unless d.corresponds p n epoch id do throw (IO.userError "mismatched historical run")
  return some d

/-- Callers establish authorization before submitting a trigger; an I/O failure
can leave its effect uncertain. No read projection needs the write handlers. -/
public structure Service extends Reads where
  /-- Submit a trigger for the exact project and jobset. A durable service correlates
  retries by the supplied identity. A process-local service can coalesce active runs. -/
  trigger : (project name : String) → (force : Bool) → (triggerId : Option String := none) → IO TriggerResult
  /-- Read at most the requested number of handles from a fixed upper cut. -/
  historyPage : String → String → Option HistoryCursor → Nat → IO (PageResult HistoryPage) :=
    fun _ _ _ _ => throw (IO.userError "history traversal unavailable")

  /-- Read step observations available for the latest runs. -/
  steps : IO (Array StepSummary) := throw (IO.userError "step observations unavailable")

  /-- Project the configured and retained selections for one job. -/
  jobPage : String → String → List String → Option HistoryCursor → Nat → IO (PageResult JobPage) :=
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
  parityQuery : (q : ParityQuery) → IO (QueryResult q.projection.Payload) := fun _ => pure .unsupported

  /-- Optional mutating parity control handler. Defaults to `.unsupported`. -/
  parityControl : ParityControl → IO ParityControlResult := fun _ => pure .unsupported

/-- Capability alone says nothing about whether a particular log exists. -/
public def Service.logsEnabled (service : Service) : Bool :=
  service.logReader.isSome

/-- A missing provider or absent log supplies no text. A read can also fail. -/
public def Service.log (service : Service) (key : LogKey) : IO (Option LogObservation) :=
  service.logReader.elim (pure none) (· key)

/-- Insert `name` into `project`'s jobset list, initializing the project record if absent. -/
public def ProjectInfo.insertJobset (projects : Std.ExtTreeMap String ProjectInfo compare)
    (project name : String) (owner : String := "") : Std.ExtTreeMap String ProjectInfo compare :=
  let cur := projects.getD project { name := project, displayName := project, owner }
  let js := if cur.jobsets.contains name then cur.jobsets else cur.jobsets.push name
  projects.insert project { cur with jobsets := js }

end Hydra.Jobset

namespace Hydra.Web.Jobsets

open Hydra.Jobset

/-- Optional stateful or backend-specific overrides layered on top of `defaultParityQuery`. -/
public structure ParityReadOverlay where
  storeDir : String := "/nix/store"
  projects : Std.ExtTreeMap String ProjectInfo compare := {}
  projectOwner : String := ""
  jobsetConfig? : Option (String → String → IO (Option JobsetConfig)) := none
  evaluationsPaused : IO Bool := pure false
  includeBuildPendingReasons : Bool := true
  evaluatedJobs? : Option (String → String → Detail → IO (Array EvaluatedJobRow)) := none
  aggregateConstituents? :
    Option (String → String → List String → Detail → IO (Array (Selection × Option Status))) := none
  attemptBindings : InputKey → IO (Array LogAttempt) := fun _ => pure #[]
  dependencies? : Option (RunDetail → Selection → Build → IO DependencyGraph) := none
  globalQueue? : Option (Operations → IO GlobalQueueStatus) := none
  narInfo : String → IO (QueryResult NarInfoObservation) := fun _ => pure .unsupported
  adminStatus : IO (QueryResult AdminStatus) := pure .unsupported
  runPendingReasons? : Option (String → String → String → Nat → RunDetail → IO (Array PendingReason)) := none
  subscribers : InputKey → IO BuildSubscribers := fun key => pure (BuildSubscribers.mkCanonical key #[])

/-- Resolve the historical run before projecting the requested segmented selection. -/
public def lookupBuild (src : Reads) (key : InputKey) : IO (Option (RunDetail × Build)) := do
  let some d ← src.checkedRun key.project key.name key.epoch key.id | return none
  return (findBuildBySelection d.run.builds key.selection).map (d, ·)

/-- Direct build dependency edges reconstructed from a build's declared inputs. -/
public def defaultDirectEdges (b : Build) : Array DependencyEdge :=
  match b.declaredInputs with
  | none => #[]
  | some di =>
    (di.sources.map fun s => ⟨b.derivationPath, s, .directBuild, #[]⟩) ++
    (di.derivations.map fun dep => ⟨b.derivationPath, dep.path, .directBuild, dep.outputs⟩)

private def buildRepro (d : RunDetail) (sel : Selection) (b : Build) : BuildReproduction :=
  {
    project := d.project, name := d.name, epoch := d.epoch, runId := d.run.id
    selection := sel, derivationPath := b.derivationPath
    command := s!"nix-store --realise {b.derivationPath}"
    inputs := b.declaredInputs.elim #[] declaredInputPaths, substituters := #[]
  }

/-- Match each configured output against its first exact build, retaining duplicates. -/
public def evaluatedSelections (selections : Array Selection) (builds : Array Build) : Array EvaluatedJobRow :=
  let latest := builds.lookupByKey Build.selection selections.size
  selections.map fun s => ⟨s.name, #[s.output], true, (latest.get s).map Build.status⟩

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

/-- Keep stored occurrences and append only the first new occurrence of each live jobset. -/
private def mergeJobsets (info : ProjectInfo) (live : Array String) : ProjectInfo :=
  { info with jobsets := info.jobsets ++ live.distinct.filterMembership info.jobsets false }

/-- Shared read-only projection for all `ParityQuery` arms. Local and remote
gateways customize only stateful/backend-specific projections via `overlay`. -/
public def defaultParityQuery (src : Reads) (overlay : ParityReadOverlay := {}) :
    (q : ParityQuery) → IO (QueryResult q.projection.Payload)
  | .projects => do
    let mut projects := overlay.projects
    for (name, rows) in (← src.list).groupByKey Summary.project do
      let info := projects.getD name { name, displayName := name, owner := overlay.projectOwner }
      projects := projects.insert name (mergeJobsets info (rows.map Summary.name))
    return .found projects.valuesArray
  | .project name => do
    let live := ((← src.list).filter (·.project == name)).map Summary.name
    if let some info := overlay.projects[name]? then return .found (mergeJobsets info live)
    if live.isEmpty then return .notFound
    return .found { name, displayName := name, owner := overlay.projectOwner, jobsets := live }
  | .jobsetConfig p n => do
    if let some custom := overlay.jobsetConfig? then
      if let some cfg ← custom p n then return .found cfg
    let some d ← src.read p n | return .notFound
    return .found {
      project := d.project, name := d.name, enabled := d.enabled
      source := d.source, selections := d.selections }
  | .runDiagnostics p n e id => do
    let paused ← overlay.evaluationsPaused
    let some d ← src.checkedRun p n e id | return .notFound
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
    return .found {
      project := d.project, name := d.name, epoch := d.epoch, id := d.run.id
      status := d.run.status, evaluation := d.run.evaluation
      message := d.run.message, pendingReasons := reasons, publications := pubs }
  | .compareRuns bp bn be bi tp tn te ti => do
    let some b ← src.checkedRun bp bn be bi | return .notFound
    let some t ← src.checkedRun tp tn te ti | return .notFound
    return .found (compareRunDetails b t)
  | .evaluatedJobs p n => do
    let some d ← src.read p n | return .notFound
    if let some custom := overlay.evaluatedJobs? then
      return .found (← custom p n d)
    return .found (evaluatedSelections d.selections (d.latest.elim #[] Run.builds))
  | .aggregateConstituents p n job => do
    let some d ← src.read p n | return .notFound
    let cs ← match overlay.aggregateConstituents? with
      | some custom => custom p n job d
      | none =>
        pure <| (d.latest.map (·.builds) |>.getD #[]).filterMap fun b =>
          if b.selection.name == job then some (b.selection, some b.status) else none
    return .found { project := p, name := n, aggregate := job, constituents := cs }
  | .jobAnalytics p n job => do
    let some h ← src.history p n | return .notFound
    let mut pts : Array JobSeriesPoint := #[]
    for run in h.runs do
      if let some ep := run.epoch then
        if let some d ← src.checkedRun p n ep run.id then
          for b in d.run.builds do
            if b.selection.name == job then
              let elapsed := match b.timing with
                | some (.finished _ _ e) => e
                | _ => none
              pts := pts.push { epoch := ep, runId := run.id, status := b.status, elapsedMs := elapsed }
    return .found { project := p, name := n, job, points := pts }
  | .stepProgress key => do
    let some (_, b) ← lookupBuild src key | return .notFound
    return .found {
      project := key.project, name := key.name, epoch := key.epoch, id := key.id, selection := key.selection
      live := b.status == .running, activities := b.activities.getD #[]
      attemptBindings := ← overlay.attemptBindings key }
  | .compareSteps base target => do
    let some bd ← src.checkedRun base.project base.name base.epoch base.id | return .notFound
    let some td ← src.checkedRun target.project target.name target.epoch target.id | return .notFound
    let some bb := findBuildBySelection bd.run.builds base.selection | return .notFound
    let some tb := findBuildBySelection td.run.builds target.selection | return .notFound
    return .found (compareBuildSteps (bb.activities.getD #[]) (tb.activities.getD #[]))
  | .globalQueue => do
    let ops ← src.operations
    if let some custom := overlay.globalQueue? then
      return .found (← custom ops)
    return .found {
      paused := false
      entries := activeJobsetQueueEntries ops
      workers := workersOfMachines ops.machines }
  | .dependencies key => do
    let some (d, b) ← lookupBuild src key | return .notFound
    match overlay.dependencies? with
    | some custom => return .found (← custom d key.selection b)
    | none =>
      return .found {
        project := key.project, name := key.name, epoch := key.epoch, runId := key.id, selection := key.selection
        derivationPath := b.derivationPath, outputPath := b.outputPath
        direct := defaultDirectEdges b, runtimeReferences := b.outputPath.toArray }
  | .reproduction key => do
    let some (d, b) ← lookupBuild src key | return .notFound
    return .found (buildRepro d key.selection b)
  | .products key => do
    let some (_, b) ← lookupBuild src key | return .notFound
    return .found <| b.outputPath.toArray.map fun path => {
      project := key.project, name := key.name, epoch := key.epoch, runId := key.id, selection := key.selection
      productType := "nix-build", subtype := key.selection.output
      nameLabel := String.intercalate "." key.selection.name, storePath := path }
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
    return .found entries
  | .cacheInfo => return .found { storeDir := overlay.storeDir, wantMassQuery := true, priority := 30 }
  | .narInfo hash => overlay.narInfo hash
  | .adminStatus => overlay.adminStatus
  | .readSubscribers key => do
    let some _ ← lookupBuild src key | return .notFound
    return .found (← overlay.subscribers key)

end Hydra.Web.Jobsets
