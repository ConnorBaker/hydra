module

public import HydraJobsetApi.Service
public import HydraWebLocal.Jobsets.Definition
import HydraNixApi.Nix.Path
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Sync.Mutex

/-! In-memory parity state overlay for the process-local jobset gateway.
Keeps zero-jobset projects, editable jobset config, admin accounts,
`pauseEvaluations`, build priorities/cancellations, evaluated-job rosters,
direct/dynamic/transitive/reverse derivation edges, and attempt bindings.
Computes all derived views strictly from the service's own state and realized outputs. -/

namespace Hydra.Web.Jobsets

open Hydra.Jobset

/-- Cached direct and dynamic edges for one realized derivation path. -/
public structure DerivationEdges where
  outputPath : Option String := none
  direct : Array DependencyEdge := #[]
  dynamic : Array DependencyEdge := #[]
  deriving Repr

public abbrev BuildKey := String

private def buildKey (project name epoch : String) (runId : Nat) (sel : Selection) : BuildKey :=
  (Lean.toJson (project, name, epoch, runId, sel.name, sel.output)).compress

/-- Mutable overlay synchronized with `LocalService`. -/
public structure ParityStore where
  projects : Std.HashMap String ProjectInfo := {}
  configs : Std.HashMap (String × String) JobsetConfig := {}
  accounts : Std.HashMap String AdminAccount := {}
  evaluationsPaused : Bool := false
  clearedQueueCount : Nat := 0
  priorities : Std.HashMap BuildKey Int := {}
  cancelled : Std.HashMap BuildKey Bool := {}
  evaluatedByJobset : Std.HashMap (String × String) (Array (List String × Array String)) := {}
  derivationEdges : Std.HashMap String DerivationEdges := {}
  attemptBindings : Std.HashMap BuildKey (Array LogAttempt) := {}
  storeDir : String := "/nix/store"

/-- Initialize parity metadata from the initial configured jobsets and store directory. -/
public def ParityStore.init (jobsets : Array Jobset) (storeDir : String := "/nix/store") : ParityStore :=
  Id.run do
    let mut projects : Std.HashMap String ProjectInfo := {}
    let mut configs : Std.HashMap (String × String) JobsetConfig := {}
    for j in jobsets do
      let existing := projects.getD j.project {
        name := j.project, displayName := j.project, description := "",
        owner := "operator", visible := true, enabled := true, jobsets := #[] }
      let js := if existing.jobsets.contains j.name then existing.jobsets else existing.jobsets.push j.name
      projects := projects.insert j.project { existing with jobsets := js }
      configs := configs.insert (j.project, j.name) {
        project := j.project, name := j.name, enabled := j.enabled,
        description := "", source := j.source, evaluationArgs := j.evaluationArgs,
        selections := j.selections, inputs := #[], schedulingShares := 1, checkInterval := 0 }
    return { projects, configs, storeDir }

/-- Record an evaluated job (selected or unselected) for a jobset. -/
public def ParityStore.recordEvaluated (store : ParityStore) (project name : String)
    (job : List String) (outputs : Array String) : ParityStore :=
  let key := (project, name)
  let current := store.evaluatedByJobset.getD key #[]
  let updated :=
    if let some idx := current.findIdx? (·.1 == job) then
      current.setIfInBounds idx (job, outputs)
    else
      current.push (job, outputs)
  { store with evaluatedByJobset := store.evaluatedByJobset.insert key updated }

/-- Record direct and dynamic derivation edges observed during realization. -/
public def ParityStore.recordEdges (store : ParityStore) (drvPath : String)
    (edges : DerivationEdges) : ParityStore :=
  { store with derivationEdges := store.derivationEdges.insert drvPath edges }

/-- Record an attempt binding identity for a realized build step. -/
public def ParityStore.recordAttempt (store : ParityStore)
    (project name epoch : String) (runId : Nat) (sel : Selection) (id : LogAttempt) : ParityStore :=
  let key := buildKey project name epoch runId sel
  let cur := store.attemptBindings.getD key #[]
  let next := if cur.contains id then cur else cur.push id
  { store with attemptBindings := store.attemptBindings.insert key next }

/-- Extract the 32-character Nix base-32 store hash prefix from `/nix/store/<hash>-...`. -/
public def storePathHash? (storeDir path : String) : Option String :=
  let prefixDir := if storeDir.endsWith "/" then storeDir else storeDir ++ "/"
  if path.startsWith prefixDir then
    let basename := (path.drop prefixDir.length).toString
    if Hydra.Store.Nix.validHashPrefix basename then
      some ((basename.take 32).toString)
    else none
  else none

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

private def findBuild? (d : RunDetail) (sel : Selection) : Option Build :=
  d.run.builds.find? (·.selection == sel)

private def defaultDirectEdges (b : Build) : Array DependencyEdge :=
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
      let cur := map.getD row.project { name := row.project, displayName := row.project }
      let js := if cur.jobsets.contains row.name then cur.jobsets else cur.jobsets.push row.name
      map := map.insert row.project { cur with jobsets := js }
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
    let mut entries : Array GlobalQueueEntry := #[]
    for row in ops.jobsets do
      if let (some ep, some rid, some act) := (row.epoch, row.runId, row.activity) then
        for b in act.builds do
          if b.status == .pending || b.status == .running then
            entries := entries.push {
              position := entries.size + 1, project := row.project, name := row.name
              epoch := ep, runId := rid, selection := b.selection, status := b.status
              priority := 0, worker := b.worker }
    let workers : Array WorkerHealth := ops.machines.map fun m => {
      name := m.name, role := m.role, alive := true
      activeBuilds := m.inUse.getD 0, slots := m.slots.getD 0 }
    return .globalQueue { paused := false, entries, workers }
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

/-- Read-only and mutation callbacks supplied by the enclosing service. -/
public structure ParityHooks where
  list : IO (Array Summary)
  read : String → String → IO (Option Detail)
  history : String → String → IO (Option History)
  run : String → String → String → Nat → IO (Option RunDetail)
  operations : IO Operations
  trigger : String → String → Bool → IO TriggerResult
  upsertJobsetEntry : JobsetConfig → IO (Except String Unit)
  cloneJobsetEntry : JobsetCloneRequest → IO (Except String Unit)
  deleteJobsetEntry : String → String → IO (Except String Unit)
  deleteProjectEntries : String → IO (Except String Nat)
  clearNonCurrentEntries : IO Nat
  cancelBuildEntry : String → String → String → Nat → Selection → IO Bool
  narInfoReader : Option (String → IO (Option NarInfoObservation)) := none

private def directAndDynamicFor (st : ParityStore) (b : Build) :
    Array DependencyEdge × Array DependencyEdge :=
  match st.derivationEdges[b.derivationPath]? with
  | some edges => (edges.direct, edges.dynamic)
  | none => (defaultDirectEdges b, #[])

private def computeTransitive (st : ParityStore) (rootDrv : String)
    (seedEdges : Array DependencyEdge) : Array DependencyEdge :=
  Id.run do
    let mut visited : Std.HashSet String := ({} : Std.HashSet String).insert rootDrv
    let mut frontier : Array String := #[]
    for e in seedEdges do
      unless visited.contains e.toPath do
        visited := visited.insert e.toPath
        frontier := frontier.push e.toPath
    let mut transitive : Array DependencyEdge := #[]
    let mut head := 0
    while head < frontier.size && transitive.size < 1024 do
      let cur := frontier[head]!
      head := head + 1
      if let some edges := st.derivationEdges[cur]? then
        for e in edges.direct ++ edges.dynamic do
          unless visited.contains e.toPath do
            visited := visited.insert e.toPath
            frontier := frontier.push e.toPath
            transitive := transitive.push { e with kind := .transitiveBuild }
    return transitive

private def computeReverseLinks (st : ParityStore) (drvPath : String)
    (outputPath : Option String) : Array String :=
  Id.run do
    let mut rev : Array String := #[]
    let targetHit := fun (path : String) =>
      path == drvPath || outputPath.any (· == path)
    for (srcDrv, edges) in st.derivationEdges.toArray do
      if srcDrv != drvPath && (edges.direct ++ edges.dynamic).any (fun e => targetHit e.toPath) then
        unless rev.contains srcDrv do
          rev := rev.push srcDrv
    return rev

private def buildDeps (st : ParityStore) (d : RunDetail) (sel : Selection) (b : Build) : DependencyGraph :=
  let (direct, dynamic) := directAndDynamicFor st b
  let transitive := computeTransitive st b.derivationPath (direct ++ dynamic)
  let reverseLinks := computeReverseLinks st b.derivationPath b.outputPath
  {
    project := d.project, name := d.name, epoch := d.epoch, runId := d.run.id
    selection := sel, derivationPath := b.derivationPath, outputPath := b.outputPath
    direct, transitive, dynamic, runtimeReferences := b.outputPath.toArray, reverseLinks
  }

/-- Answer a `ParityQuery` against `store` and `hooks` via `defaultParityQuery`. -/
public def handleParityQuery (store : Std.Mutex ParityStore) (hooks : ParityHooks)
    (query : ParityQuery) : IO ParityResponse := do
  let st ← store.atomically get
  let src : ParityReadSource := ⟨hooks.list, hooks.read, hooks.history, hooks.run, hooks.operations,
    fun _ => pure .unsupported⟩
  let overlay : ParityReadOverlay := {
    storeDir := st.storeDir
    projects? := some fun summaries => do
      let mut merged := st.projects
      for row in summaries do
        let existing := merged.getD row.project {
          name := row.project, displayName := row.project, owner := "operator" }
        let js := if existing.jobsets.contains row.name then existing.jobsets else existing.jobsets.push row.name
        merged := merged.insert row.project { existing with jobsets := js }
      return merged.toArray.map (·.2) |>.qsort (fun a b => a.name < b.name)
    project? := some fun name summaries => do
      let liveNames := (summaries.filter (·.project == name)).map (·.name)
      match st.projects[name]? with
      | some p =>
        let mut js := p.jobsets
        for n in liveNames do
          unless js.contains n do js := js.push n
        return some { p with jobsets := js }
      | none =>
        if liveNames.isEmpty then return none
        return some { name, displayName := name, owner := "operator", jobsets := liveNames }
    jobsetConfig? := some fun p n => pure st.configs[(p, n)]?
    evaluationsPaused := pure st.evaluationsPaused
    evaluatedJobs? := some fun p n detail => do
      let mut rows : Array EvaluatedJobRow := #[]
      let mut seen : Std.HashSet (List String) := {}
      for (job, outs) in st.evaluatedByJobset.getD (p, n) #[] do
        seen := seen.insert job
        let selected := detail.selections.any (·.name == job)
        let latestStatus := detail.latest.bind fun r =>
          (r.builds.find? (·.selection.name == job)).map (·.status)
        rows := rows.push { name := job, outputs := outs, selected, latestStatus }
      for sel in detail.selections do
        unless seen.contains sel.name do
          let latestStatus := detail.latest.bind fun r =>
            (r.builds.find? (·.selection == sel)).map (·.status)
          rows := rows.push { name := sel.name, outputs := #[sel.output], selected := true, latestStatus }
      if let some run := detail.latest then
        for b in run.builds do
          unless seen.contains b.selection.name || detail.selections.contains b.selection do
            rows := rows.push {
              name := b.selection.name, outputs := #[b.selection.output]
              selected := false, latestStatus := some b.status }
      return rows
    aggregateConstituents? := some fun _ _ job detail =>
      pure <| match detail.latest with
        | none => #[]
        | some r =>
          let matched := r.builds.filter (·.selection.name == job)
          let depTargets : Std.HashSet String := matched.foldl (init := {}) fun acc b =>
            let (direct, dynamic) := directAndDynamicFor st b
            (direct ++ dynamic).foldl (fun s e => s.insert e.toPath) acc
          r.builds.filterMap fun b =>
            if b.selection.name == job || depTargets.contains b.derivationPath then
              some (b.selection, some b.status)
            else none
    attemptBindings := fun p n e id sel =>
      pure (st.attemptBindings.getD (buildKey p n e id sel) #[])
    dependencies? := some fun detail sel b => pure (buildDeps st detail sel b)
    globalQueue? := some fun ops => do
      let mut entries : Array GlobalQueueEntry := #[]
      for row in ops.jobsets do
        if let (some ep, some rid, some act) := (row.epoch, row.runId, row.activity) then
          for b in act.builds do
            if b.status == .pending || b.status == .running then
              let prio := st.priorities.getD (buildKey row.project row.name ep rid b.selection) 0
              let reason :=
                if st.evaluationsPaused then some .evaluationsPaused
                else if b.status == .pending then some .awaitingEvaluator
                else b.worker.map .awaitingWorker
              entries := entries.push {
                position := 0, project := row.project, name := row.name, epoch := ep, runId := rid
                selection := b.selection, status := b.status, priority := prio
                worker := b.worker, pendingReason := reason }
      let sorted := entries.qsort fun a b =>
        if a.priority != b.priority then a.priority > b.priority else a.runId < b.runId
      let indexed := sorted.mapIdx fun i e => { e with position := i + 1 }
      let workers : Array WorkerHealth := ops.machines.map fun m => {
        name := m.name, role := m.role, alive := true
        activeBuilds := m.inUse.getD 0, slots := m.slots.getD 0 }
      return { paused := st.evaluationsPaused, entries := indexed, workers }
    narInfo := fun hash => do
      unless validNixStoreHash hash do return .notFound
      let some readNar := hooks.narInfoReader | return .unsupported
      let summaries ← hooks.list
      for s in summaries do
        if let some hist ← hooks.history s.project s.name then
          for h in hist.runs do
            if let some ep := h.epoch then
              if let some d ← hooks.run s.project s.name ep h.id then
                for b in d.run.builds do
                  if b.status == .succeeded then
                    if let some path := b.outputPath then
                      if storePathHash? st.storeDir path == some hash then
                        match ← readNar path with
                        | none => return .notFound
                        | some obs =>
                          return .narInfo { obs with storeHash := hash, storePath := path }
      return .notFound
    adminStatus := do
      let accounts := st.accounts.toArray.map (·.2) |>.qsort (fun a b => a.username < b.username)
      return .adminStatus {
        evaluationsPaused := st.evaluationsPaused, accounts
        clearedQueueCount := st.clearedQueueCount }
  }
  defaultParityQuery src overlay query

/-- Apply a `ParityControl` against `store` and `hooks`. -/
public def handleParityControl (store : Std.Mutex ParityStore) (hooks : ParityHooks)
    (control : ParityControl) : IO ParityControlResult := do
  unless control.valid do
    return .invalid "invalid parity control parameters"
  match control with
  | .upsertProject p =>
    store.atomically do
      let st ← get
      let existing := st.projects.getD p.name { name := p.name, displayName := p.displayName }
      let updated : ProjectInfo := {
        existing with
        name := p.name, displayName := p.displayName, description := p.description
        homepage := p.homepage, owner := p.owner, visible := p.visible, enabled := p.enabled }
      set { st with projects := st.projects.insert p.name updated }
    return .ok s!"project {p.name} saved" 1
  | .deleteProject name =>
    let existing ← store.atomically do
      return (← get).projects.contains name
    match ← hooks.deleteProjectEntries name with
    | .error msg => return .conflict msg
    | .ok removed =>
      unless existing || removed > 0 do
        return .notFound
      store.atomically do
        let st ← get
        let configs := st.configs.fold (init := ({} : Std.HashMap (String × String) JobsetConfig))
          fun acc k v => if k.1 == name then acc else acc.insert k v
        set { st with projects := st.projects.erase name, configs }
      return .ok s!"project {name} deleted" (max 1 removed)
  | .updateJobset cfg =>
    match ← hooks.upsertJobsetEntry cfg with
    | .error msg => return .conflict msg
    | .ok () =>
      store.atomically do
        let st ← get
        let p := st.projects.getD cfg.project {
          name := cfg.project, displayName := cfg.project, owner := "operator" }
        let js := if p.jobsets.contains cfg.name then p.jobsets else p.jobsets.push cfg.name
        set { st with
          projects := st.projects.insert cfg.project { p with jobsets := js }
          configs := st.configs.insert (cfg.project, cfg.name) cfg }
      return .ok s!"jobset {cfg.project}/{cfg.name} saved" 1
  | .cloneJobset req =>
    match ← hooks.cloneJobsetEntry req with
    | .error msg => return .conflict msg
    | .ok () =>
      store.atomically do
        let st ← get
        if let some src := st.configs[(req.project, req.sourceName)]? then
          let cloned := { src with name := req.targetName }
          let p := st.projects.getD req.project {
            name := req.project, displayName := req.project, owner := "operator" }
          let js := if p.jobsets.contains req.targetName then p.jobsets else p.jobsets.push req.targetName
          set { st with
            projects := st.projects.insert req.project { p with jobsets := js }
            configs := st.configs.insert (req.project, req.targetName) cloned }
      return .ok s!"jobset {req.project}/{req.targetName} cloned from {req.sourceName}" 1
  | .deleteJobset p n =>
    match ← hooks.deleteJobsetEntry p n with
    | .error msg => return .conflict msg
    | .ok () =>
      store.atomically do
        let st ← get
        let projects := match st.projects[p]? with
          | none => st.projects
          | some proj => st.projects.insert p { proj with jobsets := proj.jobsets.filter (· != n) }
        set { st with projects, configs := st.configs.erase (p, n) }
      return .ok s!"jobset {p}/{n} deleted" 1
  | .buildControl p n e id sel action =>
    let some detail ← hooks.run p n e id | return .notFound
    let some _ := findBuild? detail sel | return .notFound
    let key := buildKey p n e id sel
    match action with
    | .cancel =>
      discard <| hooks.cancelBuildEntry p n e id sel
      store.atomically do
        modify fun st => { st with cancelled := st.cancelled.insert key true }
      return .ok s!"build cancelled for {p}/{n} run {id}" 1
    | .reprioritize prio =>
      store.atomically do
        modify fun st => { st with priorities := st.priorities.insert key prio }
      return .ok s!"build priority set to {prio}" 1
    | .restart =>
      if (← store.atomically get).evaluationsPaused then
        return .conflict "evaluations are paused"
      match ← hooks.trigger p n false with
      | .accepted runId _ | .registered runId _ _ =>
        return .ok s!"restart triggered as run {runId}" 1
      | .unknown => return .notFound
      | .disabled => return .conflict "jobset is disabled"
      | .identityRequired => return .conflict "trigger identity required"
      | .triggerConflict => return .conflict "trigger conflict"
      | .exhausted => return .conflict "run identities exhausted"
  | .upsertAccount acc =>
    store.atomically do
      modify fun st => { st with accounts := st.accounts.insert acc.username acc }
    return .ok s!"account {acc.username} saved" 1
  | .deleteAccount username =>
    let found ← store.atomically do
      let st ← get
      if st.accounts.contains username then
        set { st with accounts := st.accounts.erase username }
        return true
      return false
    return if found then .ok s!"account {username} deleted" 1 else .notFound
  | .setEvaluationsPaused paused =>
    store.atomically do
      modify fun st => { st with evaluationsPaused := paused }
    return .ok (if paused then "evaluations paused" else "evaluations resumed") 1
  | .clearNonCurrentQueue =>
    let cleared ← hooks.clearNonCurrentEntries
    store.atomically do
      modify fun st => { st with clearedQueueCount := st.clearedQueueCount + cleared }
    return .ok s!"cancelled {cleared} non-current queued builds" cleared

end Hydra.Web.Jobsets
