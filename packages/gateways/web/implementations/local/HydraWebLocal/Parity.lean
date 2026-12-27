module

public import HydraJobsetApi.Service
public import HydraWebLocal.Jobsets.Definition
public import Std.Data.ExtTreeMap
import HydraFoundation.PureStep
import HydraNixApi.Nix.Path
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
  subscriberBuildKey project name epoch runId sel

private def insertOpJobset (projects : Std.ExtTreeMap String ProjectInfo compare) (p n : String) :=
  let cur := projects.getD p { name := p, displayName := p, owner := "operator" }
  let js := if cur.jobsets.contains n then cur.jobsets else cur.jobsets.push n
  projects.insert p { cur with jobsets := js }

private def removeOpJobset (projects : Std.ExtTreeMap String ProjectInfo compare) (p n : String) :=
  match projects[p]? with
  | none => projects
  | some proj => projects.insert p { proj with jobsets := proj.jobsets.filter (· != n) }

/-- Mutable overlay synchronized with `LocalService`. -/
public structure ParityStore where
  projects : Std.ExtTreeMap String ProjectInfo compare := {}
  configs : Std.ExtTreeMap (String × String) JobsetConfig lexOrd.compare := {}
  accounts : Std.ExtTreeMap String AdminAccount compare := {}
  evaluationsPaused : Bool := false
  clearedQueueCount : Nat := 0
  priorities : Std.ExtTreeMap BuildKey Int compare := {}
  cancelled : Std.ExtTreeMap BuildKey Bool compare := {}
  evaluatedByJobset : Std.ExtTreeMap (String × String) (Array (List String × Array String)) lexOrd.compare := {}
  derivationEdges : Std.ExtTreeMap String DerivationEdges compare := {}
  attemptBindings : Std.ExtTreeMap BuildKey (Array LogAttempt) compare := {}
  subscribers : Std.ExtTreeMap BuildKey (Array SubscriberEntry) compare := {}
  cancellingSubscribers : Std.HashSet BuildKey := {}
  storeDir : String := "/nix/store"

/-- Initialize parity metadata from the initial configured jobsets and store directory. -/
public def ParityStore.init (jobsets : Array Jobset) (storeDir : String := "/nix/store") : ParityStore :=
  jobsets.foldl (init := { storeDir }) fun st j =>
    let cfg : JobsetConfig := {
      project := j.project, name := j.name, enabled := j.enabled,
      description := "", source := j.source, evaluationArgs := j.evaluationArgs,
      selections := j.selections, inputs := #[], schedulingShares := 1, checkInterval := 0 }
    { st with
      projects := insertOpJobset st.projects j.project j.name
      configs := st.configs.insert (j.project, j.name) cfg }

/-- Record an evaluated job (selected or unselected) for a jobset. -/
public def ParityStore.recordEvaluated (store : ParityStore) (project name : String)
    (job : List String) (outputs : Array String) : ParityStore :=
  let key := (project, name)
  let current := store.evaluatedByJobset.getD key #[]
  let updated := match current.findIdx? (·.1 == job) with
    | some idx => current.setIfInBounds idx (job, outputs)
    | none => current.push (job, outputs)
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

private def withExistingBuild (hooks : ParityHooks) (p n e : String) (id : Nat) (sel : Selection)
    (k : BuildKey → Build → IO ParityControlResult) : IO ParityControlResult := do
  let some detail ← hooks.run p n e id | return .notFound
  let some build := findBuild? detail sel | return .notFound
  k (buildKey p n e id sel) build

private def directAndDynamicFor (st : ParityStore) (b : Build) : Array DependencyEdge × Array DependencyEdge :=
  (st.derivationEdges[b.derivationPath]?).elim (defaultDirectEdges b, #[]) fun e => (e.direct, e.dynamic)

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
      let merged := summaries.foldl (fun acc row => insertOpJobset acc row.project row.name) st.projects
      return merged.toArray.map (·.2)
    project? := some fun name summaries => do
      let liveNames := (summaries.filter (·.project == name)).map (·.name)
      match st.projects[name]? with
      | some p =>
        return some { p with jobsets := liveNames.foldl (fun js n => if js.contains n then js else js.push n) p.jobsets }
      | none =>
        return if liveNames.isEmpty then none
          else some { name, displayName := name, owner := "operator", jobsets := liveNames }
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
      let entries := activeJobsetQueueEntries ops fun row ep rid b =>
        let prio := st.priorities.getD (buildKey row.project row.name ep rid b.selection) 0
        let reason :=
          if st.evaluationsPaused then some .evaluationsPaused
          else if b.status == .pending then some .awaitingEvaluator
          else b.worker.map .awaitingWorker
        (prio, reason)
      let sorted := entries.qsort fun a b =>
        if a.priority != b.priority then a.priority > b.priority else a.runId < b.runId
      let indexed := sorted.mapIdx fun i e => { e with position := i + 1 }
      return { paused := st.evaluationsPaused, entries := indexed, workers := workersOfMachines ops.machines }
    narInfo := fun hash => do
      unless validNixStoreHash hash do return .notFound
      let some readNar := hooks.narInfoReader | return .unsupported
      for s in ← hooks.list do
        let some hist ← hooks.history s.project s.name | continue
        for h in hist.runs do
          let some ep := h.epoch | continue
          let some d ← hooks.run s.project s.name ep h.id | continue
          for b in d.run.builds do
            let some path := if b.status == .succeeded then b.outputPath else none | continue
            if storePathHash? st.storeDir path == some hash then
              return (← readNar path).elim .notFound fun obs =>
                .narInfo { obs with storeHash := hash, storePath := path }
      return .notFound
    adminStatus := do
      let accounts := st.accounts.toArray.map (·.2)
      return .adminStatus {
        evaluationsPaused := st.evaluationsPaused, accounts
        clearedQueueCount := st.clearedQueueCount }
    subscribers? := some fun p n e id sel _ _ => do
      let entries := (← store.atomically get).subscribers.getD (buildKey p n e id sel) #[]
      return BuildSubscribers.mkCanonical p n e id sel entries
  }
  defaultParityQuery src overlay query

private def runPure {α : Type} (store : Std.Mutex ParityStore)
    (step : ParityStore → α × ParityStore) : IO α :=
  Hydra.mutexRunPureStep (fun st () => (Except.ok (step st) : Except String (α × ParityStore))) store ()

/-- Apply a `ParityControl` against `store` and `hooks`. -/
public def handleParityControl (store : Std.Mutex ParityStore) (hooks : ParityHooks)
    (control : ParityControl) : IO ParityControlResult := do
  if !control.valid then return .invalid "invalid parity control parameters"
  match control with
  | .upsertProject p =>
    runPure store fun st =>
      let existing := st.projects.getD p.name { name := p.name, displayName := p.displayName }
      let updated : ProjectInfo := {
        existing with
        name := p.name, displayName := p.displayName, description := p.description
        homepage := p.homepage, owner := p.owner, visible := p.visible, enabled := p.enabled }
      (.ok s!"project {p.name} saved" 1, { st with projects := st.projects.insert p.name updated })
  | .deleteProject name =>
    let existing ← store.atomically do return (← get).projects.contains name
    match ← hooks.deleteProjectEntries name with
    | .error msg => return .conflict msg
    | .ok removed =>
      if !(existing || removed > 0) then return .notFound
      runPure store fun st =>
        (.ok s!"project {name} deleted" (max 1 removed),
          { st with projects := st.projects.erase name, configs := st.configs.filter fun k _ => k.1 != name })
  | .updateJobset cfg =>
    match ← hooks.upsertJobsetEntry cfg with
    | .error msg => return .conflict msg
    | .ok () =>
      runPure store fun st =>
        (.ok s!"jobset {cfg.project}/{cfg.name} saved" 1, { st with
          projects := insertOpJobset st.projects cfg.project cfg.name
          configs := st.configs.insert (cfg.project, cfg.name) cfg })
  | .cloneJobset req =>
    match ← hooks.cloneJobsetEntry req with
    | .error msg => return .conflict msg
    | .ok () =>
      runPure store fun st =>
        let st' := match st.configs[(req.project, req.sourceName)]? with
          | none => st
          | some src => { st with
              projects := insertOpJobset st.projects req.project req.targetName
              configs := st.configs.insert (req.project, req.targetName) { src with name := req.targetName } }
        (.ok s!"jobset {req.project}/{req.targetName} cloned from {req.sourceName}" 1, st')
  | .deleteJobset p n =>
    match ← hooks.deleteJobsetEntry p n with
    | .error msg => return .conflict msg
    | .ok () =>
      runPure store fun st =>
        (.ok s!"jobset {p}/{n} deleted" 1, { st with
          projects := removeOpJobset st.projects p n, configs := st.configs.erase (p, n) })
  | .buildControl p n e id sel action =>
    withExistingBuild hooks p n e id sel fun key _ => match action with
      | .cancel => do
        discard <| hooks.cancelBuildEntry p n e id sel
        runPure store fun st =>
          (.ok s!"build cancelled for {p}/{n} run {id}" 1, { st with cancelled := st.cancelled.insert key true })
      | .reprioritize prio =>
        runPure store fun st =>
          (.ok s!"build priority set to {prio}" 1, { st with priorities := st.priorities.insert key prio })
      | .restart => do
        if (← store.atomically get).evaluationsPaused then return .conflict "evaluations are paused"
        match ← hooks.trigger p n false with
        | .accepted runId _ | .registered runId _ _ => return .ok s!"restart triggered as run {runId}" 1
        | .unknown => return .notFound
        | .disabled => return .conflict "jobset is disabled"
        | .identityRequired => return .conflict "trigger identity required"
        | .triggerConflict => return .conflict "trigger conflict"
        | .exhausted => return .conflict "run identities exhausted"
  | .registerSubscriber p n e id sel sub owner occ =>
    withExistingBuild hooks p n e id sel fun key _ =>
      runPure store fun st =>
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
  | .withdrawSubscriberReason p n e id sel sub owner =>
    withExistingBuild hooks p n e id sel fun key build => do
      let (result, shouldCancel) ← runPure store fun st =>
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
        try discard <| hooks.cancelBuildEntry p n e id sel
        finally runPure store fun st => ((), { st with cancellingSubscribers := st.cancellingSubscribers.erase key })
      return result
  | .acknowledgeSubscriberDelivery p n e id sel sub occ receipt =>
    withExistingBuild hooks p n e id sel fun key _ =>
      runPure store fun st =>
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
    runPure store fun st =>
      (.ok s!"account {acc.username} saved" 1, { st with accounts := st.accounts.insert acc.username acc })
  | .deleteAccount username =>
    runPure store fun st =>
      if st.accounts.contains username then
        (.ok s!"account {username} deleted" 1, { st with accounts := st.accounts.erase username })
      else (.notFound, st)
  | .setEvaluationsPaused paused =>
    runPure store fun st =>
      (.ok (if paused then "evaluations paused" else "evaluations resumed") 1,
        { st with evaluationsPaused := paused })
  | .clearNonCurrentQueue =>
    let cleared ← hooks.clearNonCurrentEntries
    runPure store fun st =>
      (.ok s!"cancelled {cleared} non-current queued builds" cleared,
        { st with clearedQueueCount := st.clearedQueueCount + cleared })

end Hydra.Web.Jobsets
