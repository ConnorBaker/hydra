module

public import HydraJobsetApi.Service
public import HydraWebLocal.Jobsets.Definition
public import Std.Data.ExtTreeMap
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

-- Dense ordinals preserve all occurrences, even those shadowed by an earlier row.
private structure Roster where
  first : Std.ExtTreeMap (List String) Nat compare := {}
  rows : Std.ExtTreeMap Nat (List String × Array String) compare := {}

private def Roster.seed (jobs : Array (List String × Array String)) : Roster :=
  jobs.foldl (init := {}) fun ⟨first, rows⟩ row =>
    ⟨first.insertIfNew row.1 rows.size, rows.insert rows.size row⟩

private def Roster.record (r : Roster) (job : List String) (outputs : Array String) : Roster :=
  let (pos, next) := r.first.getThenInsertIfNew? job r.rows.size
  ⟨next, r.rows.insert (pos.getD r.rows.size) (job, outputs)⟩

-- Even a client that infers the hidden carrier must justify both maps together.
private inductive Built : Roster → Prop where
  | seed (jobs) : Built (Roster.seed jobs)
  | record {r} (h : Built r) (job outputs) : Built (r.record job outputs)

private opaque rosterRep : Σ' t : Type, t = {r // Built r} := ⟨_, rfl⟩

/-- Ordered reports with a persistent first-position index. -/
public def EvaluatedJobs := rosterRep.fst

/-- Seed an arbitrary observation, including duplicate names and empty outputs. -/
public def EvaluatedJobs.ofArray (jobs : Array (List String × Array String)) : EvaluatedJobs :=
  cast rosterRep.snd.symm ⟨Roster.seed jobs, .seed jobs⟩

/-- Read in encounter order, not name order. -/
public def EvaluatedJobs.toArray (jobs : EvaluatedJobs) : Array (List String × Array String) :=
  (cast rosterRep.snd jobs).val.rows.valuesArray

/-- Mutable overlay synchronized with `LocalService`. -/
public structure ParityStore where
  projects : Std.ExtTreeMap String ProjectInfo compare := {}
  configs : Std.ExtTreeMap (String × String) JobsetConfig lexOrd.compare := {}
  accounts : Std.ExtTreeMap String AdminAccount compare := {}
  evaluationsPaused : Bool := false
  clearedQueueCount : Nat := 0
  priorities : Std.ExtTreeMap String Int compare := {}
  cancelled : Std.ExtTreeMap String Bool compare := {}
  evaluatedByJobset : Std.ExtTreeMap (String × String) EvaluatedJobs lexOrd.compare := {}
  derivationEdges : Std.ExtTreeMap String DerivationEdges compare := {}
  attemptBindings : Std.ExtTreeMap String (Array LogAttempt) compare := {}
  subscribers : Std.ExtTreeMap String (Array SubscriberEntry) compare := {}
  cancellingSubscribers : Std.HashSet String := {}
  storeDir : String := "/nix/store"

/-- Initialize parity metadata from the initial configured jobsets and store directory. -/
public def ParityStore.init (jobsets : Array Jobset) (storeDir : String := "/nix/store") : ParityStore :=
  { storeDir
    projects := (jobsets.groupByKey Jobset.project).fold (init := {}) fun acc name rows =>
      acc.insert name { name, displayName := name, owner := "operator", jobsets := (rows.map Jobset.name).distinct }
    configs := jobsets.foldl (init := {}) fun acc j => acc.insert (j.project, j.name) { j with } }

/-- Replace the first report for a name, appending only when absent. -/
public def ParityStore.recordEvaluated (store : ParityStore) (project name : String)
    (job : List String) (outputs : Array String) : ParityStore :=
  { store with evaluatedByJobset := store.evaluatedByJobset.alter (project, name) fun current =>
      let r := cast rosterRep.snd (current.getD (.ofArray #[]))
      some <| cast rosterRep.snd.symm ⟨r.val.record job outputs, .record r.property job outputs⟩ }

/-- Record direct and dynamic derivation edges observed during realization. -/
public def ParityStore.recordEdges (store : ParityStore) (drvPath : String)
    (edges : DerivationEdges) : ParityStore :=
  { store with derivationEdges := store.derivationEdges.insert drvPath edges }

/-- Record an attempt binding identity for a realized build step. -/
public def ParityStore.recordAttempt (store : ParityStore)
    (input : InputKey) (id : LogAttempt) : ParityStore :=
  let key := input.subscriberBuildKey
  let cur := store.attemptBindings.getD key #[]
  let next := if cur.contains id then cur else cur.push id
  { store with attemptBindings := store.attemptBindings.insert key next }

/-- Extract the 32-character Nix base-32 store hash prefix from `/nix/store/<hash>-...`. -/
public def storePathHash? (storeDir path : String) : Option String := do
  let prefixDir := if storeDir.endsWith "/" then storeDir else storeDir ++ "/"
  let basename ← path.dropPrefix? prefixDir
  guard (Hydra.Store.Nix.validHashPrefix basename.toString)
  return (basename.take 32).toString

/-- Read-only and mutation callbacks supplied by the enclosing service. -/
public structure ParityHooks where
  base : Service
  upsertJobsetEntry : JobsetConfig → IO (Except String Unit)
  cloneJobsetEntry : JobsetCloneRequest → IO (Except String Unit)
  deleteJobsetEntry : String → String → IO (Except String Unit)
  deleteProjectEntries : String → IO (Except String Nat)
  clearNonCurrentEntries : IO Nat
  cancelBuildEntry : String → String → String → Nat → Selection → IO Bool
  narInfoReader : Option (String → IO (Option NarInfoObservation)) := none

private def withExistingBuild (hooks : ParityHooks) (key : InputKey)
    (k : String → Build → IO ParityControlResult) : IO ParityControlResult := do
  let some (_, build) ← lookupBuild hooks.base.toReads key | return .notFound
  k key.subscriberBuildKey build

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
  let hits := fun (e : DependencyEdge) => e.toPath == drvPath || outputPath.any (· == e.toPath)
  st.derivationEdges.foldl (init := #[]) fun rev src edges =>
    if src != drvPath && (edges.direct.any hits || edges.dynamic.any hits) then rev.push src else rev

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
    (query : ParityQuery) : IO (QueryResult query.projection.Payload) := do
  let st ← store.atomically get
  let src := hooks.base.toReads
  let overlay : ParityReadOverlay := {
    storeDir := st.storeDir
    projects := st.projects
    projectOwner := "operator"
    jobsetConfig? := some fun p n => pure st.configs[(p, n)]?
    evaluationsPaused := pure st.evaluationsPaused
    evaluatedJobs? := some fun p n detail => do
      let jobs := st.evaluatedByJobset[(p, n)]?.elim #[] EvaluatedJobs.toArray
      let builds := detail.latest.elim #[] Run.builds
      let chosen := detail.selections.lookupByKey Selection.name jobs.size
      let latest := builds.lookupByKey (·.selection.name) jobs.size
      let seen := jobs.lookupByKey Prod.fst (detail.selections.size + builds.size)
      let configured := detail.selections.lookupByKey id builds.size
      let reported : Array EvaluatedJobRow := jobs.map fun (job, outs) =>
        ⟨job, outs, (chosen.get job).isSome, (latest.get job).map Build.status⟩
      let remaining := detail.selections.filter fun s => (seen.get s.name).isNone
      let extra : Array EvaluatedJobRow := builds.filterMap fun b => do
        guard ((seen.get b.selection.name).isNone && (configured.get b.selection).isNone)
        return ⟨b.selection.name, #[b.selection.output], false, some b.status⟩
      return reported ++ evaluatedSelections remaining builds ++ extra
    aggregateConstituents? := some fun _ _ job detail => do
      let builds := detail.latest.elim #[] Run.builds
      let depTargets : Std.HashSet String := builds.foldl (init := {}) fun acc b =>
        if b.selection.name != job then acc else
          let (direct, dynamic) := directAndDynamicFor st b
          (direct ++ dynamic).foldl (fun s e => s.insert e.toPath) acc
      return builds.filterMap fun b => do
        guard (b.selection.name == job || depTargets.contains b.derivationPath)
        return (b.selection, some b.status)
    attemptBindings := fun key => pure (st.attemptBindings.getD key.subscriberBuildKey #[])
    dependencies? := some fun detail sel b => pure (buildDeps st detail sel b)
    globalQueue? := some fun ops => do
      let entries := activeJobsetQueueEntries ops fun row ep rid b =>
        let prio := st.priorities.getD (InputKey.mk row.project row.name ep rid b.selection |>.subscriberBuildKey) 0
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
      for s in ← src.list do
        let some hist ← src.history s.project s.name | continue
        for h in hist.runs do
          let some ep := h.epoch | continue
          let some d ← src.run s.project s.name ep h.id | continue
          for b in d.run.builds do
            let some path := if b.status == .succeeded then b.outputPath else none | continue
            if storePathHash? st.storeDir path == some hash then
              return (← readNar path).elim .notFound fun obs =>
                .found { obs with storeHash := hash, storePath := path }
      return .notFound
    adminStatus := do
      let accounts := st.accounts.valuesArray
      return .found {
        evaluationsPaused := st.evaluationsPaused, accounts
        clearedQueueCount := st.clearedQueueCount }
    subscribers := fun key => do
      return BuildSubscribers.mkCanonical key ((← store.atomically get).subscribers.getD key.subscriberBuildKey #[])
  }
  defaultParityQuery src overlay query

/-- Apply a `ParityControl` against `store` and `hooks`. -/
public def handleParityControl (store : Std.Mutex ParityStore) (hooks : ParityHooks)
    (control : ParityControl) : IO ParityControlResult := do
  if !control.valid then return .invalid "invalid parity control parameters"
  match control with
  | .upsertProject p =>
    store.atomically <| modifyGet fun st =>
      let updated : ProjectInfo := { p with jobsets := st.projects[p.name]?.elim #[] ProjectInfo.jobsets }
      (.ok s!"project {p.name} saved" 1, { st with projects := st.projects.insert p.name updated })
  | .deleteProject name =>
    let existing ← store.atomically do return (← get).projects.contains name
    match ← hooks.deleteProjectEntries name with
    | .error msg => return .conflict msg
    | .ok removed =>
      if !(existing || removed > 0) then return .notFound
      store.atomically <| modifyGet fun st =>
        (.ok s!"project {name} deleted" (max 1 removed),
          { st with projects := st.projects.erase name, configs := st.configs.filter fun k _ => k.1 != name })
  | .updateJobset cfg =>
    match ← hooks.upsertJobsetEntry cfg with
    | .error msg => return .conflict msg
    | .ok () =>
      store.atomically <| modifyGet fun st =>
        (.ok s!"jobset {cfg.project}/{cfg.name} saved" 1, { st with
          projects := ProjectInfo.insertJobset st.projects cfg.project cfg.name (owner := "operator")
          configs := st.configs.insert (cfg.project, cfg.name) cfg })
  | .cloneJobset req =>
    match ← hooks.cloneJobsetEntry req with
    | .error msg => return .conflict msg
    | .ok () =>
      store.atomically <| modifyGet fun st =>
        let st' := match st.configs[(req.project, req.sourceName)]? with
          | none => st
          | some src => { st with
              projects := ProjectInfo.insertJobset st.projects req.project req.targetName (owner := "operator")
              configs := st.configs.insert (req.project, req.targetName) { src with name := req.targetName } }
        (.ok s!"jobset {req.project}/{req.targetName} cloned from {req.sourceName}" 1, st')
  | .deleteJobset p n =>
    match ← hooks.deleteJobsetEntry p n with
    | .error msg => return .conflict msg
    | .ok () =>
      store.atomically <| modifyGet fun st =>
        (.ok s!"jobset {p}/{n} deleted" 1, { st with
          projects := st.projects.modify p fun proj => { proj with jobsets := proj.jobsets.filter (· != n) }
          configs := st.configs.erase (p, n) })
  | .buildControl input action =>
    let ⟨p, n, e, id, sel⟩ := input
    withExistingBuild hooks input fun key _ => match action with
      | .cancel => do
        discard <| hooks.cancelBuildEntry p n e id sel
        store.atomically <| modifyGet fun st =>
          (.ok s!"build cancelled for {p}/{n} run {id}" 1, { st with cancelled := st.cancelled.insert key true })
      | .reprioritize prio =>
        store.atomically <| modifyGet fun st =>
          (.ok s!"build priority set to {prio}" 1, { st with priorities := st.priorities.insert key prio })
      | .restart => do
        if (← store.atomically get).evaluationsPaused then return .conflict "evaluations are paused"
        match ← hooks.base.trigger p n false with
        | .accepted runId _ | .registered runId _ _ => return .ok s!"restart triggered as run {runId}" 1
        | .unknown => return .notFound
        | .disabled => return .conflict "jobset is disabled"
        | .identityRequired => return .conflict "trigger identity required"
        | .triggerConflict => return .conflict "trigger conflict"
        | .exhausted => return .conflict "run identities exhausted"
  | .registerSubscriber input sub owner occ =>
    withExistingBuild hooks input fun key _ =>
      store.atomically <| modifyGet fun st =>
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
    withExistingBuild hooks input fun key build => do
      let (result, shouldCancel) ← store.atomically <| modifyGet fun st =>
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
        try discard <| hooks.cancelBuildEntry input.project input.name input.epoch input.id input.selection
        finally store.atomically <| modifyGet fun st => ((), { st with cancellingSubscribers := st.cancellingSubscribers.erase key })
      return result
  | .acknowledgeSubscriberDelivery input sub occ receipt =>
    withExistingBuild hooks input fun key _ =>
      store.atomically <| modifyGet fun st =>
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
    store.atomically <| modifyGet fun st =>
      (.ok s!"account {acc.username} saved" 1, { st with accounts := st.accounts.insert acc.username acc })
  | .deleteAccount username =>
    store.atomically <| modifyGet fun st =>
      if st.accounts.contains username then
        (.ok s!"account {username} deleted" 1, { st with accounts := st.accounts.erase username })
      else (.notFound, st)
  | .setEvaluationsPaused paused =>
    store.atomically <| modifyGet fun st =>
      (.ok (if paused then "evaluations paused" else "evaluations resumed") 1,
        { st with evaluationsPaused := paused })
  | .clearNonCurrentQueue =>
    let cleared ← hooks.clearNonCurrentEntries
    store.atomically <| modifyGet fun st =>
      (.ok s!"cancelled {cleared} non-current queued builds" cleared,
        { st with clearedQueueCount := st.clearedQueueCount + cleared })

end Hydra.Web.Jobsets
