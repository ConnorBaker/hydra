module

public import HydraJobsetApi.Service
public import Std.Data.ExtTreeMap
import HydraNixApi.Nix.Path
import Std.Data.HashSet

/-! In-memory parity state overlay for the process-local jobset gateway.
Keeps admin accounts, `pauseEvaluations`, build priorities,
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

/-- Local indexes compare the run and its selection first. Keep every scope
field, including the epoch, and compare attribute paths as segments. -/
@[expose] public def compareBuild :=
  compareLex (compareOn InputKey.id) <| compareLex (compareOn (·.selection.output)) <|
  compareLex (compareOn (·.selection.name)) <| compareLex (compareOn InputKey.project) <|
  compareLex (compareOn InputKey.name) (compareOn InputKey.epoch)

public instance : Std.TransCmp compareBuild := inferInstanceAs (Std.TransCmp (compareLex _ _))

/-- Administrative state stored with the local directory. -/
public structure ParityStore where
  accounts : Std.ExtTreeMap String AdminAccount compare := {}
  evaluationsPaused : Bool := false
  clearedQueueCount : Nat := 0
  priorities : Std.ExtTreeMap InputKey Int compareBuild := {}
  derivationEdges : Std.ExtTreeMap String DerivationEdges compare := {}
  attemptBindings : Std.ExtTreeMap InputKey (Array LogAttempt) compareBuild := {}
  subscribers : Std.ExtTreeMap InputKey (Array SubscriberEntry) compareBuild := {}
  cancellingSubscribers : Std.HashSet InputKey := {}
  storeDir : String := "/nix/store"

/-- Replace the first report for a name, appending only when absent. -/
public def EvaluatedJobs.record (jobs : EvaluatedJobs) (job : List String) (outputs : Array String) : EvaluatedJobs :=
  let r := cast rosterRep.snd jobs
  cast rosterRep.snd.symm ⟨r.val.record job outputs, .record r.property job outputs⟩

/-- Match reports against selections and latest builds from this incarnation only. -/
public def EvaluatedJobs.observe (reports : EvaluatedJobs) (detail : Detail) : Array EvaluatedJobRow := Id.run do
  let jobs := reports.toArray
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

/-- Record direct and dynamic derivation edges observed during realization. -/
public def ParityStore.recordEdges (store : ParityStore) (drvPath : String)
    (edges : DerivationEdges) : ParityStore :=
  { store with derivationEdges := store.derivationEdges.insert drvPath edges }

/-- Record an attempt binding identity for a realized build step. -/
public def ParityStore.recordAttempt (store : ParityStore)
    (key : InputKey) (id : LogAttempt) : ParityStore :=
  { store with
    attemptBindings := store.attemptBindings.alter key fun old =>
      let attempts := old.getD #[]
      some (if attempts.contains id then attempts else attempts.push id) }

/-- Extract the 32-character Nix base-32 store hash prefix from `/nix/store/<hash>-...`. -/
public def storePathHash? (storeDir path : String) : Option String := do
  let prefixDir := if storeDir.endsWith "/" then storeDir else storeDir ++ "/"
  let basename ← path.dropPrefix? prefixDir
  guard (Hydra.Store.Nix.validHashPrefix basename.toString)
  return (basename.take 32).toString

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

private def buildDeps (st : ParityStore) (key : InputKey) (b : Build) : DependencyGraph :=
  let (direct, dynamic) := directAndDynamicFor st b
  let transitive := computeTransitive st b.derivationPath (direct ++ dynamic)
  let reverseLinks := computeReverseLinks st b.derivationPath b.outputPath
  {
    key := key.parity, derivationPath := b.derivationPath, outputPath := b.outputPath
    direct, transitive, dynamic, runtimeReferences := b.outputPath.toArray, reverseLinks
  }

/-- Project an immutable snapshot. Read the subscriber table afresh after
checking its historical build. No provider call runs under the state lock. -/
public def ParityStore.overlay (st : ParityStore) (src : Reads)
    (narInfoReader : Option (String → IO (Option NarInfoObservation)))
    (subscribers : InputKey → IO (Array SubscriberEntry)) : ParityReadOverlay :=
  {
    storeDir := st.storeDir
    evaluationsPaused := pure st.evaluationsPaused
    aggregateConstituents := fun job builds => do
      let depTargets : Std.HashSet String := builds.foldl (init := {}) fun acc b =>
        if b.selection.name != job then acc else
          let (direct, dynamic) := directAndDynamicFor st b
          (direct ++ dynamic).foldl (fun s e => s.insert e.toPath) acc
      return builds.filterMap fun b => do
        guard (b.selection.name == job || depTargets.contains b.derivationPath)
        return (b.selection, some b.status)
    attemptBindings := fun key => pure (st.attemptBindings.getD key #[])
    dependencies := fun key b => pure (buildDeps st key b)
    globalQueue := fun ops => do
      let entries := activeJobsetQueueEntries ops fun key b =>
        let prio := st.priorities.getD key 0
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
      let some readNar := narInfoReader | return .unsupported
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
      return BuildSubscribers.mkCanonical key (← subscribers key)
  }

end Hydra.Web.Jobsets
