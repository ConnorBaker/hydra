module

public import HydraWeb.Jobsets.Remote.Config
public import HydraWeb.Jobsets.Remote.Stores
public import HydraWeb.Jobsets.Remote.Service

/-! Build dispatch and durable evaluation coordination for remote jobset services. -/

public section

namespace Hydra.Web.Jobsets

open Hydra.Controller Hydra.Evaluator Hydra.Jobset

open Hydra.Completion (Key)

open Hydra.Controller.RealizationHandoff (SelectedIntent)

open DurableEvaluator (reportConflictMessage)

def RemoteService.buildUnreserved (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) : IO Unit := do
  let (runtime, _) ← service.dispatcher
  let evidence ← WorkEvidence.decode intent
  let input : Invocation := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
  let admission : Admission := ⟨input, ⟨intent.origin.name, intent.origin.selection⟩,
    ⟨evidence.derivationPath, evidence.outputs⟩⟩
  if let some publication := service.stores.publication then
    let some work ← publication.acquire key admission | do
      if let some message ← publication.resume key admission then
        service.unconfirmedPublication run key message
      return ()
    return ← service.observeBuild run key do
      match ← runtime.observeBundleFrom evidence.originStore admission with
      | .ok realized =>
        if let some message ← publication.complete key admission realized then
          service.unconfirmedPublication run key message
        return some (.ok realized.result)
      | .error failure =>
        if let .failed _ := failure then
          unless ← publication.fail key work do return none
        return some (.error failure.message)
  let store := service.stores.completion
  store.reserve key
  let some assignment ← store.assign key none | return ()
  service.observeBuild run key do
    let realized := (← runtime.observeBundleFrom evidence.originStore admission).map ObservedRealization.result
    let outcome : Option Hydra.Completion.Outcome := match realized with
      | .ok _ => some .succeeded
      | .error (.failed _) => some .failed
      | .error (.unconfirmed _) => none
    if let some decision := outcome then
      let result ← store.resolve key assignment decision
      unless result == .committed || result == .alreadyCommitted do return none
    return some (realized.mapError JobsetDispatch.Failure.message)

@[expose] public def sharedWork (store : String) (intent : SelectedIntent)
    (evidence : WorkEvidence) : PublicationDispatch.Description :=
  let output := intent.origin.selection
  ⟨evidence.derivationPath, evidence.originStore.getD store, intent.ordinal,
    intent.origin.name, output, (evidence.outputs.find? (·.1 == output)).bind Prod.snd⟩

/-- Recheck the retained parent and requested output before acquiring or
recovering a direct shared grant. A work descriptor alone omits the parent. -/
@[expose] public def selectedForShared (run : DurableReceipt) (intent : SelectedIntent) (e : WorkEvidence) : Bool :=
  decide (intent.origin.attempt = run.attempt) &&
    (run.selectedOutputs intent.origin.name (e.outputs.map Prod.fst)).contains intent.origin.selection

@[expose] public def RemoteService.buildShared (service : RemoteService) (pool : SharedResult.Pool)
    (run : DurableReceipt) (intent : SelectedIntent) (key : Key) : IO Bool := do
  let (runtime, store) ← service.dispatcher
  let evidence ← WorkEvidence.decode intent
  unless selectedForShared run intent evidence do return false
  if ← IO.checkCanceled then return false
  let work := sharedWork store intent evidence
  let lease ← match ← pool.acquire key work.encode with
    | .full => throw (IO.userError "All shared realization slots are held")
    | .alreadyAccounted =>
      if let .pending ← pool.read key then return false
      unless ← SharedResult.recover pool key work do
        throw (IO.userError "The shared realization has no confirmed exact terminal receipt")
      return true
    | .acquired lease => pure lease
  service.withBuildActivity run key do
    let input : Invocation := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
    let admission : Admission := ⟨input, ⟨intent.origin.name, intent.origin.selection⟩,
      ⟨evidence.derivationPath, evidence.outputs⟩⟩
    match ← runtime.observeBundleFrom evidence.originStore admission with
    | .ok realized =>
      unless ← SharedResult.complete lease work.origin intent.ordinal admission realized do
        throw (IO.userError "The exact shared realization decision is unconfirmed")
      return true
    | .error failure =>
      -- The configured dispatcher only reports this before invoking Nix work.
      let finished ← match failure with
        | .failed _ =>
          unless ← lease.complete .failed do
            throw (IO.userError "The exact shared realization decision is unconfirmed")
          pure true
        | .unconfirmed _ => pure false
      service.noteBuild run key ({ · with result := some (.error failure.message) })
      return finished

-- A claimed launch alone must not put the evaluator attempt in the recovery
-- cache. Revisit the retained preparation without issuing another launch.

@[expose] public def RemoteService.buildReservedPublication (service : RemoteService) (publication : ReservedPublication)
    (run : DurableReceipt) (intent : SelectedIntent) (key : Key) : IO Bool := do
  let (runtime, store) ← service.dispatcher
  let evidence ← WorkEvidence.decode intent
  unless selectedForShared run intent evidence do return false
  let input : Invocation := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
  let admission : Admission := ⟨input, ⟨intent.origin.name, intent.origin.selection⟩,
    ⟨evidence.derivationPath, evidence.outputs⟩⟩
  let origin := evidence.originStore.getD store
  let expected := Publication.describe origin intent.ordinal admission
  let descriptor := expected.encode
  if ← IO.checkCanceled then return false
  let lease ← match ← publication.pool.acquire key descriptor with
    | .full => throw (IO.userError "All shared realization slots are held")
    | .alreadyAccounted =>
      return ← publication.destination.recover publication.pool key expected
    | .acquired lease => pure lease
  service.withBuildActivity run key do
    match ← runtime.observeBundleFrom evidence.originStore admission with
    | .error failure =>
      let confirmed ← match failure with
        | .failed _ =>
          unless ← lease.complete .failed do return false
          pure true
        | .unconfirmed _ => pure false
      service.noteBuild run key ({ · with result := some (.error failure.message) })
      return confirmed
    | .ok realized =>
      match ← (publication.destination.propose lease origin intent.ordinal admission realized).toBaseIO with
      | .error cause => service.unconfirmedPublication run key cause.toString
      | .ok none => service.unconfirmedPublication run key "The receiving closure's current retention could not be confirmed"
      | .ok (some decision) =>
        unless ← lease.complete decision do return false
        service.noteBuild run key ({ · with result := some (.ok realized.result) })
        return true

@[expose] public def RemoteService.build (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) : IO Bool := do
  if service.stores.worker.isSome then
    let some driver := service.stores.driver
      | throw (IO.userError "native realization requires the reconciliation controller")
    let evidence ← WorkEvidence.decode intent
    if ← IO.checkCanceled then return false
    service.observeBuild run key do
      driver.advance key ⟨evidence.derivationPath, evidence.outputs⟩ intent.origin.selection
      return none
    return true
  if let some publication := service.stores.reservedPublication then
    return ← service.buildReservedPublication publication run intent key
  match service.stores.shared with
  | none =>
    service.buildUnreserved run intent key
    return true
  | some pool => service.buildShared pool run intent key

@[expose] public def awaitBuilds (tasks : Array (Task (Except IO.Error Bool))) (evaluation : Except IO.Error Unit) : IO Bool := do
  let mut failure := evaluation
  let mut complete := true
  for task in tasks do
    match ← IO.wait task with
    | .ok settled => complete := complete && settled
    | .error cause => failure := .error cause
  IO.ofExcept failure
  return complete

/-- A worker may have claimed a launch without yet supplying its result.
Revisit only the same native grant while discovery is open. After the
consumer returns, the ordinary recovery sweep owns further retries. -/
private def RemoteService.advanceWhileOpen (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) (consuming : Std.Mutex Bool) : IO Bool := do
  if service.stores.worker.isNone then return ← service.build run intent key
  repeat
    if ← IO.checkCanceled then return false
    match ← (service.build run intent key).toBaseIO with
    | .ok result => return result
    | .error cause =>
      unless ← consuming.atomically get do throw cause
      service.noteBuild run key ({ · with result := some (.error cause.toString) })
      IO.sleep 2000
      unless ← consuming.atomically get do throw cause

def RemoteService.coordinateSingle (service : RemoteService) (run : DurableReceipt) : IO Bool := do
  let session ← service.evaluator.open run
  let tasks ← IO.mkRef (#[] : Array (Task (Except IO.Error Bool)))
  let confirmed ← IO.mkRef (#[] : Array (SelectedIntent × Key))
  let consuming ← Std.Mutex.new true
  let consumed ← (do
    let consumed ← session.coordinate service.stores.intents 32 { maxIdlePolls := 1200, wait := IO.sleep 250 }
      fun intent key => do
        confirmed.modify (·.push (intent, key))
        let task ← IO.asTask (prio := .dedicated) (service.advanceWhileOpen run intent key consuming)
        tasks.modify (·.push task)
    match consumed with
    | .ok marker => service.setAccounting run session.source marker (← confirmed.get)
    | .error (.materialization (.conflictingReport ordinal name)) =>
      let message := reportConflictMessage ordinal name
      service.note run fun observed => { observed with reportConflict := some message }
      throw (IO.userError message)
    | .error (.polling cause) => throw (IO.userError s!"Cannot recover the original evaluator journal: {repr cause}")
    | .error _ => throw (IO.userError "The retained report prefix could not be consumed completely")).toBaseIO
  consuming.atomically (set false)
  awaitBuilds (← tasks.get) consumed

private def RemoteService.coordinate (service : RemoteService) (run : DurableReceipt) : IO Bool := do
  if run.binding.producer.shards.isNone then return ← service.coordinateSingle run
  let some (sqlite, database) := service.shardDatabase
    | throw (IO.userError "No SQLite authority is configured for the retained shard plan")
  let policy := service.remote.shards.find? fun policy => (policy.project, policy.jobset) == run.scope
  let tasks ← Std.Mutex.new (#[] : Array (Task (Except IO.Error Bool)))
  let consumed ← (Sharded.coordinate sqlite database service.stores.intents run service.stores.evaluation
    service.remote.shardReplayReports (policy.map (·.plan)) (reconstructionBytes := service.remote.reconstructionBytes)
    (replacements := (policy.bind (·.replacements)).getD #[])
    fun intent key => do
      let task ← IO.asTask (prio := .dedicated) (service.build run intent key)
      tasks.atomically (modify (·.push task))).toBaseIO
  awaitBuilds (← tasks.atomically get) consumed

def RemoteService.reconcile (service : RemoteService) (run : DurableReceipt)
    (automatic : Bool := false) : BaseIO Bool := do
  if service.scheduled.isSome then return true
  unless (run.binding.producer.shards.isSome && run.binding.producer.operation.isSome) ||
      service.evaluator.available run do
    return true
  service.recovery.schedule run (fun retained => do
    service.note retained fun observed => { observed with message := none }
    match ← (service.coordinate retained).toBaseIO with
    | .ok complete => return complete
    | .error cause =>
      service.note retained fun observed => { observed with message := some cause.toString }
      return false) (automatic := automatic)

end Hydra.Web.Jobsets
