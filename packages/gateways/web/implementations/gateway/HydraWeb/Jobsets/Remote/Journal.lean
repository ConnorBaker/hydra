module

public import HydraWeb.Jobsets.Remote.Config
import all HydraWeb.Jobsets.Remote.Config
public import HydraWeb.Jobsets.Remote.Destination
public import HydraWeb.Jobsets.DurableEvaluator
public import HydraWeb.Jobsets.NamedPublication
public import Std.Data.ExtTreeMap
import Std.Sync.Mutex

/-! Remote service state, run observations, report accounting cache, build
dispatch, and durable evaluation coordination. -/

section
public section

namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Evaluator Hydra.Jobset
open Hydra.Evaluator.Journal (Attempt Terminal)
open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open DurableEvaluator (Accounting reportConflictMessage)

/-! Remote service state, run observations, and report accounting cache. -/

structure BuildObservation where
  active : Bool := false
  result : Option (Except String Realized) := none

@[expose] public def buildKey (key : Key) : UInt64 × UInt64 := (key.request, key.generation)

private local instance {α β} [Ord α] [Ord β] : Ord (α × β) := lexOrd

structure RunObservation where
  attempt : Attempt
  builds : Std.ExtTreeMap (UInt64 × UInt64) BuildObservation lexOrd.compare := {}
  message : Option String := none
  reportConflict : Option String := none

structure AccountingSnapshot where
  grant : Option NamedQueue.EvaluationGrant
  receipt : DurableReceipt
  source : ByteArray
  marker : Terminal EvaluationOutcome
  retained : Array (SelectedIntent × Key)

def AccountingSnapshot.agrees (left right : AccountingSnapshot) : Bool :=
  left.grant == right.grant && left.receipt == right.receipt && left.source.data == right.source.data &&
    left.marker == right.marker && decide (left.retained = right.retained)

inductive AccountingWork where
  | checking (task : Task Accounting)
  | checked (result : Accounting)

private def AccountingWork.busy : AccountingWork → BaseIO Bool
  | .checking task => return !(← IO.hasFinished task)
  | .checked _ => pure false

abbrev AccountingEntry := AccountingSnapshot × AccountingWork

-- Keep reconciliation separate from replay of the two historical handles
-- in a browser comparison. Each slot owns at most one task. An unfinished
-- task stays in its slot until its result can be read.

structure AccountingCache where
  private mk ::
  latest : AccountingEntry
  historical : List AccountingEntry := []

structure RemoteService where
  private mk ::
  targets : Array Jobset
  remote : RemoteConfig
  durable : DurableService
  evaluator : DurableEvaluator.Resolver ByteArray
  stores : Stores
  scheduled : Option NamedQueue.Gateway
  direct : Option (Runtime × String)
  observations : Std.Mutex (Std.ExtTreeMap Scope RunObservation lexOrd.compare)
  recovery : Recovery
  accounting : Std.Mutex (Std.HashMap Scope AccountingCache)
  shardDatabase : Option (System.FilePath × System.FilePath)
  namedPublication : Option NamedPublication.Observer := none

def RemoteService.create (targets : Array Jobset) (remote : RemoteConfig)
    (durable : DurableService) (evaluator : DurableEvaluator.Resolver ByteArray)
    (stores : Stores) (scheduled : Option NamedQueue.Gateway)
    (direct : Option (Runtime × String))
    (observations : Std.Mutex (Std.ExtTreeMap Scope RunObservation lexOrd.compare))
    (recovery : Recovery) (accounting : Std.Mutex (Std.HashMap Scope AccountingCache))
    (shardDatabase : Option (System.FilePath × System.FilePath))
    (namedPublication : Option NamedPublication.Observer := none) : RemoteService :=
  ⟨targets, remote, durable, evaluator, stores, scheduled, direct, observations, recovery,
    accounting, shardDatabase, namedPublication⟩

def RemoteService.withoutNamedPublication (service : RemoteService) : RemoteService :=
  { service with namedPublication := none }

def RemoteService.setAccounting (service : RemoteService) (run : DurableReceipt)
    (source : ByteArray) (marker : Terminal EvaluationOutcome) (retained : Array (SelectedIntent × Key)) : BaseIO Unit :=
  service.accounting.atomically do
    let recorded ← get
    let cache : Option AccountingCache := recorded[run.scope]?
    if let some (snapshot, work) := cache.map (·.latest) then
      if snapshot.receipt.attempt.invocation > run.attempt.invocation then return
      if ← work.busy then return
    let ordered := retained.qsort (fun left right => left.2.request < right.2.request)
    let snapshot := ⟨none, run, source, marker, ordered⟩
    set (recorded.insert run.scope ⟨(snapshot, .checked .accounted), cache.elim [] AccountingCache.historical⟩)

/-- Retain the first registration for each logical origin. A replacement
producer may supply another attempt, never another name or output. -/
@[expose] def registrationAt (byOrigin : Array.KeyLookup (Hydra.Realization.Registration.Origin Attempt (List String) String) (SelectedIntent × Key))
    (parent : Option Attempt) (intent : SelectedIntent) :=
  byOrigin.get { intent.origin with attempt := parent.getD intent.origin.attempt }

/-- Replay one exact retained registration snapshot, without issuing work. -/
def checkReportAccounting (grant : Option NamedQueue.EvaluationGrant)
    (session : DurableEvaluator.Session ByteArray)
    (marker : Terminal EvaluationOutcome) (retained : Array (SelectedIntent × Key)) : IO Accounting := do
  -- Replay the same acceptance and selection policy against a read-only snapshot of the registry.
  let parent := if grant.any (·.assignment > 0) then some session.receipt.attempt else none
  let byOrigin := retained.lookupByKey (·.1.origin) retained.size
  let checkOne (intent : SelectedIntent) : IO Hydra.Realization.Registration.Result := do
    let some (previous, key) := registrationAt byOrigin parent intent
      | throw (IO.userError "A selected report is awaiting its durable realization registration")
    if previous.ordinal == intent.ordinal && previous.evidence.data == intent.evidence.data then
      return .registered key
    return .conflict
  session.account { observe := pure retained, ensure := checkOne } 32 marker retained.size

def readAccounting (accounts : Std.Mutex (Std.HashMap Scope AccountingCache))
    (recovery : Recovery) (receipt : DurableReceipt)
    (grant : Option NamedQueue.EvaluationGrant)
    (session : DurableEvaluator.Session ByteArray) (marker : Terminal EvaluationOutcome)
    (retained : Array (SelectedIntent × Key)) : BaseIO Accounting := accounts.atomically do
  let recorded ← get
  let expected : AccountingSnapshot := ⟨grant, receipt, session.source, marker, retained⟩
  let cache : Option AccountingCache := recorded[receipt.scope]?
  -- Invocation order selects a slot only. Reuse still requires the exact
  -- receipt, evaluator grant, journal binding, seal and retained work.
  let newer := cache.filter fun c => c.latest.1.receipt.attempt.invocation > receipt.attempt.invocation
  let history := cache.elim [] AccountingCache.historical
  let same := fun (entry : AccountingEntry) => entry.1.receipt.attempt == receipt.attempt
  let checking : Accounting := .pending (some "Checking the retained evaluator reports")
  let current := if newer.isSome then history.find? same else cache.map AccountingCache.latest
  -- Keep the other half of a comparison. On a miss prefer evicting the
  -- least recently used finished entry and leave live checks running.
  let mut keep := history.filter (!same ·)
  if newer.isSome then
    if let [recent, older] := keep then
      if ← older.2.busy then
        if ← recent.2.busy then return checking
        keep := [older]
      else keep := [recent]
  let save := fun (work : AccountingWork) => recorded.insert receipt.scope <|
    match newer with
    | some c => { c with historical := (expected, work) :: keep }
    | none => ⟨(expected, work), history⟩
  let mut pending := checking
  if let some (snapshot, work) := current then
    let result ← match work with
      | .checked result => pure result
      | .checking task =>
        if !(← IO.hasFinished task) then return checking
        IO.wait task
    if snapshot.agrees expected then
      match result with
      | .pending _ true => pending := result
      | _ =>
        set (save (.checked result))
        return result
  -- Recovery only records the latest attempt. An older run must be able
  -- to check its own read-only snapshot even during a recovery sweep.
  if newer.isNone then
    if ← recovery.isActive receipt.attempt then return pending
  let task ← BaseIO.asTask (prio := .dedicated) do
    let checked ← (checkReportAccounting grant session marker retained).toBaseIO
    match checked with
    | .ok result => return result
    | .error cause => return .pending (some s!"Cannot account for the evaluator reports: {cause}") true
  set (save (.checking task))
  return pending

@[expose] public def RemoteService.note (service : RemoteService) (run : DurableReceipt)
    (update : RunObservation → RunObservation) : BaseIO Unit := service.observations.atomically do
  let records ← get
  let current := records[run.scope]?
  if current.any (fun previous => previous.attempt.invocation > run.attempt.invocation) then return
  let observed := (current.filter fun previous => previous.attempt == run.attempt).getD { attempt := run.attempt }
  set (records.insert run.scope (update observed))

@[expose] public def RemoteService.noteBuild (service : RemoteService) (run : DurableReceipt) (key : Key)
    (update : BuildObservation → BuildObservation) : BaseIO Unit :=
  service.note run fun observed =>
    let key := buildKey key
    let value := update (observed.builds[key]?.getD {})
    { observed with builds := observed.builds.insert key value }

@[expose] public def RemoteService.withBuildActivity (service : RemoteService) (run : DurableReceipt) (key : Key)
    (action : IO α) : IO α := do
  service.noteBuild run key ({ · with active := true, result := none })
  try action
  finally
    service.noteBuild run key ({ · with active := false })

@[expose] public def RemoteService.observeBuild (service : RemoteService) (run : DurableReceipt) (key : Key)
    (action : IO (Option (Except String Realized))) : IO Unit :=
  service.withBuildActivity run key do
    if let some result ← action then service.noteBuild run key ({ · with result := some result })

def RemoteService.unconfirmedPublication (service : RemoteService) (run : DurableReceipt)
    (key : Key) (message : String) : IO α := do
  service.noteBuild run key ({ · with result := some (.error message) })
  throw (IO.userError message)

def RemoteService.dispatcher (service : RemoteService) : IO (Runtime × String) := do
  let some direct := service.direct | throw (IO.userError "scheduled gateways cannot dispatch builds")
  return direct

/-! Build dispatch and durable evaluation coordination for remote jobset services. -/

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
        if let some message ← work.complete realized then
          service.unconfirmedPublication run key message
        return some (.ok realized.result)
      | .error failure =>
        if let .failed _ := failure then
          unless ← work.fail do return none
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
    run.binding.selections.contains ⟨intent.origin.name, intent.origin.selection⟩ &&
    e.outputs.any (·.1 == intent.origin.selection)

@[expose] public def RemoteService.acquireShared (service : RemoteService) (pool : SharedResult.Pool)
    (run : DurableReceipt) (intent : SelectedIntent) (key : Key)
    (describe : String → WorkEvidence → Admission → String)
    (onAccounted : String → WorkEvidence → Admission → IO Bool)
    (onRealized : SharedResult.Lease → String → (admission : Admission) → ObservedRealization admission → IO Bool)
    (throwOnUnconfirmedFailure : Bool := true) :
    IO Bool := do
  let (runtime, store) ← service.dispatcher
  let evidence ← WorkEvidence.decode intent
  unless selectedForShared run intent evidence do return false
  let input : Invocation := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
  let admission : Admission := ⟨input, ⟨intent.origin.name, intent.origin.selection⟩,
    ⟨evidence.derivationPath, evidence.outputs⟩⟩
  let origin := evidence.originStore.getD store
  if ← IO.checkCanceled then return false
  let lease ← match ← pool.acquire key (describe store evidence admission) with
    | .full => throw (IO.userError "All shared realization slots are held")
    | .alreadyAccounted => return ← onAccounted store evidence admission
    | .acquired lease => pure lease
  service.withBuildActivity run key do
    match ← runtime.observeBundleFrom evidence.originStore admission with
    | .ok realized => onRealized lease origin admission realized
    | .error failure =>
      let finished ← match failure with
        | .failed _ =>
          if ← lease.complete .failed then
            pure true
          else if throwOnUnconfirmedFailure then
            throw (IO.userError "The exact shared realization decision is unconfirmed")
          else
            pure false
        | .unconfirmed _ => pure false
      service.noteBuild run key ({ · with result := some (.error failure.message) })
      return finished

@[expose] public def RemoteService.buildShared (service : RemoteService) (pool : SharedResult.Pool)
    (run : DurableReceipt) (intent : SelectedIntent) (key : Key) : IO Bool :=
  service.acquireShared pool run intent key
    (fun store evidence _ => (sharedWork store intent evidence).encode)
    (fun store evidence _ => do
      let work := sharedWork store intent evidence
      if let .pending ← pool.read key then return false
      unless ← SharedResult.recover pool key work do
        throw (IO.userError "The shared realization has no confirmed exact terminal receipt")
      return true)
    (fun lease origin admission realized => do
      unless ← SharedResult.complete lease origin intent.ordinal admission realized do
        throw (IO.userError "The exact shared realization decision is unconfirmed")
      return true)
    (throwOnUnconfirmedFailure := true)

-- A claimed launch alone must not put the evaluator attempt in the recovery
-- cache. Revisit the retained preparation without issuing another launch.

@[expose] public def RemoteService.buildReservedPublication (service : RemoteService) (publication : ReservedPublication)
    (run : DurableReceipt) (intent : SelectedIntent) (key : Key) : IO Bool :=
  service.acquireShared publication.pool run intent key
    (fun store evidence admission =>
      (Publication.describe (evidence.originStore.getD store) intent.ordinal admission).encode)
    (fun store evidence admission =>
      let expected := Publication.describe (evidence.originStore.getD store) intent.ordinal admission
      publication.destination.recover publication.pool key expected)
    (fun lease origin admission realized => do
      match ← (publication.destination.propose lease origin intent.ordinal admission realized).toBaseIO with
      | .error cause => service.unconfirmedPublication run key cause.toString
      | .ok none => service.unconfirmedPublication run key "The receiving closure's current retention could not be confirmed"
      | .ok (some decision) =>
        unless ← lease.complete decision do return false
        service.noteBuild run key ({ · with result := some (.ok realized.result) })
        return true)
    (throwOnUnconfirmedFailure := false)

@[expose] public def RemoteService.build (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) : IO Bool := do
  match service.stores.realization with
  | .native _ driver =>
    let some driver := driver
      | throw (IO.userError "native realization requires the reconciliation controller")
    let evidence ← WorkEvidence.decode intent
    if ← IO.checkCanceled then return false
    service.observeBuild run key do
      driver.advance key ⟨evidence.derivationPath, evidence.outputs⟩ intent.origin.selection
      return none
    return true
  | .reservedRetained publication =>
    service.buildReservedPublication publication run intent key
  | .shared pool =>
    service.buildShared pool run intent key
  | .ordinary | .retained _ =>
    service.buildUnreserved run intent key
    return true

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
  let consumed ← try
      (do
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
    finally
      consuming.atomically (set false)
  let spawned ← tasks.get
  try
    awaitBuilds spawned consumed
  catch err =>
    for task in spawned do
      unless ← IO.hasFinished task do IO.cancel task
    throw err

private def RemoteService.coordinate (service : RemoteService) (run : DurableReceipt) : IO Bool := do
  if run.binding.producer.shards.isNone then return ← service.coordinateSingle run
  let (sqlite, database) ← requireSome service.shardDatabase
    "No SQLite authority is configured for the retained shard plan"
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

end
