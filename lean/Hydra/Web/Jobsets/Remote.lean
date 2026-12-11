import Hydra.Web.Jobsets.Recovery
import Hydra.Web.Jobsets.Sharded
import Hydra.Web.Jobsets.SQLiteMode
import Hydra.Web.Jobsets.PostgresMode
import Hydra.Web.Jobsets.Publication
import Hydra.Web.Jobsets.SharedResult
import Hydra.Web.Jobsets.EvaluationAdmission
import Hydra.Web.Jobsets.NativeWorker
import Hydra.Agent.RecoveryPostgres.RouteConfig
import Hydra.Controller.RemoteJobset
import Hydra.Controller.SharedRealization
import Hydra.Controller.PostgresJobsetRunRegistry
import Hydra.Controller.PostgresRealizationRegistration
import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Completion.Postgres
import Hydra.Completion.SQLite
import Hydra.Evaluator.Grpc.Start
import Hydra.Evaluator.Grpc

/-! Compose the configured remote evaluator and the durable realization path.
An optional shared reservation pool accounts for issued realization calls
across gateways that use one local SQLite registry. -/

namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Evaluator Hydra.Jobset
open Hydra.Evaluator.Journal (Attempt Reader Terminal)
open Hydra.Completion (GuardedStore Key)
open Hydra.Controller.RegistrationSql (SelectedIntent)

structure RemoteEvaluator where
  authority : String
  host : String
  port : Nat
  iets : Option String
  deriving FromJson

structure RemoteProfile where
  project : String
  jobset : String
  profile : String
  managedExecution : Option Bool := none
  deriving FromJson

inductive RemoteRegistry where
  | sqlite (database : System.FilePath) (executable : Option System.FilePath)
  | postgres (executable : Option System.FilePath)
      (target : Option Hydra.Agent.RecoveryPostgres.Target)
      (route : Option Hydra.Agent.RecoveryPostgres.Routing.Config)

instance : FromJson RemoteRegistry where
  fromJson? json := do
    let fields ← json.getObj?
    let executable ← (fields.get? "executable").mapM (fromJson? (α := System.FilePath))
    match ← json.getObjValAs? String "backend" with
    | "sqlite" =>
      if ["postgres", "postgresRoute"].any (fun name =>
          (fields.get? name).any (fun value => value != .null)) then
        throw "remote.registry.postgres and remote.registry.postgresRoute require a PostgreSQL registry"
      return .sqlite (← json.getObjValAs? System.FilePath "database") executable
    | "postgres" =>
      let target ← (fields.get? "postgres").mapM (fromJson? (α := Option Hydra.Agent.RecoveryPostgres.Target))
      let route ← (fields.get? "postgresRoute").mapM
        (fromJson? (α := Option Hydra.Agent.RecoveryPostgres.Routing.Config))
      if target.join.isSome && route.join.isSome then
        throw "configure either remote.registry.postgres or remote.registry.postgresRoute"
      return .postgres executable target.join route.join
    | _ => throw "expected a sqlite or postgres registry"

structure RemoteReservations where
  pool : String
  slots : Nat
  deriving FromJson

structure RemoteConfig where
  evaluator : Option RemoteEvaluator
  profiles : Array RemoteProfile := #[]
  shards : Array ShardConfig.Policy := #[]
  shardReplayReports : Option Nat := none
  registry : RemoteRegistry
  reservations : Option RemoteReservations := none
  publication : Option Publication.Config := none
  evaluationAdmission : Option EvaluationAdmission.Config := none
  realizationWorker : Option NativeWorker.Config := none

instance : FromJson RemoteConfig where
  fromJson? json := do
    let fields ← json.getObj?
    return {
      evaluator := (← (fields.get? "evaluator").mapM (fromJson? (α := Option RemoteEvaluator))).join
      profiles := (← (fields.get? "profiles").mapM fromJson?).getD #[]
      shards := (← (fields.get? "shards").mapM fromJson?).getD #[]
      shardReplayReports := (← (fields.get? "shardReplayReports").mapM (fromJson? (α := Option Nat))).join
      registry := ← json.getObjValAs? RemoteRegistry "registry"
      reservations := (← (fields.get? "reservations").mapM (fromJson? (α := Option RemoteReservations))).join
      publication := (← (fields.get? "publication").mapM (fromJson? (α := Option Publication.Config))).join
      evaluationAdmission := (← (fields.get? "evaluationAdmission").mapM
        (fromJson? (α := Option EvaluationAdmission.Config))).join
      realizationWorker := (← (fields.get? "realizationWorker").mapM
        (fromJson? (α := Option NativeWorker.Config))).join }

private abbrev TriggerRegistry := JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
private abbrev IntentRegistry := RealizationHandoff.Registry Attempt (List String) String ByteArray

private structure ReservedPublication where
  destination : Publication.Destination
  pool : SharedRealization.Pool
    (Hydra.Completion.Evidenced.Decision ByteArray) (Hydra.Completion.Evidenced.Observation ByteArray)

private structure Stores where
  triggers : TriggerRegistry
  intents : IntentRegistry
  completion : GuardedStore
  shared : Option SharedResult.Pool
  publication : Option Publication.Gateway
  reservedPublication : Option ReservedPublication
  evaluation : Option EvaluationAdmission.Pool
  worker : Option NativeWorker.Pool

private def pinnedTool (executable : Option System.FilePath) (environment : String) : IO System.FilePath := do
  let path ← match executable with
    | some path => pure path
    | none => do
      let some path ← IO.getEnv environment | throw (IO.userError s!"expected an explicit tool or {environment}")
      pure (System.FilePath.mk path)
  unless path.isAbsolute do throw (IO.userError s!"expected an absolute path for {environment}")
  return path

private def RemoteRegistry.open (config : RemoteRegistry) (tools : Tools)
    (reservations : Option RemoteReservations) (publication : Option Publication.Config)
    (evaluation : Option (EvaluationAdmission.Config × Array String))
    (worker : Option NativeWorker.Config) (managedEvaluation : Bool) : IO Stores := do
  let last := UInt64.ofNatLT (UInt64.size - 1) (by decide)
  match config with
  | .sqlite database executable =>
    let sqlite ← pinnedTool executable "HYDRA_WEB_SQLITE"
    let triggers ← SQLiteJobsetRunRegistry.openRegistry sqlite database
    let evaluation ← EvaluationAdmission.openSQLite sqlite database evaluation managedEvaluation
    let intents ← SQLiteRealizationRegistration.openRegistration sqlite database 0 last
    let completion ← Hydra.Completion.SQLite.openGuardedStore sqlite database
    if let some worker := worker then
      let some declared := reservations | throw (IO.userError "native worker dispatch requires a reservation pool")
      unless worker.movableEndpoint == some true || worker.dynamicScope.isSome do
        SQLiteMode.bind sqlite database (.nativeWorker (worker.binding tools))
      let native ← NativeWorker.openSQLite sqlite database declared.pool declared.slots.toUInt64 worker tools
      return ⟨triggers, intents, completion, none, none, none, evaluation, some native⟩
    match reservations, publication with
    | some declared, some configuration =>
      let destination ← Publication.openDestination tools configuration
      let pool ← SharedRealization.openEvidenceSQLite sqlite database declared.pool declared.slots.toUInt64
      SQLiteMode.bind sqlite database (.reservedRetained destination.binding)
      return ⟨triggers, intents, completion, none, none, some ⟨destination, pool⟩, evaluation, none⟩
    | some declared, none =>
      SQLiteMode.bind sqlite database (.sharedResult (SharedResult.binding tools))
      let shared ← SharedRealization.openEvidenceSQLite sqlite database declared.pool declared.slots.toUInt64
      return ⟨triggers, intents, completion, some shared, none, none, evaluation, none⟩
    | none, some configuration =>
      let gateway ← Publication.openGateway sqlite database tools configuration
      SQLiteMode.bind sqlite database (.retained gateway.binding)
      return ⟨triggers, intents, completion, none, some gateway, none, evaluation, none⟩
    | none, none =>
      SQLiteMode.bind sqlite database .ordinary
      return ⟨triggers, intents, completion, none, none, none, evaluation, none⟩
  | .postgres executable target routed =>
    if worker.isSome && target.isNone && routed.isNone then
      throw (IO.userError "native PostgreSQL realization requires an explicit registry service")
    if routed.isSome && worker.isNone then
      throw (IO.userError "remote.registry.postgresRoute requires native worker realization")
    if reservations.isSome && worker.isNone then
      throw (IO.userError "direct shared gateway realization requires a SQLite registry")
    if publication.isSome then throw (IO.userError "retained gateway publication requires a SQLite registry")
    if evaluation.isSome && target.isNone && routed.isNone then
      throw (IO.userError "shared PostgreSQL evaluation requires an explicit registry service or route")
    let psql ← pinnedTool executable "HYDRA_WEB_PSQL"
    let service := target.map (·.connection psql)
    let route ← routed.mapM (·.resolve psql "HYDRA_WEB_SQLITE")
    let scope := route.map (·.scope)
    let evaluationPolicy ← IO.ofExcept (EvaluationAdmission.postgresPolicy evaluation managedEvaluation scope)
    let execute := match route, service with
      | some route, _ => route.transaction
      | none, some service => service.transaction
      | none, none => Hydra.Completion.Postgres.transactionOn { cmd := psql.toString }
    let native ← worker.mapM fun worker => do
      let some declared := reservations
        | throw (IO.userError "native worker dispatch requires a reservation pool")
      if let some route := route then
        let (store, _) ← Hydra.Agent.RecoveryPostgres.Routing.openPool route declared.pool declared.slots.toUInt64
        return ← NativeWorker.openWith store worker tools
      let some service := service
        | throw (IO.userError "native PostgreSQL realization requires an explicit registry service")
      NativeWorker.openPostgres service declared.pool declared.slots.toUInt64 worker tools
    let triggers ← PostgresJobsetRunRegistry.openWith execute
    let intents ← PostgresRealizationRegistration.openWith execute 0 last
    let completion ← Hydra.Completion.Postgres.openGuardedWith execute
    let evaluation ← EvaluationAdmission.openPostgres execute evaluationPolicy
      (PostgresMode.statement (worker.map (·.binding tools)) scope evaluationPolicy.poolBinding)
    return ⟨triggers, intents, completion, none, none, none, evaluation, native⟩

private def RemoteEvaluator.endpoint (evaluator : RemoteEvaluator) : Grpc.Endpoint :=
  { host := evaluator.host, port := evaluator.port.toUInt16 }

private def configuredProfile (config : RemoteConfig) (jobset : Jobset) : IO Profiles.Profile := do
  let offered := config.profiles.filter fun profile => profile.project == jobset.project && profile.jobset == jobset.name
  let #[profile] := offered | throw (IO.userError s!"expected one remote profile for {jobset.project}/{jobset.name}")
  unless Profiles.validKey profile.profile do throw (IO.userError "invalid configured evaluation profile")
  return {
    key := profile.profile
    source := jobset.source
    evaluationArgs := jobset.evaluationArgs
    bindingDescriptor := if profile.managedExecution.getD false then some ManagedIets.profileDescriptor else none }

private structure WorkEvidence where
  derivationPath : String
  outputs : Array (String × Option String)
  originStore : Option String := none
  deriving FromJson

private def WorkEvidence.encode (report : RemoteJobset.AcceptedReport) (_ : String) : ByteArray :=
  (Json.mkObj [("derivationPath", toJson report.job.drvPath), ("outputs", toJson report.job.outputs)]).compress.toUTF8

private def WorkEvidence.decode (intent : SelectedIntent) : IO WorkEvidence := do
  let some text := String.fromUTF8? intent.evidence | throw (IO.userError "invalid registered work evidence")
  let json ← IO.ofExcept (Json.parse text)
  if (json.getObjVal? "parent").isOk then
    let report ← IO.ofExcept (ShardAuthority.Materialize.SelectedIntent.report? intent)
    let producer ← IO.ofExcept (ShardAuthority.Materialize.Report.producer report)
    let job ← IO.ofExcept (ShardAuthority.Materialize.Report.job report)
    return ⟨job.drvPath, job.outputs, some producer.originStore⟩
  let evidence : WorkEvidence ← IO.ofExcept (fromJson? json)
  return { evidence with originStore := none }

private structure BuildObservation where
  active : Bool := false
  result : Option (Except String Realized) := none

private def buildKey (key : Key) : UInt64 × UInt64 := (key.request, key.generation)

private structure RunObservation where
  attempt : Attempt
  builds : Std.HashMap (UInt64 × UInt64) BuildObservation := {}
  message : Option String := none
  reportConflict : Option String := none

private def reportConflictMessage (ordinal : Nat) (name : List String) : String :=
  s!"Conflicting evaluation report at ordinal {ordinal} for {repr name}"

private inductive Accounting where
  | pending (message : Option String := none) (retry : Bool := false)
  | rejected (message : String)
  | accounted

private structure AccountingSnapshot where
  attempt : Attempt
  source : ByteArray
  marker : Terminal IetsJournal.TerminalOutcome
  retained : Array (SelectedIntent × Key)

private def AccountingSnapshot.agrees (left right : AccountingSnapshot) : Bool :=
  left.attempt == right.attempt && left.source.data == right.source.data &&
    left.marker.reportCount == right.marker.reportCount && left.marker.outcome == right.marker.outcome &&
    decide (left.retained = right.retained)

private inductive AccountingWork where
  | checking (task : Task Accounting)
  | checked (result : Accounting)

private structure RemoteService where
  config : Config
  remote : RemoteConfig
  durable : DurableService
  stores : Stores
  runtime : Runtime
  observations : Std.Mutex (Std.HashMap Scope RunObservation)
  recovery : Recovery
  accounting : Std.Mutex (Std.HashMap Scope (AccountingSnapshot × AccountingWork))
  shardDatabase : Option (System.FilePath × System.FilePath)

private def RemoteService.note (service : RemoteService) (run : DurableReceipt)
    (update : RunObservation → RunObservation) : BaseIO Unit := service.observations.atomically do
  let records ← get
  let current := records[run.scope]?
  if current.any (fun previous => previous.attempt.invocation > run.attempt.invocation) then return
  let observed := (current.filter fun previous => previous.attempt == run.attempt).getD { attempt := run.attempt }
  set (records.insert run.scope (update observed))

private def RemoteService.noteBuild (service : RemoteService) (run : DurableReceipt) (key : Key)
    (update : BuildObservation → BuildObservation) : BaseIO Unit :=
  service.note run fun observed =>
    let key := buildKey key
    let value := update (observed.builds[key]?.getD {})
    { observed with builds := observed.builds.insert key value }

private def RemoteService.withBuildActivity (service : RemoteService) (run : DurableReceipt) (key : Key)
    (action : IO α) : IO α := do
  service.noteBuild run key ({ · with active := true, result := none })
  try action
  finally
    service.noteBuild run key ({ · with active := false })

private def RemoteService.observeBuild (service : RemoteService) (run : DurableReceipt) (key : Key)
    (action : IO (Option (Except String Realized))) : IO Unit :=
  service.withBuildActivity run key do
    if let some result ← action then service.noteBuild run key ({ · with result := some result })

private def RemoteService.unconfirmedPublication (service : RemoteService) (run : DurableReceipt)
    (key : Key) (message : String) : IO α := do
  service.noteBuild run key ({ · with result := some (.error message) })
  throw (IO.userError message)

private def RemoteService.buildUnreserved (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) : IO Unit := do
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
      match ← service.runtime.observeBundleFrom evidence.originStore admission with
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
    let realized := (← service.runtime.observeBundleFrom evidence.originStore admission).map ObservedRealization.result
    let outcome : Option Hydra.Completion.Outcome := match realized with
      | .ok _ => some .succeeded
      | .error (.failed _) => some .failed
      | .error (.unconfirmed _) => none
    if let some decision := outcome then
      let result ← store.resolve key assignment decision
      unless result == .committed || result == .alreadyCommitted do return none
    return some (realized.mapError JobsetDispatch.Failure.message)

private def RemoteService.sharedWork (service : RemoteService) (intent : SelectedIntent)
    (evidence : WorkEvidence) : PublicationDispatch.Description :=
  let output := intent.origin.selection
  ⟨evidence.derivationPath, evidence.originStore.getD service.config.tools.store, intent.ordinal,
    intent.origin.name, output, (evidence.outputs.find? (·.1 == output)).bind Prod.snd⟩

private def RemoteService.buildShared (service : RemoteService) (pool : SharedResult.Pool)
    (run : DurableReceipt) (intent : SelectedIntent) (key : Key) : IO Bool := do
  let evidence ← WorkEvidence.decode intent
  if ← IO.checkCanceled then return false
  let work := service.sharedWork intent evidence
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
    match ← service.runtime.observeBundleFrom evidence.originStore admission with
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

private def RemoteService.buildReservedPublication (service : RemoteService) (publication : ReservedPublication)
    (run : DurableReceipt) (intent : SelectedIntent) (key : Key) : IO Unit := do
  let evidence ← WorkEvidence.decode intent
  let input : Invocation := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
  let admission : Admission := ⟨input, ⟨intent.origin.name, intent.origin.selection⟩,
    ⟨evidence.derivationPath, evidence.outputs⟩⟩
  let origin := evidence.originStore.getD service.config.tools.store
  let expected := Publication.describe origin intent.ordinal admission
  let descriptor := expected.encode
  if ← IO.checkCanceled then return ()
  let lease ← match ← publication.pool.acquire key descriptor with
    | .full => throw (IO.userError "All shared realization slots are held")
    | .alreadyAccounted =>
      discard <| publication.destination.recover publication.pool key expected
      return ()
    | .acquired lease => pure lease
  service.observeBuild run key do
    match ← service.runtime.observeBundleFrom evidence.originStore admission with
    | .error failure =>
      if let .failed _ := failure then
        unless ← lease.complete .failed do return none
      return some (.error failure.message)
    | .ok realized =>
      match ← (publication.destination.propose lease origin intent.ordinal admission realized).toBaseIO with
      | .error cause => service.unconfirmedPublication run key cause.toString
      | .ok none => service.unconfirmedPublication run key "The receiving closure's current retention could not be confirmed"
      | .ok (some decision) =>
        if ← lease.complete decision then return some (.ok realized.result)
        return none

private def RemoteService.build (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) : IO Bool := do
  if let some worker := service.stores.worker then
    let evidence ← WorkEvidence.decode intent
    if ← IO.checkCanceled then return false
    service.observeBuild run key do
      unless ← worker.advance key ⟨evidence.derivationPath, evidence.outputs⟩ intent.origin.selection do
        throw (IO.userError "Native worker completion or retirement remains unconfirmed")
      return none
    return true
  if let some publication := service.stores.reservedPublication then
    service.buildReservedPublication publication run intent key
    return true
  match service.stores.shared with
  | none =>
    service.buildUnreserved run intent key
    return true
  | some pool => service.buildShared pool run intent key

private def retainedProfile (run : DurableReceipt) : IO (Profiles.Profile × String) := do
  let some raw := String.fromUTF8? run.binding.producer.journalSource
    | throw (IO.userError "invalid retained evaluator profile binding")
  let json ← IO.ofExcept (Json.parse raw)
  let executable ← IO.ofExcept (json.getObjValAs? String "executable")
  return ({
    key := run.binding.producer.profile
    source := run.binding.source
    evaluationArgs := run.binding.arguments.pop
    bindingDescriptor := (json.getObjVal? "bindingDescriptor").toOption
  }, executable)

private def RemoteService.recordAccounting (service : RemoteService) (run : DurableReceipt)
    (marker : Terminal IetsJournal.TerminalOutcome) (retained : Array (SelectedIntent × Key)) : BaseIO Unit :=
  service.accounting.atomically do
    let recorded ← get
    if let some (snapshot, work) := recorded[run.scope]? then
      if snapshot.attempt.invocation > run.attempt.invocation then return
      if let .checking task := work then
        if !(← IO.hasFinished task) then return
    let ordered := retained.qsort (fun left right => left.2.request < right.2.request)
    let snapshot := ⟨run.attempt, run.binding.producer.reportSource, marker, ordered⟩
    set (recorded.insert run.scope (snapshot, .checked .accounted))

private def awaitBuilds (tasks : Array (Task (Except IO.Error Bool))) (evaluation : Except IO.Error Unit) : IO Bool := do
  let mut failure := evaluation
  let mut complete := true
  for task in tasks do
    match ← IO.wait task with
    | .ok settled => complete := complete && settled
    | .error cause => failure := .error cause
  IO.ofExcept failure
  return complete

private def RemoteService.coordinateSingle (service : RemoteService) (run : DurableReceipt) : IO Bool := do
  let some evaluator := service.remote.evaluator | throw (IO.userError "No single evaluator is configured")
  unless run.binding.producer.authority == some evaluator.authority do
    throw (IO.userError "The run belongs to a different evaluator journal authority")
  let some operation := run.binding.producer.operation
    | throw (IO.userError "The retained run has no evaluator operation token")
  let tasks ← IO.mkRef (#[] : Array (Task (Except IO.Error Bool)))
  let confirmed ← IO.mkRef (#[] : Array (SelectedIntent × Key))
  let consumed ← (do
    let initial := run.initialMaterialization
    let (profile, executable) ← retainedProfile run
    let reader := Grpc.reader evaluator.endpoint
    let start := fun request =>
      Grpc.Start.startAttributedOn evaluator.endpoint request run.binding.producer.journalSource operation
    let endpoint := RemoteJobset.Endpoint.configured profile executable start reader (some operation)
    let reserved : Option EvaluationAdmission.Producer ← service.stores.evaluation.mapM
      fun pool => EvaluationAdmission.Pool.forRun pool evaluator.authority evaluator.endpoint run
    let observed ← service.durable.observe run
    let closedAtStart ← match observed with
    | .ok .registered =>
      if ← IO.checkCanceled then throw (IO.userError "Evaluation reconciliation was interrupted")
      match reserved with
      | some producer =>
        let .ok _ ← producer.start
          | throw (IO.userError "No matching admission of the reserved evaluation was confirmed")
      | none => do
        let .ok _ ← endpoint.begin run.binding.producer.profile initial
          | throw (IO.userError "No matching evaluation start was confirmed")
      pure false
    | .ok .boundOpen =>
      if let some producer := reserved then producer.checkOpen
      pure false
    | .ok (.sealed _) =>
      if let some producer := reserved then
        unless ← producer.observeTerminal do throw (IO.userError "The evaluator terminal marker remains unconfirmed")
      pure true
    | .error cause => throw (IO.userError s!"Cannot recover the original evaluator journal: {repr cause}")
    let (checkpoint, consumed) ← endpoint.consume initial service.stores.intents 32
      { maxIdlePolls := 1200, wait := IO.sleep 250 }
      (fun report => run.selectedOutputs report.name report.job) WorkEvidence.encode
      (onReceipt := fun intent key => do
        confirmed.modify (·.push (intent, key))
        let task ← IO.asTask (prio := .dedicated) (service.build run intent key)
        tasks.modify (·.push task))
    let settlement ← (do
      if let some producer := reserved then
        unless closedAtStart do
          unless ← producer.observeTerminal do throw (IO.userError "The evaluator terminal marker remains unconfirmed")).toBaseIO
    match consumed with
    | .ok _ => pure ()
    | .error (.materialization (.conflictingReport ordinal name)) =>
      let message := reportConflictMessage ordinal name
      service.note run fun observed => { observed with reportConflict := some message }
      throw (IO.userError message)
    | .error _ => throw (IO.userError "The retained report prefix could not be consumed completely")
    IO.ofExcept settlement
    if let some marker := checkpoint.cursor.terminal then
      service.recordAccounting run marker (← confirmed.get)).toBaseIO
  awaitBuilds (← tasks.get) consumed

private def RemoteService.coordinate (service : RemoteService) (run : DurableReceipt) : IO Bool := do
  if run.binding.producer.shards.isNone then return ← service.coordinateSingle run
  let some (sqlite, database) := service.shardDatabase
    | throw (IO.userError "No SQLite authority is configured for the retained shard plan")
  let tasks ← Std.Mutex.new (#[] : Array (Task (Except IO.Error Bool)))
  let consumed ← (Sharded.coordinate sqlite database service.stores.intents run service.stores.evaluation
    service.remote.shardReplayReports fun intent key => do
    let task ← IO.asTask (prio := .dedicated) (service.build run intent key)
    tasks.atomically (modify (·.push task))).toBaseIO
  awaitBuilds (← tasks.atomically get) consumed

private def RemoteService.reconcile (service : RemoteService) (run : DurableReceipt)
    (automatic : Bool := false) : BaseIO Bool := do
  unless run.binding.producer.operation.isSome && (run.binding.producer.shards.isSome ||
      service.remote.evaluator.any (fun evaluator => run.binding.producer.authority == some evaluator.authority)) do
    return true
  service.recovery.schedule run (fun retained => do
    service.note retained fun observed => { observed with message := none }
    match ← (service.coordinate retained).toBaseIO with
    | .ok complete => return complete
    | .error cause =>
      service.note retained fun observed => { observed with message := some cause.toString }
      return false) (automatic := automatic)

private def RemoteService.trigger (service : RemoteService) (project name : String) (force : Bool)
    (token : Option String) : IO TriggerResult := do
  let some token := token.filter (fun value => !value.trimAscii.isEmpty)
    | return .identityRequired
  match ← service.durable.register (project, name) token force with
  | .unknownJobset => return .unknown
  | .disabled => return .disabled
  | .conflict => return .triggerConflict
  | .exhausted => return .exhausted
  | .accepted receipt replayed =>
    discard <| service.reconcile receipt
    return .registered receipt.attempt.invocation.toNat replayed

private def RemoteService.list (service : RemoteService) : IO (Array Summary) :=
  service.config.jobsets.mapM fun jobset => do
    let latest ← service.durable.latest (jobset.project, jobset.name)
    return ⟨jobset.project, jobset.name, jobset.enabled, latest.map (·.attempt.invocation.toNat)⟩

private def RemoteService.evaluation (service : RemoteService) (run : DurableReceipt) :
    IO (EvaluationStatus × Option (Terminal IetsJournal.TerminalOutcome)) := do
  if run.binding.producer.shards.isSome then
    let some (sqlite, database) := service.shardDatabase
      | return (⟨.pending, some "The retained shard registry is unavailable"⟩, none)
    match ← (Sharded.evaluation sqlite database service.stores.intents run).toBaseIO with
    | .ok observation => return (observation, none)
    | .error cause => return (⟨.pending, some s!"Cannot observe the retained shard parent: {cause}"⟩, none)
  unless service.remote.evaluator.any (fun evaluator => run.binding.producer.authority == some evaluator.authority) do
    return (⟨.pending, some "The run belongs to a different evaluator journal authority"⟩, none)
  unless run.binding.producer.operation.isSome do
    return (⟨.pending, some "The retained run has no evaluator operation token"⟩, none)
  match ← (service.durable.observe run).toBaseIO with
  | .ok (.ok (.sealed terminal)) =>
    match terminal.outcome with
    | .completed => return (⟨.succeeded, none⟩, some terminal)
    | .prelaunchRejected message =>
      return (⟨.failed, some s!"Iets preparation refused: {message}"⟩, some terminal)
    | .commandFailed exit message =>
      return (⟨.failed, some s!"Iets exited with code {exit}: {message}"⟩, some terminal)
  | .ok (.ok .registered) => return (⟨.pending, some "Registered with no observed evaluator binding"⟩, none)
  | .ok (.ok .boundOpen) => return (⟨.pending, some "The evaluator journal remains open"⟩, none)
  | .ok (.error cause) => return (⟨.pending, some s!"Cannot validate evaluator journal: {repr cause}"⟩, none)
  | .error cause => return (⟨.pending, some s!"Cannot read evaluator journal: {cause}"⟩, none)

private def checkReportAccounting (reader : Reader ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome)
    (receipt : DurableReceipt) (marker : Terminal IetsJournal.TerminalOutcome)
    (retained : Array (SelectedIntent × Key)) : IO Accounting := do
  -- Replay the same acceptance and selection policy against a read-only snapshot of the registry.
  let registry : IntentRegistry := {
    observe := pure retained
    ensure := fun intent => do
      let some (previous, key) := retained.find? (fun entry => decide (entry.1.origin = intent.origin))
        | throw (IO.userError "A selected report is awaiting its durable realization registration")
      if previous.ordinal == intent.ordinal && previous.evidence.data == intent.evidence.data then
        return .registered key
      return .conflict }
  let mut checkpoint := receipt.initialMaterialization
  let mut matched := 0
  repeat
    if ← IO.checkCanceled then return .pending (some "Report accounting was interrupted") true
    let result ← (ReportMaterialization.step reader registry checkpoint 32
      (fun report => receipt.selectedOutputs report.name report.job) WorkEvidence.encode).toBaseIO
    let page ← match result with
      | .error cause => return .pending (some s!"Cannot account for the evaluator reports: {cause}") true
      | .ok (.error (.conflictingReport ordinal name)) => return .rejected (reportConflictMessage ordinal name)
      | .ok (.error (.registrationIO _ cause)) => return .pending (some cause.toString)
      | .ok (.error (.remote _)) =>
        return .pending (some "The retained evaluator reports could not be accounted for") true
      | .ok (.error _) => return .pending (some "The retained evaluator reports could not be accounted for")
      | .ok (.ok page) => pure page
    matched := matched + page.registrations.size
    if let some outcome := page.state.cursor.outcome then
      if page.state.cursor.next == marker.reportCount && outcome == marker.outcome && matched == retained.size then
        return .accounted
      return .pending (some "The retained report seal or work registrations changed during observation") true
    if page.state.cursor.next <= checkpoint.cursor.next || marker.reportCount < page.state.cursor.next then
      return .pending (some "The evaluator journal has not supplied its complete sealed prefix") true
    checkpoint := page.state

private def RemoteService.readAccounting (service : RemoteService) (receipt : DurableReceipt)
    (marker : Terminal IetsJournal.TerminalOutcome) (retained : Array (SelectedIntent × Key)) :
    BaseIO Accounting := service.accounting.atomically do
  let recorded ← get
  let expected : AccountingSnapshot := ⟨receipt.attempt, receipt.binding.producer.reportSource, marker, retained⟩
  let checking : Accounting := .pending (some "Checking the retained evaluator reports")
  let mut pending := checking
  if let some (snapshot, work) := recorded[receipt.scope]? then
    if snapshot.attempt.invocation > receipt.attempt.invocation then return checking
    let result ← match work with
      | .checked result => pure result
      | .checking task =>
        if !(← IO.hasFinished task) then return checking
        IO.wait task
    if snapshot.agrees expected then
      match result with
      | .pending _ true => pending := result
      | _ =>
        set (recorded.insert receipt.scope (snapshot, .checked result))
        return result
  if ← service.recovery.isActive receipt.attempt then return pending
  let some evaluator := service.remote.evaluator | return pending
  let task ← BaseIO.asTask (prio := .dedicated) do
    let checked ← (checkReportAccounting (IetsJournal.reader (Grpc.reader evaluator.endpoint))
      receipt marker retained).toBaseIO
    match checked with
    | .ok result => return result
    | .error cause => return .pending (some s!"Cannot account for the evaluator reports: {cause}") true
  set (recorded.insert receipt.scope (expected, .checking task))
  return pending

private def RemoteService.readUnreserved (service : RemoteService) (observed : Option RunObservation)
    (intent : SelectedIntent) (key : Key) : IO Build := do
  let evidence ← WorkEvidence.decode intent
  let localWork := observed.bind (fun run => run.builds[buildKey key]?)
  let (history, publication, historicalResult) ←
    if let some worker := service.stores.worker then do
      let (history, result) ←
        worker.observe key ⟨evidence.derivationPath, evidence.outputs⟩ intent.origin.selection
      pure (history, none, result)
    else if let some shared := service.stores.shared then do
      let (history, result) ← SharedResult.observe shared key (service.sharedWork intent evidence)
      pure (history, none, result)
    else do
      let (history, publication) ← match service.stores.publication, service.stores.reservedPublication with
        | some gateway, _ => gateway.read key
        | none, some reserved => reserved.destination.read reserved.pool.read key
        | none, none => pure (← service.stores.completion.read key, none)
      pure (history, publication, none)
  let status := match history with
    | .terminal .succeeded => Status.succeeded
    | .terminal _ => .failed
    | _ => if localWork.any (·.active) then .running else .pending
  let result := localWork.bind (·.result)
  let realized := historicalResult.or (result.bind Except.toOption)
  let message := result.bind fun value => match value with | .error cause => some cause | .ok _ => none
  return {
    selection := ⟨intent.origin.name, intent.origin.selection⟩
    status
    derivationPath := evidence.derivationPath
    outputPath := if service.stores.publication.isSome || service.stores.reservedPublication.isSome then
      publication.bind Prod.snd else realized.map (·.path)
    worker := realized.bind (·.worker)
    message
    publication := publication.map Prod.fst }

private def RemoteService.readBuild (service : RemoteService) (observed : Option RunObservation)
    (intent : SelectedIntent) (key : Key) : IO Build :=
  service.readUnreserved observed intent key

private def RemoteService.readRun (service : RemoteService) (receipt : DurableReceipt) : IO Run := do
  let observed ← service.observations.atomically do
    return ((← get)[receipt.scope]?).filter (·.attempt == receipt.attempt)
  let (evaluation, marker) ← service.evaluation receipt
  let sharded := receipt.binding.producer.shards.isSome
  let evaluation := if sharded && evaluation.status == .pending then
    { evaluation with message := (observed.bind (·.message)).or evaluation.message }
  else evaluation
  let selected := (← service.stores.intents.observe).filter (·.1.origin.attempt == receipt.attempt)
  let builds ← selected.mapM fun (intent, key) => service.readBuild observed intent key
  let accounting ← if sharded then
      pure (if evaluation.status == .succeeded || evaluation.status == .failed then .accounted
        else .pending evaluation.message)
    else match marker, observed.bind (·.reportConflict) with
      | some _, some message => pure (.rejected message)
      | some terminal, none => service.readAccounting receipt terminal selected
      | none, message => pure (.pending message)
  let missing := builds.size != receipt.binding.selections.size
  let unfinished := builds.any fun build => build.status == .pending || build.status == .running
  let failed := evaluation.status == .failed || builds.any (·.status == .failed)
  let (status, diagnostic) := match accounting with
    | .pending diagnostic _ => (Status.pending, diagnostic)
    | .rejected diagnostic => (if unfinished then Status.pending else .failed, some diagnostic)
    | .accounted =>
      let status := if unfinished then Status.pending else if failed || missing then .failed else .succeeded
      let diagnostic := if missing then some "Some selected outputs have no accepted admission" else none
      (status, diagnostic)
  let message := diagnostic.or (observed.bind (·.message))
  return ⟨receipt.attempt.invocation.toNat, receipt.binding.source, status, evaluation, builds, message⟩

private def RemoteService.read (service : RemoteService) (project name : String) : IO (Option Detail) := do
  let some jobset := service.config.jobsets.find? (fun jobset => (jobset.project, jobset.name) == (project, name))
    | return none
  let latest ← service.durable.latest (project, name)
  return some ⟨project, name, jobset.enabled, jobset.source, jobset.selections, ← latest.mapM service.readRun⟩

private def configureRemoteService (config : Config) (remote : RemoteConfig) : IO RemoteService := do
  unless config.realizationPlanner.isNone do
    throw (IO.userError "realizationPlanner currently applies to process-local direct realization")
  validateJobsets config.jobsets
  let single ← remote.evaluator.mapM fun evaluator => do
    unless !evaluator.authority.trimAscii.isEmpty && (Std.Net.IPv4Addr.ofString evaluator.host).isSome &&
        evaluator.port > 0 && evaluator.port < UInt16.size do
      throw (IO.userError "configure a remote evaluator authority, IPv4 address, and valid port")
    let executable := evaluator.iets.getD config.tools.iets
    unless (System.FilePath.mk executable).isAbsolute do
      throw (IO.userError "expected an absolute Iets executable for the remote evaluator binding")
    pure (evaluator, executable)
  let shardDatabase ← match remote.registry with
    | .sqlite database executable =>
      pure <| some (← pinnedTool executable "HYDRA_WEB_SQLITE", database)
    | .postgres .. => pure none
  unless remote.shards.isEmpty || shardDatabase.isSome do
    throw (IO.userError "static sharded evaluation requires SQLite")
  if let some worker := remote.realizationWorker then
    unless remote.reservations.isSome && remote.publication.isNone &&
        remote.shards.isEmpty && config.workers.isNone do
      throw (IO.userError "native realization requires reservations and a dedicated worker route")
    worker.validate config.tools
    if worker.movableEndpoint == some true && shardDatabase.isNone then
      throw (IO.userError "movableEndpoint requires a SQLite jobset registry")
    if worker.dynamicScope.isSome && shardDatabase.isNone then
      throw (IO.userError "dynamicScope requires a SQLite jobset registry")
  let mut plans : Std.HashMap Scope ShardConfig.Plan := {}
  for policy in remote.shards do
    let scopeId := (policy.project, policy.jobset)
    unless config.jobsets.any (fun jobset => (jobset.project, jobset.name) == scopeId) do
      throw (IO.userError "shard policy does not name a configured jobset")
    if plans.contains scopeId || remote.profiles.any (fun profile => (profile.project, profile.jobset) == scopeId) then
      throw (IO.userError "configure one evaluation policy per jobset")
    IO.ofExcept policy.plan.validate
    plans := plans.insert scopeId policy.plan
  for jobset in config.jobsets do
    unless plans.contains (jobset.project, jobset.name) do
      unless single.isSome do throw (IO.userError "a non-sharded jobset requires a configured evaluator")
      discard <| configuredProfile remote jobset
  if let some reservations := remote.reservations then
    unless !reservations.pool.trimAscii.isEmpty && 0 < reservations.slots &&
        reservations.slots < UInt64.size do
      throw (IO.userError "shared realization requires a named pool and positive uint64 slot limit")
    if config.workers.any (·.any (·.slots < reservations.slots)) then
      throw (IO.userError "the shared realization limit must fit every configured worker's limit")
  let runtime ← config.runtime
  let authorities := remote.shards.foldl (fun names policy => names ++ policy.plan.workers.map (·.authority))
    ((single.map (·.1.authority)).toList.toArray)
  let managedEvaluation := remote.profiles.any (·.managedExecution.getD false)
  if managedEvaluation && remote.evaluationAdmission.isNone then
    throw (IO.userError "managed evaluator routes require an evaluator reservation pool")
  let evaluation := remote.evaluationAdmission.map (·, authorities)
  let stores ← remote.registry.open config.tools remote.reservations remote.publication evaluation
    remote.realizationWorker managedEvaluation
  let reader : Reader ByteArray ByteArray ByteArray := match single with
    | some (evaluator, _) => Grpc.reader evaluator.endpoint
    | none => ⟨fun _ _ _ => throw (IO.userError "No single evaluator is configured")⟩
  let resolvedPlans := plans
  let durable ← openDurable config.jobsets stores.triggers reader fun jobset => do
    let operation ← IO.getRandomBytes 32
    if let some plan := resolvedPlans[(jobset.project, jobset.name)]? then
      return {
        profile := "static-shards"
        journalSource := ByteArray.empty
        operation := some operation
        shards := some plan }
    let some (evaluator, workerIets) := single | throw (IO.userError "No single evaluator is configured")
    let profile ← configuredProfile remote jobset
    return {
      profile := profile.key
      journalSource := profile.binding workerIets
      authority := some evaluator.authority
      operation := some operation
    }
  return ⟨config, remote, durable, stores, runtime,
    ← Std.Mutex.new {}, ← Recovery.create, ← Std.Mutex.new {}, shardDatabase⟩

private def RemoteService.jobsets (service : RemoteService) : Hydra.Jobset.Service :=
  ⟨service.list, service.read, service.trigger⟩

/-- A configured remote evaluator with durable triggers and guarded early realization. -/
def openRemoteService (config : Config) (remote : RemoteConfig) : IO Hydra.Jobset.Service := do
  return (← configureRemoteService config remote).jobsets

/-- Serve one gateway while revisiting retained triggers in its configured
scopes. A transient failure can delay reconciliation without changing the
original evaluation operation or recording a producer outcome. -/
def withRemoteService (config : Config) (remote : RemoteConfig)
    (use : Hydra.Jobset.Service → IO α) : IO α := do
  let service ← configureRemoteService config remote
  let scopes := config.jobsets.map fun jobset => (jobset.project, jobset.name)
  let submit := fun run => service.reconcile run (automatic := true)
  service.recovery.withPolling scopes service.durable submit (use service.jobsets)

end Hydra.Web.Jobsets
