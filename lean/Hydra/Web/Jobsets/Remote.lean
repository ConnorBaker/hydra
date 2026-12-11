import Hydra.Web.Jobsets.Durable
import Hydra.Controller.RemoteJobset
import Hydra.Controller.PostgresJobsetRunRegistry
import Hydra.Controller.PostgresRealizationRegistration
import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Completion.Postgres
import Hydra.Completion.SQLite
import Hydra.Evaluator.Grpc.Start
import Hydra.Evaluator.Grpc

/-! Compose the configured remote evaluator and the durable realization path
for one active gateway. The controller records a fresh assignment before
starting a build. A retained assignment never starts a second build. -/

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
  deriving FromJson

inductive RemoteRegistry where
  | sqlite (database : System.FilePath) (executable : Option System.FilePath)
  | postgres (executable : Option System.FilePath)

instance : FromJson RemoteRegistry where
  fromJson? json := do
    let fields ← json.getObj?
    let executable ← (fields.get? "executable").mapM (fromJson? (α := System.FilePath))
    match ← json.getObjValAs? String "backend" with
    | "sqlite" => return .sqlite (← json.getObjValAs? System.FilePath "database") executable
    | "postgres" => return .postgres executable
    | _ => throw "expected a sqlite or postgres registry"

structure RemoteConfig where
  evaluator : RemoteEvaluator
  profiles : Array RemoteProfile
  registry : RemoteRegistry
  deriving FromJson

private abbrev TriggerRegistry := JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
private abbrev IntentRegistry := RealizationHandoff.Registry Attempt (List String) String ByteArray

private structure Stores where
  triggers : TriggerRegistry
  intents : IntentRegistry
  completion : GuardedStore

private def pinnedTool (executable : Option System.FilePath) (environment : String) : IO System.FilePath := do
  let path ← match executable with
    | some path => pure path
    | none => do
      let some path ← IO.getEnv environment | throw (IO.userError s!"expected an explicit tool or {environment}")
      pure (System.FilePath.mk path)
  unless path.isAbsolute do throw (IO.userError s!"expected an absolute path for {environment}")
  return path

private def RemoteRegistry.open (config : RemoteRegistry) : IO Stores := do
  let last := UInt64.ofNatLT (UInt64.size - 1) (by decide)
  match config with
  | .sqlite database executable =>
    let sqlite ← pinnedTool executable "HYDRA_WEB_SQLITE"
    return ⟨← SQLiteJobsetRunRegistry.openRegistry sqlite database,
      ← SQLiteRealizationRegistration.openRegistration sqlite database 0 last,
      ← Hydra.Completion.SQLite.openGuardedStore sqlite database⟩
  | .postgres executable =>
    let psql ← pinnedTool executable "HYDRA_WEB_PSQL"
    return ⟨← PostgresJobsetRunRegistry.openRegistry psql,
      ← PostgresRealizationRegistration.openRegistration psql 0 last,
      ← Hydra.Completion.Postgres.openGuardedStore psql⟩

private def withChannel (evaluator : RemoteEvaluator) (action : _root_.Grpc.Channel → IO α) : IO α := do
  let channel ← _root_.Grpc.Channel.connectH2c evaluator.host evaluator.port.toUInt16
  try action channel finally channel.close

private def grpcReader (channel : _root_.Grpc.Channel) : Reader ByteArray ByteArray ByteArray :=
  ⟨fun attempt start limit => do
    let observed ← Grpc.readPage channel attempt start limit
    IO.ofExcept (observed.mapError fun error => IO.userError error.message)⟩

private def configuredProfile (config : RemoteConfig) (jobset : Jobset) : IO Profiles.Profile := do
  let offered := config.profiles.filter fun profile => profile.project == jobset.project && profile.jobset == jobset.name
  let #[profile] := offered | throw (IO.userError s!"expected one remote profile for {jobset.project}/{jobset.name}")
  unless Profiles.validKey profile.profile do throw (IO.userError "invalid configured evaluation profile")
  return ⟨profile.profile, jobset.source, jobset.evaluationArgs⟩

private structure WorkEvidence where
  derivationPath : String
  outputs : Array (String × Option String)
  deriving FromJson, ToJson

private def WorkEvidence.encode (report : RemoteJobset.AcceptedReport) (_ : String) : ByteArray :=
  (toJson (⟨report.job.drvPath, report.job.outputs⟩ : WorkEvidence)).compress.toUTF8

private def WorkEvidence.decode (intent : SelectedIntent) : IO WorkEvidence := do
  let some text := String.fromUTF8? intent.evidence | throw (IO.userError "invalid registered work evidence")
  IO.ofExcept (Json.parse text >>= fromJson?)

private structure BuildObservation where
  active : Bool := false
  result : Option (Except String Realized) := none

private def buildKey (key : Key) : UInt64 × UInt64 := (key.request, key.generation)

private structure RunObservation where
  attempt : Attempt
  builds : Std.HashMap (UInt64 × UInt64) BuildObservation := {}
  message : Option String := none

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
  workerIets : String
  durable : DurableService
  stores : Stores
  runtime : Runtime
  observations : Std.Mutex (Std.HashMap Scope RunObservation)
  tasks : Std.Mutex (Array (Attempt × Task Unit))
  accounting : Std.Mutex (Std.HashMap Scope (AccountingSnapshot × AccountingWork))

private def RemoteService.note (service : RemoteService) (run : DurableReceipt)
    (update : RunObservation → RunObservation) : BaseIO Unit := service.observations.atomically do
  let records ← get
  let current := records[run.scope]?
  if current.any (fun previous => previous.attempt.invocation > run.attempt.invocation) then return
  let observed := (current.filter fun previous => previous.attempt == run.attempt).getD { attempt := run.attempt }
  set (records.insert run.scope (update observed))

private def RemoteService.build (service : RemoteService) (run : DurableReceipt)
    (intent : SelectedIntent) (key : Key) : IO Unit := do
  let evidence ← WorkEvidence.decode intent
  let store := service.stores.completion
  store.reserve key
  let some assignment ← store.assign key none | return ()
  let observedKey := buildKey key
  -- Assign returns a fresh permit. Recovery observes an old permit without launching it again.
  service.note run fun observed => { observed with builds := observed.builds.insert observedKey { active := true } }
  try
    let input : Invocation := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
    let admission : Admission := ⟨input, ⟨intent.origin.name, intent.origin.selection⟩,
      ⟨evidence.derivationPath, evidence.outputs⟩⟩
    let realized ← (service.runtime.realize admission).toBaseIO
    let outcome : Hydra.Completion.Outcome := if realized.isOk then .succeeded else .failed
    let result ← store.resolve key assignment outcome
    if result == .committed || result == .alreadyCommitted then
      let details : BuildObservation := { result := some (realized.mapError IO.Error.toString) }
      service.note run fun observed =>
        { observed with builds := observed.builds.insert observedKey details }
  finally
    service.note run fun observed =>
      let previous := observed.builds[observedKey]?.getD {}
      { observed with builds := observed.builds.insert observedKey { previous with active := false } }

private def retainedProfile (run : DurableReceipt) : IO (Profiles.Profile × String) := do
  let some raw := String.fromUTF8? run.binding.producer.journalSource
    | throw (IO.userError "invalid retained evaluator profile binding")
  let json ← IO.ofExcept (Json.parse raw)
  let executable ← IO.ofExcept (json.getObjValAs? String "executable")
  return (⟨run.binding.producer.profile, run.binding.source, run.binding.arguments.pop⟩, executable)

private def RemoteService.recordAccounting (service : RemoteService) (run : DurableReceipt)
    (marker : Terminal IetsJournal.TerminalOutcome) (retained : Array (SelectedIntent × Key)) : BaseIO Unit :=
  service.accounting.atomically do
    let recorded ← get
    if let some (snapshot, work) := recorded[run.scope]? then
      if snapshot.attempt.invocation > run.attempt.invocation then return
      if let .checking task := work then
        if !(← IO.hasFinished task) then return
    let ordered := retained.qsort (fun left right => left.2.request < right.2.request)
    let snapshot := ⟨run.attempt, run.binding.producer.journalSource, marker, ordered⟩
    set (recorded.insert run.scope (snapshot, .checked .accounted))

private def RemoteService.coordinate (service : RemoteService) (run : DurableReceipt) : IO Unit := do
  let evaluator := service.remote.evaluator
  unless run.binding.producer.authority == some evaluator.authority do
    throw (IO.userError "The run belongs to a different evaluator journal authority")
  let tasks ← IO.mkRef (#[] : Array (Task (Except IO.Error Unit)))
  let confirmed ← IO.mkRef (#[] : Array (SelectedIntent × Key))
  let consumed ← (withChannel evaluator fun channel => do
    let initial := run.initialMaterialization
    let (profile, executable) ← retainedProfile run
    let reader := grpcReader channel
    let start := fun request => Grpc.Start.startBoundOn channel request run.binding.producer.journalSource
    let endpoint := RemoteJobset.Endpoint.configured profile executable start reader
    let observed ← service.durable.observe run
    match observed with
    | .ok .registered =>
      let some jobset := service.config.jobsets.find? (fun jobset => (jobset.project, jobset.name) == run.scope)
        | throw (IO.userError "The original jobset profile is unavailable for a new start")
      let current ← configuredProfile service.remote jobset
      let launch := RemoteJobset.Endpoint.configured current service.workerIets start reader
      let .ok _ ← launch.begin run.binding.producer.profile initial
        | throw (IO.userError "No matching evaluation start was confirmed")
    | .ok .boundOpen | .ok (.sealed _) => pure ()
    | .error cause => throw (IO.userError s!"Cannot recover the original evaluator journal: {repr cause}")
    let (checkpoint, consumed) ← endpoint.consume initial service.stores.intents 32
      { maxIdlePolls := 1200, wait := IO.sleep 250 }
      (fun report => run.selectedOutputs report.name report.job) WorkEvidence.encode
      (fun progress => do
        confirmed.modify (· ++ progress.registrations)
        for (intent, key) in progress.registrations do
          let task ← IO.asTask (prio := .dedicated) (service.build run intent key)
          tasks.modify (·.push task))
    unless consumed.isOk do throw (IO.userError "The retained report prefix could not be consumed completely")
    if let some marker := checkpoint.cursor.terminal then
      service.recordAccounting run marker (← confirmed.get)).toBaseIO
  let mut failure := consumed
  for task in ← tasks.get do
    if let .error cause ← IO.wait task then
      failure := .error cause
  IO.ofExcept failure

private def RemoteService.reconcile (service : RemoteService) (run : DurableReceipt) : BaseIO Unit :=
  service.tasks.atomically do
    let running ← (← get).filterM (fun (_, task) => return !(← IO.hasFinished task))
    if running.any (·.1 == run.attempt) then return
    let task ← BaseIO.asTask (prio := .dedicated) do
      service.note run fun observed => { observed with message := none }
      if let .error cause ← (service.coordinate run).toBaseIO then
        service.note run fun observed => { observed with message := some cause.toString }
    set (running.push (run.attempt, task))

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
    service.reconcile receipt
    return .registered receipt.attempt.invocation.toNat replayed

private def RemoteService.list (service : RemoteService) : IO (Array Summary) :=
  service.config.jobsets.mapM fun jobset => do
    let latest ← service.durable.latest (jobset.project, jobset.name)
    return ⟨jobset.project, jobset.name, jobset.enabled, latest.map (·.attempt.invocation.toNat)⟩

private def RemoteService.evaluation (service : RemoteService) (run : DurableReceipt) :
    IO (EvaluationStatus × Option (Terminal IetsJournal.TerminalOutcome)) := do
  unless run.binding.producer.authority == some service.remote.evaluator.authority do
    return (⟨.pending, some "The run belongs to a different evaluator journal authority"⟩, none)
  match ← (service.durable.observe run).toBaseIO with
  | .ok (.ok (.sealed terminal)) =>
    match terminal.outcome with
    | .completed => return (⟨.succeeded, none⟩, some terminal)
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
      | .ok (.error (.conflictingReport ordinal name)) =>
        return .rejected s!"Conflicting evaluation report at ordinal {ordinal} for {repr name}"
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
  let expected : AccountingSnapshot := ⟨receipt.attempt, receipt.binding.producer.journalSource, marker, retained⟩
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
  let coordinating ← service.tasks.atomically do
    let some (_, task) := (← get).find? (·.1 == receipt.attempt) | return false
    return !(← IO.hasFinished task)
  if coordinating then return pending
  let task ← BaseIO.asTask (prio := .dedicated) do
    let checked ← (withChannel service.remote.evaluator fun channel =>
      checkReportAccounting (IetsJournal.reader (grpcReader channel)) receipt marker retained).toBaseIO
    match checked with
    | .ok result => return result
    | .error cause => return .pending (some s!"Cannot account for the evaluator reports: {cause}") true
  set (recorded.insert receipt.scope (expected, .checking task))
  return pending

private def RemoteService.readBuild (service : RemoteService) (observed : Option RunObservation)
    (intent : SelectedIntent) (key : Key) : IO Build := do
  let evidence ← WorkEvidence.decode intent
  let localWork := observed.bind (fun run => run.builds[buildKey key]?)
  let status ← match ← service.stores.completion.read key with
    | .terminal .succeeded => pure Status.succeeded
    | .terminal _ => pure .failed
    | _ => pure (if localWork.any (·.active) then .running else .pending)
  let result := localWork.bind (·.result)
  let realized := result.bind Except.toOption
  let message := result.bind fun value => match value with | .error cause => some cause | .ok _ => none
  return {
    selection := ⟨intent.origin.name, intent.origin.selection⟩
    status
    derivationPath := evidence.derivationPath
    outputPath := realized.map (·.path)
    worker := realized.bind (·.worker)
    message }

private def RemoteService.readRun (service : RemoteService) (receipt : DurableReceipt) : IO Run := do
  let observed ← service.observations.atomically do
    return ((← get)[receipt.scope]?).filter (·.attempt == receipt.attempt)
  let (evaluation, marker) ← service.evaluation receipt
  let selected := (← service.stores.intents.observe).filter (·.1.origin.attempt == receipt.attempt)
  let builds ← selected.mapM fun (intent, key) => service.readBuild observed intent key
  let accounting ← match marker with
    | some terminal => service.readAccounting receipt terminal selected
    | none => pure (.pending none)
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

/-- A configured remote evaluator with durable triggers and guarded early realization. -/
def openRemoteService (config : Config) (remote : RemoteConfig) : IO Hydra.Jobset.Service := do
  validateJobsets config.jobsets
  let evaluator := remote.evaluator
  unless !evaluator.authority.trimAscii.isEmpty && (Std.Net.IPv4Addr.ofString evaluator.host).isSome &&
      evaluator.port > 0 && evaluator.port < UInt16.size do
    throw (IO.userError "configure a remote evaluator authority, IPv4 address, and valid port")
  let workerIets := evaluator.iets.getD config.tools.iets
  unless (System.FilePath.mk workerIets).isAbsolute do
    throw (IO.userError "expected an absolute Iets executable for the remote evaluator binding")
  for jobset in config.jobsets do
    discard <| configuredProfile remote jobset
  let runtime ← config.runtime
  let stores ← remote.registry.open
  let reader : Reader ByteArray ByteArray ByteArray := ⟨fun attempt start limit =>
    withChannel evaluator fun channel => (grpcReader channel).readPage attempt start limit⟩
  let durable ← openDurable config.jobsets stores.triggers reader fun jobset => do
    let profile ← configuredProfile remote jobset
    return ⟨profile.key, profile.binding workerIets, some evaluator.authority⟩
  let service : RemoteService := ⟨config, remote, workerIets, durable, stores, runtime,
    ← Std.Mutex.new {}, ← Std.Mutex.new #[], ← Std.Mutex.new {}⟩
  return ⟨service.list, service.read, service.trigger⟩

end Hydra.Web.Jobsets
