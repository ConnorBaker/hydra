module

public import HydraWeb.Jobsets.Durable
public import HydraCompletionSQLite.Store
public import HydraNotificationsJson.BuildDecisions
public import HydraNotificationsSQLite.BuildDecisions
public import HydraSqlPostgres.Service
public import HydraNotificationsPostgres.Postgres
public import HydraRegistryApi.JobsetRunRegistry
public import HydraRegistryRealizationApi.RealizationRegistration
import all Init.System.ST
import HydraAdmission.SweepWake
import HydraNotifications.Notifications.BuildDecisions
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration

/-! Historical build decisions for ordinary jobsets. The terminal
completion, its selected intent and its original registration are retained
together. They suffice to reconstruct an outbox after any interruption.
Each subscriber covers all retained decisions in configured scopes. -/

namespace Hydra.Web.Jobsets.BuildNotifications

open Lean Hydra.Controller Hydra.Controller.Notifications

open Hydra.Controller.Notifications.BuildDecisions
open Hydra.Controller.Notifications.BuildDecisions.V1 (Pin inboxScope outboxScope)
open Hydra.Controller.Notifications.SQLite.BuildDecisions (bindSource readSource)

/-- An omitted backend selects the original SQLite configuration. A
PostgreSQL service must be selected explicitly, separately for each journal. -/
public inductive Journal where
  | sqlite (journal : SQLite.BuildDecisions.Journal)
  | postgres (target : Hydra.Sql.Postgres.ServiceTarget) (identity : String)

public instance : FromJson Journal where
  fromJson? json := do
    let fields ← json.getObj?
    match fields.getD "backend" (toJson "sqlite") with
    | .str "sqlite" => return .sqlite (← fromJson? json)
    | .str "postgres" =>
      unless fields.toList.all (fun (key, _) =>
          ["backend", "service", "serviceFile", "identity"].contains key) do
        throw "unexpected PostgreSQL notification journal field"
      return .postgres (← fromJson? json) (← json.getObjValAs? String "identity")
    | _ => throw "expected notification journal backend sqlite or postgres"

public structure Route where
  subscriber : Subscriber
  inbox : Journal

public instance : FromJson Route where
  fromJson? json := do
    unless (← json.getObj?).toList.all (fun (key, _) => ["name", "generation", "inbox"].contains key) do
      throw "expected a notification subscriber name, generation and inbox"
    return ⟨← fromJson? json, ← json.getObjValAs? Journal "inbox"⟩

/-- Scheduling is local to this gateway. Only the sender and subscriber
identities enter the durable binding. -/
public structure Config where
  sender : Journal
  subscribers : Array Route
  /-- A changed source file during a pass may shorten the next wait. -/
  wakeOnChange : Bool := false
  /-- Required for a fixed PostgreSQL source after provisioning. -/
  sourceIdentity : Option String := none

public instance : FromJson Config where
  fromJson? json := do
    let fields ← json.getObj?
    unless fields.toList.all (fun (key, _) => ["sender", "subscribers", "wakeOnChange", "sourceIdentity"].contains key) do
      throw "select the notification backend on each journal"
    return ⟨← json.getObjValAs? Journal "sender", ← json.getObjValAs? (Array Route) "subscribers",
      ← fromJson? (fields.getD "wakeOnChange" (toJson false)),
      ← (fields.get? "sourceIdentity").mapM (fromJson? (α := String))⟩

private def decode [FromJson α] (bytes : ByteArray) : IO α := do
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid retained jobset bytes")
  IO.ofExcept (Json.parse text >>= fromJson?)

/-- Each read must check the same retained history. Original registrations,
selected intents and positive terminal observations are immutable, so a scan
need not hold one snapshot across all requests. -/
public structure Source where
  history : String
  lastRequest : IO (Option UInt64)
  page : Option UInt64 → Nat → IO (Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key))
  completion : Hydra.Completion.Key → IO Hydra.Completion.Observation
  byInvocation : UInt64 → IO (Option (ByteArray × JobsetRunRegistry.Run ByteArray ByteArray))

private def sqliteSource (sqlite database : System.FilePath) (history : String) : Source :=
  let read := readSource sqlite database history
  ⟨history, SQLiteRealizationRegistration.lastRequestUsing read,
    SQLiteRealizationRegistration.pageUsing read, Hydra.Completion.SQLite.readGuardedUsing read,
    SQLiteJobsetRunRegistry.byInvocationUsing read⟩

/-- Project a selected intent from this source's page. A missing original
registration is an error even if a newer trigger exists for its jobset. -/
public def Source.project (source : Source) (scopes : Array Scope)
    (intent : RealizationHandoff.SelectedIntent) (key : Hydra.Completion.Key) :
    IO (Option (Event × Payload)) := do
  let .terminal outcome ← source.completion key | return none
  let attempt := intent.origin.attempt
  let some (bytes, run) ← source.byInvocation attempt.invocation
    | throw (IO.userError "missing original jobset registration")
  let scope : Scope ← decode bytes
  unless scopes.contains scope do return none
  let launch : LaunchBinding ← decode run.binding
  let job := intent.origin.name
  let output := intent.origin.selection
  unless run.attempt == attempt && launch.selections.any (fun s => s.name == job && s.output == output) do
    throw (IO.userError "build decision does not match original jobset attempt and selection")
  let decision := match outcome with
    | .succeeded => "success"
    | .failed => "failure"
    | .cancelled => "cancelled"
  let event : Event := {
    history := source.history, project := scope.1, jobset := scope.2, invocation := attempt.invocation.toNat
    attempt := attempt.number.toNat, request := key.request.toNat, generation := key.generation.toNat }
  return some (event, ⟨job, output, decision⟩)

private def report (message : String) : BaseIO Unit := do
  discard <| (IO.eprintln s!"hydra-web-gateway: notifications: {message}").toBaseIO

/-- Reopen the pinned history once per pass. The caller selects the
ledger scope after opening. Each adapter must also fence every operation. -/
public structure JournalAccess where
  pin : Pin
  resume : String → IO (String → Ledger)

/-- Each subscriber has an independently recoverable inbox. -/
public structure Subscription where
  subscriber : Subscriber
  inbox : JournalAccess

/-- Resolve the same packaged client for provisioning and subsequent
restarts. The operator's service file supplies the fixed writer. -/
public def postgresService (target : Hydra.Sql.Postgres.ServiceTarget) : IO Hydra.Sql.Postgres.Service := do
  let some path ← IO.getEnv "HYDRA_WEB_PSQL"
    | throw (IO.userError "expected HYDRA_WEB_PSQL for PostgreSQL notifications")
  let service := target.connection path
  service.validate
  return service

private def Journal.access (journal : Journal) (sqlite : Option System.FilePath) : IO JournalAccess := do
  match journal with
  | .sqlite localJournal =>
    let sqlite ← match sqlite with
      | some path => pure path
      | none => do
        let some path ← IO.getEnv "HYDRA_WEB_SQLITE"
          | throw (IO.userError "expected HYDRA_WEB_SQLITE for a SQLite notification journal")
        unless (System.FilePath.mk path).isAbsolute do throw (IO.userError "expected an absolute SQLite client path")
        pure (System.FilePath.mk path)
    return { pin := localJournal.pin, resume := fun identity => do
      let opened ← SQLite.resume sqlite localJournal.database identity
      return fun scope => opened.publisher scope }
  | .postgres target identity =>
    let service ← postgresService target
    return { pin := .remote "postgres" identity, resume := fun expected => do
      let opened ← Postgres.resume service expected
      return fun scope => opened.publisher scope }

private def JournalAccess.reopen (journal : JournalAccess) : IO (String → Ledger) :=
  journal.resume journal.pin.identity

-- A pass stops at its original upper bound even under continuous insertion.
-- No durable cursor can strand old pending builds or a partially recorded
-- fan-out. Read errors and conflicts are reported and retried on later passes.
private def scan (journal : JournalAccess) (subscribers : Array Subscription)
    (source : Source) (scopes : Array Scope) : IO Unit := do
  let history := source.history
  let some through ← source.lastRequest | return
  let sender ← journal.reopen
  let mut after := none
  while !(← IO.checkCanceled) do
    let page ← source.page after 32
    if page.isEmpty then return
    for (intent, key) in page do
      if (← IO.checkCanceled) || key.request > through then return
      match ← (source.project scopes intent key).toBaseIO with
      | .error e => report s!"request {key.request}: {e}"
      | .ok none => pure ()
      | .ok (some (event, payload)) =>
        for route in subscribers do
          let row := Subscribers.occurrence event route.subscriber payload
          match ← ((sender (outboxScope history route.subscriber)).record row).toBaseIO with
          | .ok .recorded | .ok .replayed => pure ()
          | .ok result => report s!"request {key.request} for {route.subscriber.name}: {repr result}"
          | .error e => report s!"request {key.request} for {route.subscriber.name}: {e}"
      if key.request == through then return
      after := some key.request

/-- Each pass opens this subscriber's pinned inbox before constructing
the receiver that checks history, subscriber and destination. -/
public def Subscription.receiver (route : Subscription) (history : String) :
    IO (Receiver (Event × Subscriber) Subscriber Payload Row) := do
  let inbox ← route.inbox.reopen
  return BuildDecisions.receiver history route.subscriber (inbox inboxScope)

public theorem Subscription.opened {route : Subscription} {history : String}
    {s t : ST.Internal.Void IO.RealWorld} {handler : Receiver (Event × Subscriber) Subscriber Payload Row} :
    route.receiver history s = .ok handler t ↔
      ∃ inbox, route.inbox.resume route.inbox.pin.identity s = .ok inbox t ∧
        handler = BuildDecisions.receiver history route.subscriber (inbox "build-decisions-v1") := by
  change EST.bind (route.inbox.resume route.inbox.pin.identity) (fun inbox state =>
    EST.Out.ok (BuildDecisions.receiver history route.subscriber
      (inbox "build-decisions-v1")) state) s = .ok handler t ↔ _
  unfold EST.bind
  cases route.inbox.resume route.inbox.pin.identity s <;> simp [eq_comm, and_comm]

private def deliver (journal : JournalAccess) (history : String) (route : Subscription) : IO Unit := do
  let sender := (← journal.reopen) (outboxScope history route.subscriber)
  let receiver ← route.receiver history
  let results ← IO.ofExcept (← reconcile sender receiver [])
  for ((event, _), result) in results do
    match result with
    | .ok .alreadyAcknowledged | .ok (.acknowledgement .recorded)
    | .ok (.acknowledgement .replayed) => pure ()
    | .ok refusal => report s!"request {event.request} for {route.subscriber.name}: {repr refusal}"
    | .error e => report s!"request {event.request} for {route.subscriber.name}: {e}"

private def poll (label : String) (source : Option System.FilePath)
    (pass : IO Unit) : BaseIO (Task Unit) :=
  BaseIO.asTask (prio := .dedicated) do
    let gate ← match source with
      | some path => SweepWake.file path
      | none => pure SweepWake.disabled
    while !(← IO.checkCanceled) do
      gate.arm
      if let .error e ← pass.toBaseIO then report s!"{label}: {e}"
      gate.wait (IO.sleep 2000)

/-- Each inbox reconciles independently of projection, producer recovery and
the other inboxes. Acknowledgement means a verified durable admission only.
The source identity is local to its registry. Retain the schema and fence
the registry and journals against replacement, copies and rollback. -/
public def runPolling (source : Source) (file : Option System.FilePath) (scopes : Array Scope)
    (sender : JournalAccess) (subscribers : Array Subscription) (wakeOnChange : Bool)
    (use : IO α) : IO α := do
  let history := source.history
  let projection ← poll "projection" (if wakeOnChange then file else none)
    (scan sender subscribers source scopes)
  let deliveries ← subscribers.mapM fun route =>
    poll route.subscriber.name (if wakeOnChange then sender.pin.file else none)
      (deliver sender history route)
  try use finally
    IO.cancel projection
    for task in deliveries do IO.cancel task

/-- Poll a local source with independently selected journals. -/
public def withPolling (sqlite database : System.FilePath) (scopes : Array Scope)
    (sender : JournalAccess) (subscribers : Array Subscription) (wakeOnChange : Bool)
    (use : IO α) : IO α := do
  let history ← bindSource sqlite database sender.pin
    (subscribers.map fun route => (route.subscriber, route.inbox.pin))
  runPolling (sqliteSource sqlite database history) (some database) scopes
    sender subscribers wakeOnChange use

public def Config.journals (config : Config) (sqlite : Option System.FilePath) :
    IO (JournalAccess × Array Subscription) := do
  let sender ← config.sender.access sqlite
  let subscribers ← config.subscribers.mapM fun route => do
    return Subscription.mk route.subscriber (← route.inbox.access sqlite)
  return (sender, subscribers)

public def Config.withPolling (config : Config) (sqlite database : System.FilePath)
    (scopes : Array Scope) (use : IO α) : IO α := do
  if config.sourceIdentity.isSome then throw (IO.userError "sourceIdentity requires PostgreSQL")
  let (sender, subscribers) ← config.journals (some sqlite)
  BuildNotifications.withPolling sqlite database scopes sender subscribers config.wakeOnChange use

end Hydra.Web.Jobsets.BuildNotifications
