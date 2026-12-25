module

public import HydraWeb.Jobsets.NotificationBinding
public import HydraWeb.Jobsets.EvaluationAdmission
public import HydraWeb.Jobsets.PostgresMode
public import HydraCompletionSQLite.Store
public import HydraCompletionPostgres.Store
public import HydraNotificationsJson.BuildDecisions
public import HydraNotificationsSQLite.BuildDecisions
public import HydraSqlPostgres.Service
public import HydraNotificationsPostgres.Postgres
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraRegistryPostgres.RealizationRegistration
import HydraAdmission.SweepWake
import HydraFoundation.Config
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
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    (Hydra.Config.fieldD fields "backend" "sqlite").andThen fun
      | "sqlite" => .sqlite <$> Hydra.Config.Validate.ofExcept (fromJson? json)
      | "postgres" =>
        Hydra.Config.rejectUnknownFields fields #["backend", "service", "serviceFile", "identity"] *>
          (.postgres <$>
            Hydra.Config.Validate.ofExcept (fromJson? json) <*>
            Hydra.Config.field fields "identity")
      | _ => .fail "expected notification journal backend sqlite or postgres"

public structure Route where
  subscriber : Subscriber
  inbox : Journal

public instance : FromJson Route where
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    Hydra.Config.rejectUnknownFields fields #["name", "generation", "inbox"] *>
      (Route.mk <$>
        Hydra.Config.Validate.ofExcept (fromJson? json) <*>
        Hydra.Config.field fields "inbox")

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
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    Hydra.Config.rejectUnknownFields fields #["sender", "subscribers", "wakeOnChange", "sourceIdentity"] *>
      (Config.mk <$>
        Hydra.Config.field fields "sender" <*>
        Hydra.Config.field fields "subscribers" <*>
        Hydra.Config.fieldD fields "wakeOnChange" false <*>
        Hydra.Config.optField fields "sourceIdentity")

private def sqliteSource (sqlite database : System.FilePath) (history : String) : Source :=
  let read := readSource sqlite database history
  ⟨history, SQLiteRealizationRegistration.lastRequestUsing read,
    SQLiteRealizationRegistration.pageUsing read, Hydra.Completion.SQLite.readGuardedUsing read,
    decodeRegistration (SQLiteJobsetRunRegistry.byInvocationUsing read)⟩

private def report (message : String) : BaseIO Unit :=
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
    (source : Source) (scopes : Array Scope) (log : String → BaseIO Unit := report) : IO Unit := do
  let history := source.history
  let some through ← source.lastRequest | return
  let sender ← journal.reopen
  let mut after := none
  while !(← IO.checkCanceled) do
    let page ← source.page after 32
    if page.isEmpty then return
    let mut decisions : Array (UInt64 × Event × Payload) := #[]
    let mut reachedEnd := false
    for (intent, key) in page do
      if (← IO.checkCanceled) || key.request > through then
        reachedEnd := true
        break
      match ← (source.project scopes intent key).toBaseIO with
      | .error e => log s!"request {key.request}: {e}"
      | .ok none => pure ()
      | .ok (some decision) =>
        let (event, payload) := decision.toV1
        decisions := decisions.push (key.request, event, payload)
      if key.request == through then
        reachedEnd := true
        break
      after := some key.request
    if !decisions.isEmpty then
      for route in subscribers do
        let rows := decisions.map fun (_, event, payload) =>
          Subscribers.occurrence event route.subscriber payload
        match ← (StoreM.recordBatch (sender (outboxScope history route.subscriber)) rows).toBaseIO with
        | .ok results =>
          for h : i in [:min decisions.size results.size] do
            have hres : i < results.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _)
            have hdec : i < decisions.size := Nat.lt_of_lt_of_le h.upper (Nat.min_le_left _ _)
            match results[i]'hres with
            | Hydra.Semantics.TwoStageLedger.Keyed.WriteResult.recorded
            | Hydra.Semantics.TwoStageLedger.Keyed.WriteResult.replayed => pure ()
            | result => log s!"request {(decisions[i]'hdec).1} for {route.subscriber.name}: {repr result}"
        | .error e =>
          log s!"batch of {rows.size} decisions for {route.subscriber.name}: {e}"
    if reachedEnd then return

/-- Each pass opens this subscriber's pinned inbox before constructing
the receiver that checks history, subscriber and destination. -/
public def Subscription.receiver (route : Subscription) (history : String) :
    IO (Receiver (Event × Subscriber) Subscriber Payload Row) := do
  let inbox ← route.inbox.reopen
  return BuildDecisions.receiver history route.subscriber (inbox inboxScope)

/-- One gateway pass for this subscriber. Reopen both pinned journals,
use the exact publisher and subscriber scope, and return every row result.
An acknowledgement error does not say whether the write committed. -/
public def Subscription.sweep (route : Subscription) (journal : JournalAccess) (history : String) :
    IO (List ((Event × Subscriber) × Except IO.Error AttemptResult)) := do
  let sender := (← journal.reopen) (outboxScope history route.subscriber)
  let receiver ← route.receiver history
  IO.ofExcept (← reconcile sender receiver [])

private def deliver (journal : JournalAccess) (history : String) (route : Subscription)
    (log : String → BaseIO Unit := report) : IO Unit := do
  let results ← route.sweep journal history
  for ((event, _), result) in results do
    match result with
    | .ok .alreadyAcknowledged | .ok (.acknowledgement .recorded)
    | .ok (.acknowledgement .replayed) => pure ()
    | .ok refusal => log s!"request {event.request} for {route.subscriber.name}: {repr refusal}"
    | .error e => log s!"request {event.request} for {route.subscriber.name}: {e}"

private def poll (label : String) (source : Option System.FilePath)
    (pass : IO Unit) (log : String → BaseIO Unit := report) : BaseIO (Task Unit) :=
  BaseIO.asTask (prio := .dedicated) do
    let gate ← match source with
      | some path => SweepWake.file path
      | none => pure SweepWake.disabled
    while !(← IO.checkCanceled) do
      gate.arm
      if let .error e ← pass.toBaseIO then log s!"{label}: {e}"
      gate.wait (IO.sleep 2000)

/-- Each inbox reconciles independently of projection, producer recovery and
the other inboxes. Acknowledgement means a verified durable admission only.
The source identity is local to its registry. Retain the schema and fence
the registry and journals against replacement, copies and rollback. -/
public def runPolling (source : Source) (file : Option System.FilePath) (scopes : Array Scope)
    (sender : JournalAccess) (subscribers : Array Subscription) (wakeOnChange : Bool)
    (use : IO α)
    (log : String → BaseIO Unit := fun message =>
      discard <| (IO.eprintln s!"hydra-web-gateway: notifications: {message}").toBaseIO) : IO α := do
  let history := source.history
  let projection ← poll "projection" (if wakeOnChange then file else none)
    (scan sender subscribers source scopes log) log
  let deliveries ← subscribers.mapM fun route =>
    poll route.subscriber.name (if wakeOnChange then sender.pin.file else none)
      (deliver sender history route log) log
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

/-! Publisher and policy checks for an ordinary fixed PostgreSQL registry. -/

/-- Observe only the ordinary completion authority selected at startup.
The publisher checks identity and roster in every transaction. Hold both
mode rows while reading the source facts, including the high water mark. -/
public def postgresSource (publisher : Postgres.Publisher)
    (policy : EvaluationAdmission.PostgresPolicy) : Source :=
  let binding := PostgresMode.bindingHex none none policy.poolBinding
  let read := fun (statement : String) => publisher.transaction s!"
    DO $policy$
    BEGIN
      PERFORM FROM hydra_web_gateway.completion_mode
        WHERE singleton AND mode = 'ordinary' AND binding = decode('{binding}', 'hex') FOR SHARE;
      IF NOT FOUND THEN RAISE EXCEPTION 'PostgreSQL notification authority changed'; END IF;
      {policy.checkMode}
    END;
    $policy$;
    {statement}" true
  ⟨publisher.identity, PostgresRealizationRegistration.lastRequestUsing read,
    PostgresRealizationRegistration.pageUsing read, Hydra.Completion.Postgres.readGuardedUsing read,
    decodeRegistration (PostgresJobsetRunRegistry.byInvocationUsing read)⟩

/-- One fixed writer and the exact roster provisioned on that writer. -/
public structure PostgresAccess where
  private mk ::
  publisher : Postgres.Publisher
  private sender : JournalAccess
  private subscribers : Array Subscription
  private wakeOnChange : Bool

private def roster (sender : JournalAccess) (routes : Array Subscription) : IO ByteArray :=
  IO.ofExcept <| BuildDecisions.V1.rosterBinding none sender.pin
    (routes.map fun route => (route.subscriber, route.inbox.pin))

/-- Provision the publisher before any gateway opens the registry. -/
public def Config.provision (config : Config) (service : Hydra.Sql.Postgres.Service) : IO String := do
  if config.sourceIdentity.isSome then throw (IO.userError "omit sourceIdentity for provisioning")
  let (sender, subscribers) ← config.journals none
  Postgres.Publisher.provision service (← roster sender subscribers)

/-- Obtain the transaction used for bootstrap and every subsequent operation. -/
public def Config.postgres (config : Config) (service : Hydra.Sql.Postgres.Service) : IO PostgresAccess := do
  let some identity := config.sourceIdentity
    | throw (IO.userError "fixed PostgreSQL notifications require sourceIdentity")
  let (sender, subscribers) ← config.journals none
  let publisher ← Postgres.Publisher.resume service identity (← roster sender subscribers)
  return ⟨publisher, sender, subscribers, config.wakeOnChange⟩

public def PostgresAccess.withPolling (access : PostgresAccess)
    (policy : EvaluationAdmission.PostgresPolicy) (scopes : Array Scope) (use : IO α) : IO α :=
  runPolling (postgresSource access.publisher policy) none scopes
    access.sender access.subscribers access.wakeOnChange use

end Hydra.Web.Jobsets.BuildNotifications
