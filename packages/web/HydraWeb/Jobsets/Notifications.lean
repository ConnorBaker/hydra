module

public import HydraWeb.Jobsets.Durable
public import HydraCompletion.SQLite
import HydraRegistry.SQLiteJobsetRunRegistry
import HydraRegistry.SQLiteRealizationRegistration
import HydraNotifications.Notifications.Subscribers
import HydraNotificationsSQLite.SQLite
import HydraSql.SQLiteHistory

/-! Historical build decisions for ordinary SQLite jobsets. The terminal
completion, its selected intent and its original registration are retained
together. They suffice to reconstruct an outbox after any interruption.
Each subscriber covers all retained decisions in configured scopes. -/

namespace Hydra.Web.Jobsets.BuildNotifications

open Lean Hydra.Controller Hydra.Controller.Notifications

/-- Provision once, then configure the returned identity separately. -/
public structure Journal where
  database : System.FilePath
  identity : String
  deriving FromJson

public structure Route where
  name : String
  generation : Nat
  inbox : Journal
  deriving FromJson

public structure Config where
  sender : Journal
  subscribers : Array Route
  deriving FromJson

private structure Subscriber where
  name : String
  generation : Nat
  deriving DecidableEq, FromJson, ToJson

private def Route.subscriber (route : Route) : Subscriber := ⟨route.name, route.generation⟩

private structure Event where
  history : String
  project : String
  jobset : String
  invocation : Nat
  attempt : Nat
  request : Nat
  generation : Nat
  kind : String := "build-decision"
  deriving DecidableEq, FromJson, ToJson

private structure Payload where
  job : List String
  output : String
  decision : String
  deriving DecidableEq, FromJson, ToJson

private abbrev Row := Occurrence (Event × Subscriber) Subscriber Payload
private abbrev Ledger := Store (Event × Subscriber) Subscriber Payload Row

private def Journal.resume (journal : Journal) (sqlite : System.FilePath) : IO SQLite.History :=
  SQLite.resume sqlite journal.database journal.identity

-- Pin the ordered roster, including each inbox identity, before offering
-- any deliveries. Paths may change on replacement. The random publisher
-- namespace belongs to the source registry, even when two publishers
-- use the same sender file and allocate the same numeric request IDs.
private def Config.bind (config : Config) (sqlite database : System.FilePath) : IO String := do
  let mut paths := #[← Hydra.Completion.SQLiteHistory.absoluteDatabasePath database]
  let mut identities := #[]
  for journal in #[config.sender] ++ config.subscribers.map (·.inbox) do
    unless journal.database.isAbsolute && !paths.contains journal.database &&
        journal.identity.utf8ByteSize == 64 && journal.identity == journal.identity.toLower &&
        (Hydra.Completion.Sql.decodeBlob journal.identity).isSome &&
        !identities.contains journal.identity do
      throw (IO.userError "notifications require distinct absolute journal paths and pinned identities")
    paths := paths.push journal.database
    identities := identities.push journal.identity
  unless !config.subscribers.isEmpty && config.subscribers.all (fun r => !r.name.trimAscii.isEmpty) &&
      (config.subscribers.map (·.name)).toList.eraseDups.length == config.subscribers.size do
    throw (IO.userError "notifications require a nonempty roster of distinct named subscribers")
  let routes := config.subscribers.map fun r => (r.subscriber, r.inbox.identity)
  let binding := Hydra.Completion.Sql.encodeBlob (toJson (config.sender.identity, routes)).compress.toUTF8
  let history ← Hydra.Completion.SQLiteHistory.query sqlite database s!"
    BEGIN IMMEDIATE;
    CREATE TEMP TABLE provision AS SELECT NOT EXISTS (
      SELECT 1 FROM sqlite_schema WHERE name COLLATE NOCASE = 'hydra_web_notifications') AS fresh;
    CREATE TABLE IF NOT EXISTS hydra_web_notifications (
      singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
      history BLOB NOT NULL CHECK (length(history) = 32),
      binding BLOB NOT NULL
    ) STRICT;
    INSERT INTO hydra_web_notifications SELECT 1, randomblob(32), X'{binding}'
      FROM provision WHERE fresh;
    SELECT lower(hex(history)) FROM hydra_web_notifications
      WHERE singleton = 1 AND binding = X'{binding}'
        AND EXISTS (SELECT 1 FROM pragma_table_list WHERE schema = 'main' AND type = 'table'
          AND strict = 1 AND name = 'hydra_web_notifications');
    COMMIT;"
  unless history.utf8ByteSize == 64 do
    throw (IO.userError "notifications require the original sender and subscriber roster")
  return history

private def outbox (sender : SQLite.History) (history : String) (route : Route) : Ledger :=
  sender.publisher (toJson ("build-decisions-v1", history, route.subscriber)).compress

private def decode [FromJson α] (bytes : ByteArray) : IO α := do
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid retained jobset bytes")
  IO.ofExcept (Json.parse text >>= fromJson?)

private def project (sqlite database : System.FilePath) (scopes : Array Scope)
    (completion : Hydra.Completion.GuardedStore) (history : String)
    (intent : SQLiteRealizationRegistration.SelectedIntent) (key : Hydra.Completion.Key) :
    IO (Option (Event × Payload)) := do
  let .terminal outcome ← completion.read key | return none
  let attempt := intent.origin.attempt
  let some (bytes, run) ← SQLiteJobsetRunRegistry.byInvocation sqlite database attempt.invocation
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
    history, project := scope.1, jobset := scope.2, invocation := attempt.invocation.toNat
    attempt := attempt.number.toNat, request := key.request.toNat, generation := key.generation.toNat }
  return some (event, ⟨job, output, decision⟩)

private def report (message : String) : BaseIO Unit := do
  discard <| (IO.eprintln s!"hydra-web-gateway: notifications: {message}").toBaseIO

-- A pass stops at its original upper bound even under continuous insertion.
-- No durable cursor can strand old pending builds or a partially recorded
-- fan-out. Read errors and conflicts are reported and retried on later passes.
private def scan (config : Config) (sqlite database : System.FilePath) (scopes : Array Scope)
    (completion : Hydra.Completion.GuardedStore) (history : String) : IO Unit := do
  let some through ← SQLiteRealizationRegistration.lastRequest sqlite database | return
  let sender ← config.sender.resume sqlite
  let mut after := none
  while !(← IO.checkCanceled) do
    let page ← SQLiteRealizationRegistration.page sqlite database after 32
    if page.isEmpty then return
    for (intent, key) in page do
      if (← IO.checkCanceled) || key.request > through then return
      match ← (project sqlite database scopes completion history intent key).toBaseIO with
      | .error e => report s!"request {key.request}: {e}"
      | .ok none => pure ()
      | .ok (some (event, payload)) =>
        for route in config.subscribers do
          let row := Subscribers.occurrence event route.subscriber payload
          match ← ((outbox sender history route).record row).toBaseIO with
          | .ok .recorded | .ok .replayed => pure ()
          | .ok result => report s!"request {key.request} for {route.name}: {repr result}"
          | .error e => report s!"request {key.request} for {route.name}: {e}"
      if key.request == through then return
      after := some key.request

private def deliver (sqlite : System.FilePath) (journal : Journal) (history : String)
    (route : Route) : IO Unit := do
  let sender := outbox (← journal.resume sqlite) history route
  let inbox : Ledger := (← route.inbox.resume sqlite).publisher "build-decisions-v1"
  let receiver := Subscribers.receiver (fun _ => inbox)
  let checked := { receiver with
    deliver := fun row =>
      if row.id.1.history == history && row.id.2 == route.subscriber then receiver.deliver row
      else pure none }
  let results ← IO.ofExcept (← reconcile sender checked [])
  for ((event, _), result) in results do
    match result with
    | .ok .alreadyAcknowledged | .ok (.acknowledgement .recorded)
    | .ok (.acknowledgement .replayed) => pure ()
    | .ok refusal => report s!"request {event.request} for {route.name}: {repr refusal}"
    | .error e => report s!"request {event.request} for {route.name}: {e}"

private def poll (label : String) (pass : IO Unit) : BaseIO (Task Unit) :=
  BaseIO.asTask (prio := .dedicated) do
    while !(← IO.checkCanceled) do
      if let .error e ← pass.toBaseIO then report s!"{label}: {e}"
      IO.sleep 2000

/-- Each inbox reconciles independently of projection, producer recovery and
the other inboxes. Acknowledgement means a verified durable admission only.
The source identity is local to its registry. Retain the schema and fence
the registry and journals against replacement, copies and rollback. -/
public def Config.withPolling (config : Config) (sqlite database : System.FilePath)
    (scopes : Array Scope) (completion : Hydra.Completion.GuardedStore) (use : IO α) : IO α := do
  let history ← config.bind sqlite database
  let projection ← poll "projection" (scan config sqlite database scopes completion history)
  let deliveries ← config.subscribers.mapM fun route =>
    poll route.name (deliver sqlite config.sender history route)
  try use finally
    IO.cancel projection
    for task in deliveries do IO.cancel task

end Hydra.Web.Jobsets.BuildNotifications
