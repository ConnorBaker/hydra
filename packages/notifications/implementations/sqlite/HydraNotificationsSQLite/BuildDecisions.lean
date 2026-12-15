module

public import HydraNotifications.Notifications.BuildDecisions
public import HydraNotificationsSQLite.SQLite
import HydraSqlSQLite.Client
import all Init.System.ST

/-! Persist the publisher namespace and ordered subscriber roster in
the source registry. Sender and inbox journals have separate histories. -/

namespace Hydra.Controller.Notifications.SQLite.BuildDecisions

open Lean Hydra.Controller.Notifications.BuildDecisions

deriving instance FromJson, ToJson for Subscriber, Event, Payload

/-- Provision once, then configure the returned identity separately. -/
public structure Journal where
  database : System.FilePath
  identity : String

public instance : FromJson Journal where
  fromJson? json := do
    let fields ← json.getObj?
    unless fields.toList.all (fun (key, _) => ["backend", "database", "identity"].contains key) &&
        fields.getD "backend" (toJson "sqlite") == toJson "sqlite" do
      throw "expected a SQLite notification journal"
    return ⟨← json.getObjValAs? System.FilePath "database", ← json.getObjValAs? String "identity"⟩

public structure Route where
  name : String
  generation : Nat
  inbox : Journal
  deriving FromJson

public structure Config where
  sender : Journal
  subscribers : Array Route
  deriving FromJson

public def Route.subscriber (route : Route) : Subscriber := ⟨route.name, route.generation⟩

public def Journal.resume (journal : Journal) (sqlite : System.FilePath) : IO SQLite.History :=
  SQLite.resume sqlite journal.database journal.identity

/-- A journal's durable identity and the local file to exclude from the
source registry, if any. Remote locations can change on replacement. -/
public inductive Pin where
  | sqlite (database : System.FilePath) (identity : String)
  | remote (provider identity : String)

public def Journal.pin (journal : Journal) : Pin :=
  .sqlite journal.database journal.identity

public def Pin.file : Pin → Option System.FilePath
  | .sqlite database _ => some database
  | .remote .. => none

public def Pin.identity : Pin → String
  | .sqlite _ id | .remote _ id => id

-- Existing SQLite histories keep their exact binding bytes. Changing the
-- provider cannot transfer authority to a copied prefix with the same id.
private def Pin.binding : Pin → String
  | .sqlite _ id => id
  | .remote provider id => provider ++ ":" ++ id

/-- Validate the sender and ordered roster and preserve the original
binding bytes across source adapters. Exclude any local registry path. -/
public def rosterBinding (database : Option System.FilePath) (sender : Pin)
    (subscribers : Array (Subscriber × Pin)) : IO ByteArray := do
  let mut paths := database.toArray
  let mut identities := #[]
  for journal in #[sender] ++ subscribers.map Prod.snd do
    if let some path := journal.file then
      unless path.isAbsolute && !paths.contains path do
        throw (IO.userError "notifications require distinct absolute journal paths and pinned identities")
      paths := paths.push path
    unless journal.identity.utf8ByteSize == 64 && journal.identity == journal.identity.toLower &&
        (Hydra.Sql.decodeBlob journal.identity).isSome &&
        !identities.contains journal.identity do
      throw (IO.userError "notifications require distinct absolute journal paths and pinned identities")
    identities := identities.push journal.identity
  unless !subscribers.isEmpty && subscribers.all (fun r => !r.1.name.trimAscii.isEmpty) &&
      (subscribers.map (·.1.name)).toList.eraseDups.length == subscribers.size do
    throw (IO.userError "notifications require a nonempty roster of distinct named subscribers")
  let routes := subscribers.map fun (sub, inbox) => (sub, inbox.binding)
  return (toJson (sender.binding, routes)).compress.toUTF8

/-- Pin the ordered roster before any delivery. The publisher namespace
belongs to the source registry, even when other publishers share a sender
and allocate the same numeric request IDs. -/
public def bindSource (sqlite database : System.FilePath) (sender : Pin)
    (subscribers : Array (Subscriber × Pin)) : IO String := do
  let binding := Hydra.Sql.encodeBlob
    (← rosterBinding (some (← Hydra.Sql.SQLite.absoluteDatabasePath database)) sender subscribers)
  let history ← Hydra.Sql.SQLite.query sqlite database s!"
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

public def Config.bind (config : Config) (sqlite database : System.FilePath) : IO String :=
  bindSource sqlite database config.sender.pin
    (config.subscribers.map fun route => (route.subscriber, route.inbox.pin))

/-- Check the publisher on the very snapshot that supplies the projected
rows. A separate path check could miss a switch for just one query. -/
public def readSource (sqlite database : System.FilePath) (history sql : String) : IO String := do
  let some identity := Hydra.Sql.decodeBlob history
    | throw (IO.userError "invalid notification source identity")
  unless identity.size == 32 do throw (IO.userError "invalid notification source identity")
  Hydra.Sql.readOnlySQLite sqlite database s!"
    PRAGMA temp_store = MEMORY;
    BEGIN;
    CREATE TEMP TABLE publisher (exact INTEGER NOT NULL CONSTRAINT notification_source CHECK (exact = 1));
    INSERT INTO publisher SELECT EXISTS (
      SELECT 1 FROM main.hydra_web_notifications WHERE singleton = 1
        AND history = X'{Hydra.Sql.encodeBlob identity}'
        AND EXISTS (SELECT 1 FROM pragma_table_list WHERE schema = 'main' AND type = 'table'
          AND strict = 1 AND name = 'hydra_web_notifications'));
    {sql}
    COMMIT;"

@[expose] public def inboxScope := "build-decisions-v1"

public def outboxScope (history : String) (subscriber : Subscriber) : String :=
  (toJson (inboxScope, history, subscriber)).compress

public def outbox (sender : SQLite.History) (history : String) (route : Route) : Ledger :=
  sender.publisher (outboxScope history route.subscriber)

public def Route.receiver (route : Route) (sqlite : System.FilePath) (history : String) :
    IO (Receiver (Event × Subscriber) Subscriber Payload Row) := do
  let inbox ← route.inbox.resume sqlite
  return Notifications.BuildDecisions.receiver history route.subscriber (inbox.publisher inboxScope)

/-- Opening the SQLite receiver first resumes the pinned inbox. The guard
uses this route's subscriber and the publisher supplied by the caller. -/
public theorem Route.opened {route : Route} {sqlite : System.FilePath} {history : String}
    {s t : ST.Internal.Void IO.RealWorld} {handler : Receiver (Event × Subscriber) Subscriber Payload Row} :
    route.receiver sqlite history s = .ok handler t ↔
      ∃ inbox, route.inbox.resume sqlite s = .ok inbox t ∧
        handler = Notifications.BuildDecisions.receiver history ⟨route.name, route.generation⟩
          (inbox.publisher "build-decisions-v1") := by
  change EST.bind (route.inbox.resume sqlite) (fun inbox state =>
    EST.Out.ok (Notifications.BuildDecisions.receiver history route.subscriber
      (inbox.publisher "build-decisions-v1")) state) s = .ok handler t ↔ _
  unfold EST.bind Route.subscriber
  cases route.inbox.resume sqlite s <;> simp [eq_comm, and_comm]

end Hydra.Controller.Notifications.SQLite.BuildDecisions
