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

public def Route.subscriber (route : Route) : Subscriber := ⟨route.name, route.generation⟩

public def Journal.resume (journal : Journal) (sqlite : System.FilePath) : IO SQLite.History :=
  SQLite.resume sqlite journal.database journal.identity

-- Pin the ordered roster, including each inbox identity, before offering
-- any deliveries. Paths may change on replacement. The random publisher
-- namespace belongs to the source registry, even when two publishers
-- use the same sender file and allocate the same numeric request IDs.
public def Config.bind (config : Config) (sqlite database : System.FilePath) : IO String := do
  let mut paths := #[← Hydra.Sql.SQLite.absoluteDatabasePath database]
  let mut identities := #[]
  for journal in #[config.sender] ++ config.subscribers.map (·.inbox) do
    unless journal.database.isAbsolute && !paths.contains journal.database &&
        journal.identity.utf8ByteSize == 64 && journal.identity == journal.identity.toLower &&
        (Hydra.Sql.decodeBlob journal.identity).isSome &&
        !identities.contains journal.identity do
      throw (IO.userError "notifications require distinct absolute journal paths and pinned identities")
    paths := paths.push journal.database
    identities := identities.push journal.identity
  unless !config.subscribers.isEmpty && config.subscribers.all (fun r => !r.name.trimAscii.isEmpty) &&
      (config.subscribers.map (·.name)).toList.eraseDups.length == config.subscribers.size do
    throw (IO.userError "notifications require a nonempty roster of distinct named subscribers")
  let routes := config.subscribers.map fun r => (r.subscriber, r.inbox.identity)
  let binding := Hydra.Sql.encodeBlob (toJson (config.sender.identity, routes)).compress.toUTF8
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

private def scope := "build-decisions-v1"

public def outbox (sender : SQLite.History) (history : String) (route : Route) : Ledger :=
  sender.publisher (toJson (scope, history, route.subscriber)).compress

public def Route.receiver (route : Route) (sqlite : System.FilePath) (history : String) :
    IO (Receiver (Event × Subscriber) Subscriber Payload Row) := do
  let inbox ← route.inbox.resume sqlite
  return Notifications.BuildDecisions.receiver history route.subscriber (inbox.publisher scope)

/-- Opening the deployed receiver first resumes the pinned inbox. The guard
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
