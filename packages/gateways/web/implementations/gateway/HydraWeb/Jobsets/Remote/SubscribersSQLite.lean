module

public import HydraJobsetApi.Service
import HydraSqlApi.Reply
import HydraSqlSQLite.Client
import Lean.Data.Json
import Std.Sync.Mutex

/-! Durable SQLite-backed subscriber parity wrapper for gateway `Service`s.
Persists subscriber demand reasons (`active` / `withdrawn`) independently from
delivery acknowledgements (`acknowledgedReceipt`) so reopening a gateway over
the same SQLite file recovers exact subscriber state and receipts. -/

namespace Hydra.Web.Jobsets.Remote

open Hydra.Jobset

private def subscriberSchema : String := r#"
  CREATE TABLE IF NOT EXISTS hydra_gateway_subscribers (
    build_key BLOB NOT NULL,
    subscriber_id BLOB NOT NULL,
    owner BLOB NOT NULL,
    occurrence BLOB NOT NULL,
    withdrawn INTEGER NOT NULL CHECK (withdrawn IN (0, 1)),
    receipt BLOB,
    PRIMARY KEY (build_key, subscriber_id)
  ) STRICT;
"#

private def subscriberBuildKey (p n e : String) (id : Nat) (sel : Selection) : String :=
  (Lean.toJson (p, n, e, id, sel.name, sel.output)).compress

private def decodeSubscriberRow (row : String) : Except String SubscriberEntry := do
  let parts := row.splitOn ":"
  match parts with
  | [subHex, ownerHex, occHex, withdrawnTok, receiptHex] =>
    let subscriberId ← Hydra.Sql.decodeTextBlob "invalid subscriber id" subHex
    let owner ← Hydra.Sql.decodeTextBlob "invalid subscriber owner" ownerHex
    let occurrence ← Hydra.Sql.decodeTextBlob "invalid subscriber occurrence" occHex
    let withdrawn ← Hydra.Sql.parseBool "1" "0" "invalid subscriber state" withdrawnTok
    let acknowledgedReceipt ←
      if receiptHex.isEmpty then .ok none
      else some <$> Hydra.Sql.decodeTextBlob "invalid subscriber receipt" receiptHex
    return {
      subscriberId, owner, occurrence
      state := if withdrawn then .withdrawn else .active
      acknowledgedReceipt }
  | _ => .error "invalid subscriber row"

private def loadSubscribers (sqlite database : System.FilePath)
    (p n e : String) (id : Nat) (sel : Selection) : IO BuildSubscribers := do
  let keyBlob := Hydra.Sql.SQLite.sqlUtf8Blob (subscriberBuildKey p n e id sel)
  let sql := s!"PRAGMA query_only = ON;
    SELECT lower(hex(subscriber_id)) || ':' || lower(hex(owner)) || ':' ||
      lower(hex(occurrence)) || ':' || withdrawn || ':' ||
      COALESCE(lower(hex(receipt)), '')
    FROM hydra_gateway_subscribers
    WHERE build_key = {keyBlob}
    ORDER BY rowid ASC;"
  let out ← Hydra.Sql.SQLite.query sqlite database sql
  let rows := Hydra.Sql.nonEmptyLines out
  let entries ← rows.toArray.mapM fun line => IO.ofExcept (decodeSubscriberRow line)
  return {
    project := p, name := n, epoch := e, runId := id, selection := sel
    activeCount := (entries.filter (·.state == .active)).size
    subscribers := entries }

private def querySingle (sqlite database : System.FilePath) (sql : String) : IO String :=
  Hydra.Sql.SQLite.query sqlite database ("BEGIN IMMEDIATE;\n" ++ sql ++ "\nCOMMIT;")

/-- Wrap any gateway `Service` with durable SQLite-persisted subscriber
registration, withdrawal, delivery acknowledgement, and read parity.
Withdrawing the last active subscriber on a `.pending` build forwards a
`.cancel` `buildControl` to the wrapped service; if another active subscriber
remains, the build is preserved. -/
public def attachSubscribersSQLite (sqlite database : System.FilePath) (service : Service) :
    IO Service := do
  let database ← Hydra.Sql.SQLite.absoluteDatabasePath database
  discard <| Hydra.Sql.SQLite.query sqlite database (s!"
    PRAGMA journal_mode = DELETE;
    BEGIN IMMEDIATE;
    {subscriberSchema}
    COMMIT;") (create := true)
  let gate ← Std.Mutex.new ()
  return {
    service with
    parityQuery := fun q => do
      match q with
      | .readSubscribers p n e id sel =>
        let some d ← service.run p n e id | return .notFound
        let some _ := findBuild? d sel | return .notFound
        return .subscribers (← loadSubscribers sqlite database p n e id sel)
      | other => service.parityQuery other
    parityControl := fun ctrl => do
      unless ctrl.valid do
        return .invalid "invalid parity control parameters"
      match ctrl with
      | .registerSubscriber p n e id sel sub owner occ =>
        gate.atomically do
          let some d ← service.run p n e id | return .notFound
          let some _ := findBuild? d sel | return .notFound
          let keyB := Hydra.Sql.SQLite.sqlUtf8Blob (subscriberBuildKey p n e id sel)
          let subB := Hydra.Sql.SQLite.sqlUtf8Blob sub
          let ownB := Hydra.Sql.SQLite.sqlUtf8Blob owner
          let occB := Hydra.Sql.SQLite.sqlUtf8Blob occ
          let sql := s!"
            INSERT INTO hydra_gateway_subscribers (build_key, subscriber_id, owner, occurrence, withdrawn, receipt)
              VALUES ({keyB}, {subB}, {ownB}, {occB}, 0, NULL)
              ON CONFLICT (build_key, subscriber_id) DO NOTHING;
            {Hydra.Sql.casClassifySql
              "changes() = 1"
              "hydra_gateway_subscribers"
              s!"build_key = {keyB} AND subscriber_id = {subB}"
              s!"owner = {ownB} AND occurrence = {occB} AND withdrawn = 0"};"
          match (← querySingle sqlite database sql) with
          | "recorded" => return .ok s!"subscriber {sub} registered" 1
          | "replayed" => return .ok s!"subscriber {sub} replayed" 0
          | "conflict" => return .conflict s!"subscriber {sub} conflicts with existing registration"
          | other => throw (IO.userError s!"unexpected subscriber register reply: {other}")
      | .withdrawSubscriberReason p n e id sel sub owner =>
        gate.atomically do
          let some d ← service.run p n e id | return .notFound
          let some _ := findBuild? d sel | return .notFound
          let keyB := Hydra.Sql.SQLite.sqlUtf8Blob (subscriberBuildKey p n e id sel)
          let subB := Hydra.Sql.SQLite.sqlUtf8Blob sub
          let ownB := Hydra.Sql.SQLite.sqlUtf8Blob owner
          let sql := s!"
            UPDATE hydra_gateway_subscribers
              SET withdrawn = 1
              WHERE build_key = {keyB} AND subscriber_id = {subB} AND owner = {ownB} AND withdrawn = 0;
            SELECT CASE
              WHEN changes() = 1 THEN
                CASE WHEN (SELECT COUNT(*) FROM hydra_gateway_subscribers
                  WHERE build_key = {keyB} AND withdrawn = 0) = 0
                THEN 'withdrawn-empty' ELSE 'withdrawn-held' END
              ELSE COALESCE((SELECT CASE
                WHEN owner <> {ownB} THEN 'conflict'
                ELSE 'replayed' END
                FROM hydra_gateway_subscribers
                WHERE build_key = {keyB} AND subscriber_id = {subB}), 'missing') END;"
          match (← querySingle sqlite database sql) with
          | "withdrawn-empty" =>
            -- Re-read build status under `gate` after SQLite commits withdrawal so
            -- no concurrent `registerSubscriber` or finalization can race cancellation.
            if let some dNow ← service.run p n e id then
              if let some buildNow := findBuild? dNow sel then
                if buildNow.status == .pending then
                  match ← service.parityControl (.buildControl p n e id sel .cancel) with
                  | .invalid reason => return .invalid reason
                  | _ => pure ()
            return .ok s!"subscriber {sub} withdrawn" 1
          | "withdrawn-held" =>
            return .ok s!"subscriber {sub} withdrawn" 1
          | "replayed" =>
            return .ok s!"subscriber {sub} already withdrawn" 0
          | "conflict" =>
            return .conflict s!"subscriber {sub} owner mismatch"
          | "missing" =>
            return .notFound
          | other => throw (IO.userError s!"unexpected subscriber withdraw reply: {other}")
      | .acknowledgeSubscriberDelivery p n e id sel sub occ receipt =>
        gate.atomically do
          let some d ← service.run p n e id | return .notFound
          let some _ := findBuild? d sel | return .notFound
          let keyB := Hydra.Sql.SQLite.sqlUtf8Blob (subscriberBuildKey p n e id sel)
          let subB := Hydra.Sql.SQLite.sqlUtf8Blob sub
          let occB := Hydra.Sql.SQLite.sqlUtf8Blob occ
          let recB := Hydra.Sql.SQLite.sqlUtf8Blob receipt
          let sql := s!"
            UPDATE hydra_gateway_subscribers
              SET receipt = {recB}
              WHERE build_key = {keyB} AND subscriber_id = {subB} AND occurrence = {occB} AND receipt IS NULL;
            SELECT CASE
              WHEN changes() = 1 THEN 'recorded'
              ELSE COALESCE((SELECT CASE
                WHEN occurrence <> {occB} THEN 'conflict'
                WHEN receipt = {recB} THEN 'replayed'
                ELSE 'conflict' END
                FROM hydra_gateway_subscribers
                WHERE build_key = {keyB} AND subscriber_id = {subB}), 'missing') END;"
          match (← querySingle sqlite database sql) with
          | "recorded" => return .ok s!"subscriber {sub} delivery acknowledged" 1
          | "replayed" => return .ok s!"subscriber {sub} delivery replayed" 0
          | "conflict" => return .conflict s!"subscriber {sub} delivery conflict"
          | "missing" => return .notFound
          | other => throw (IO.userError s!"unexpected subscriber ack reply: {other}")
      | other => service.parityControl other
  }

end Hydra.Web.Jobsets.Remote
