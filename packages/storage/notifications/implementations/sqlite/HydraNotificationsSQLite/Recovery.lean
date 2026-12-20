module

public import HydraNotificationsSQLite.SQLite
public import HydraNotificationsJson.Recovery
public import HydraSqlSQLite.Lineage
import all HydraNotificationsSQLite.SQLite
import HydraNotifications.Notifications
import HydraSqlApi.Batch

/-! A transaction witnesses a cut in one protected SQLite history. BLOBs
are indexed by their lowercase hex spelling. The provider owes schema and
locking fidelity, output framing, actual commits and durable continuity.
An identity match alone cannot exclude a rollback or a divergent copy. -/

namespace Hydra.Controller.Notifications.SQLite

open Lean (ToJson FromJson)

open JournalJson Hydra.Semantics

/-- The guarded runner and the expected pin are retained at every use.
The path is the one resolved at resume time. -/
public def Pinned (history : History) (executable database : System.FilePath)
    (pin : String) : Prop :=
  history.identity = pin ∧ ∀ sql, history.run sql =
    Hydra.Sql.SQLite.Lineage.guarded domain pin executable database sql 5000 retained

private def blob (hex : String) := s!"X'{hex}'"

private def slot (scope id : String) := s!"scope = {blob scope} AND id = {blob id}"

private def transaction (command key exact : String) := s!"
    BEGIN IMMEDIATE;
    {command};
    SELECT CASE WHEN changes() = 1 THEN 'recorded' ELSE COALESCE((
      SELECT CASE WHEN {exact} THEN 'replayed' ELSE 'conflict' END
      FROM hydra_notifications WHERE {key}
    ), 'unknown') END;
    COMMIT;"

private def mutation (scope : String) (row : Occurrence String String String)
    (receipt : Option String) : String :=
  let key := slot scope row.id
  let binding := s!"destination = {blob row.binding.destination} AND payload = {blob row.binding.payload}"
  match receipt with
  | none => transaction s!"
        INSERT INTO hydra_notifications (scope, id, destination, payload)
          VALUES ({blob scope}, {blob row.id}, {blob row.binding.destination}, {blob row.binding.payload})
          ON CONFLICT (scope, id) DO NOTHING" key binding
  | some evidence => transaction s!"
        UPDATE hydra_notifications SET receipt = {blob evidence}
          WHERE {key} AND {binding} AND receipt IS NULL"
        key s!"{binding} AND receipt = {blob evidence}"

private def selectEntry (scope id : String) := s!"
        SELECT COALESCE((
          SELECT lower(hex(destination)) || ':' || lower(hex(payload)) || ':' ||
            CASE WHEN receipt IS NULL THEN '-' ELSE lower(hex(receipt)) END
          FROM hydra_notifications WHERE {slot scope id}
        ), 'absent');"

private def selectPending (scope : String) :=
  let pending := s!"scope = {blob scope} AND receipt IS NULL"
  s!"
        BEGIN;
        SELECT count(*) FROM hydra_notifications WHERE {pending};
        SELECT lower(hex(id)), lower(hex(destination)), lower(hex(payload))
          FROM hydra_notifications WHERE {pending} ORDER BY id;
        COMMIT;"

/-- A write may affect one row under the primary key or none. The query
inspects the post-write row only when SQLite reports no change. -/
public def effect (raw : Raw) (row : RawRow) (receipt : Option String) : String × Raw :=
  let old := raw row.id
  let changes : Bool := match receipt with
    | none => decide (old = none)
    | some _ => decide (old = some ⟨row.binding, none⟩)
  if changes then
    ("recorded", TwoStageLedger.Keyed.updateEntry raw row.id (some ⟨row.binding, receipt⟩))
  else
    let answer := match old with
      | none => "unknown"
      | some e =>
        if e.binding = row.binding ∧ (receipt = none ∨ e.receipt = receipt)
        then "replayed" else "conflict"
    (answer, raw)

/-- Execute a scoped write in a full table. This is an atomic transaction
under the SQLite write lock. The caller supplies the actual commit order. -/
public def commit (table : String → Raw) (scope : String) (row : RawRow)
    (receipt : Option String) : String → Raw :=
  let key := encodeScope scope
  fun k => if k = key then (effect (table key) row receipt).2 else table k

/-- Output spelling of a successful transaction. -/
public def tag : WriteResult → String
  | .recorded => "recorded"
  | .replayed => "replayed"
  | .conflict => "conflict"
  | .unknown => "unknown"

variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

local notation "Ledger" => State I D P R

local notation "Row" => Occurrence I D P

/-- Representation at the selected scope and fixed round-tripping codecs. -/
public structure Snapshot (raw : Raw) (state : Ledger) : Prop where
  rep : Represents raw state
  key : Canonical I
  dest : Canonical D
  payload : Canonical P
  evidence : Canonical R

end Hydra.Controller.Notifications.SQLite
