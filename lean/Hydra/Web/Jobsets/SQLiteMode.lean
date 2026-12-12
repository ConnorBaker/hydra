module

import Hydra.Completion.SQLiteHistory
import Hydra.Completion.Sql
import Hydra.Agent.ReservationScope

/-! Bind the completion policy to the same SQLite registry that allocates its
work identifiers. Changing the policy on a live registry could offer already
executed work to an empty authority. -/

namespace Hydra.Web.Jobsets.SQLiteMode

public inductive Mode where
  | ordinary
  | shared
  /-- The durable queue owns realization grants and their completion observations. -/
  | namedQueue (authority : ByteArray)
  /-- Direct shared completion retains the observed result with its decision. -/
  | sharedResult (authority : ByteArray)
  /-- A shared reservation pool with a distinct, immutable worker route binding. -/
  | nativeWorker (route : ByteArray)
  | retained (destination : ByteArray)
  | reservedRetained (destination : ByteArray)

private def Mode.code : Mode → String
  | .ordinary => "ordinary"
  | .shared | .namedQueue _ | .sharedResult _ => "shared"
  | .nativeWorker _ => "shared"
  | .retained _ => "retained"
  | .reservedRetained _ => "reserved-retained"

private def Mode.binding : Mode → ByteArray
  | .namedQueue authority | .sharedResult authority | .nativeWorker authority | .retained authority | .reservedRetained authority => authority
  | _ => ByteArray.empty

private structure WorkerScope where
  table : String
  grantTable : String
  schema : String

private def bindPolicy (sqlite database : System.FilePath) (mode : Mode)
    (legacyWorker : Option ByteArray) (scope : Option WorkerScope) : IO String := do
  let database ← Completion.SQLiteHistory.absoluteDatabasePath database
  let code := mode.code
  let binding := Completion.Sql.encodeBlob mode.binding
  let canInitialize := if legacyWorker.isNone then "true" else "false"
  let reservedHistory := scope.elim "" fun scope => s!"OR EXISTS (SELECT 1 FROM {scope.grantTable})"
  let ready := s!"singleton = 1 AND mode = '{code}' AND binding = X'{binding}'"
  let migration := legacyWorker.elim "" fun previous => s!"
    UPDATE hydra_web_completion_mode SET binding = X'{binding}'
    WHERE singleton = 1 AND mode = 'shared' AND binding = X'{Completion.Sql.encodeBlob previous}';"
  let activate := scope.elim "" fun scope => scope.schema ++ s!"
    INSERT INTO {scope.table}
    SELECT 1, randomblob(32) WHERE EXISTS (SELECT 1 FROM hydra_web_completion_mode WHERE {ready})
    ON CONFLICT DO NOTHING;"
  let verdict := scope.elim "'ready'" fun scope =>
    s!"(SELECT lower(hex(identity)) FROM {scope.table} WHERE singleton = 1)"
  let status ← Completion.SQLiteHistory.query sqlite database s!"
    BEGIN IMMEDIATE;
    CREATE TABLE IF NOT EXISTS hydra_web_completion_mode (
      singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
      mode TEXT NOT NULL CHECK (mode IN ('ordinary', 'shared', 'retained', 'reserved-retained')),
      binding BLOB NOT NULL
    ) STRICT;
    INSERT INTO hydra_web_completion_mode
    SELECT 1, '{code}', X'{binding}' WHERE {canInitialize}
    ON CONFLICT DO NOTHING;
    DELETE FROM hydra_web_completion_mode WHERE singleton = 1 AND changes() = 1
      AND mode <> 'ordinary'
      AND (EXISTS (SELECT 1 FROM hydra_jobset_runs)
        OR EXISTS (SELECT 1 FROM hydra_realization_intents)
        OR EXISTS (SELECT 1 FROM hydra_authorized_requests)
        {reservedHistory});
    {migration}
    {activate}
    SELECT COALESCE((SELECT CASE WHEN {ready} THEN {verdict} ELSE 'different' END
      FROM hydra_web_completion_mode WHERE singleton = 1), 'used');
    COMMIT;"
  let accepted := if scope.isSome then Hydra.Agent.ReservationScope.valid status else status == "ready"
  unless accepted do
    throw (IO.userError s!"the SQLite jobset registry cannot use completion mode {code}: {status}")
  return status

/-- Bind an initialized jobset registry and guarded completion namespace to
one mode. Adoption of an older registry with retained work is available in
ordinary mode. Activating a different authority requires an unused registry.
Each gateway sharing this SQLite registry must enforce this binding. -/
public def bind (sqlite database : System.FilePath) (mode : Mode) : IO Unit := do
  discard <| bindPolicy sqlite database mode none none

/-- Open the address-independent worker mode. A legacy upgrade compares the
entire original policy under the same transaction that activates the scope.
The reservation rows, descriptors, and launch claims retain their original
meaning and are untouched by this migration. -/
public def bindMovableWorker (sqlite database : System.FilePath) (binding : ByteArray)
    (previous : Option ByteArray) : IO String :=
  bindPolicy sqlite database (.nativeWorker binding) previous <| some
    ⟨"hydra_native_worker_scope", "hydra_reserved_grants", Hydra.Agent.ReservationScope.sqliteSchema⟩

/-- Activate the distinct evidenced completion authority for an unused registry.
The fixed endpoint policy and the identity are both retained on restart. -/
public def bindEvidencedWorker (sqlite database : System.FilePath) (binding : ByteArray) : IO String :=
  bindPolicy sqlite database (.nativeWorker binding) none <| some
    ⟨"hydra_native_worker_evidenced_scope", "hydra_reserved_evidenced_grants",
      Hydra.Agent.ReservationScope.evidencedSQLiteSchema⟩

end Hydra.Web.Jobsets.SQLiteMode
