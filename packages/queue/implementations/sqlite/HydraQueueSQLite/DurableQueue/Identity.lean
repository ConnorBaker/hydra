module

import HydraWorkerRecoverySQLite.ReservationScope
import HydraSqlSQLite.Client
import HydraSql.Batch

/-! Each enrollment role belongs to one retained SQLite registration history.
The admission ledger binds those identities before serving grants. Relocating
the same history retains them. Independently initialized files have different
identities even when their numeric allocations agree. -/

namespace Hydra.Controller.DurableQueue.SQLiteIdentity

private def schema (table : String) : String := s!"
  CREATE TABLE IF NOT EXISTS {table} (
    singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
    evaluation BLOB NOT NULL CHECK (length(evaluation) = 32),
    realization BLOB NOT NULL CHECK (length(realization) = 32),
    CHECK (evaluation <> realization)
  ) STRICT;"

private def sourceIdentity (sqlite registrations : System.FilePath) :
    IO (ByteArray × ByteArray) := do
  let evaluation := Sql.encodeBlob (← IO.getRandomBytes 32)
  let realization := Sql.encodeBlob (← IO.getRandomBytes 32)
  let answer ← Hydra.Sql.SQLite.query sqlite registrations s!"
    BEGIN IMMEDIATE;
    {schema "hydra_queue_registration_identity"}
    CREATE TABLE IF NOT EXISTS hydra_queue_ledger_pin (
      singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
      identity BLOB NOT NULL CHECK (length(identity) = 32)
    ) STRICT;
    INSERT INTO hydra_queue_registration_identity (singleton, evaluation, realization)
    VALUES (1, X'{evaluation}', X'{realization}') ON CONFLICT DO NOTHING;
    SELECT lower(hex(evaluation)) || ':' || lower(hex(realization))
      FROM hydra_queue_registration_identity WHERE singleton = 1;
    COMMIT;"
  let invalid := IO.userError "unexpected SQLite registration authority identity"
  let [evaluation, realization] := answer.splitOn ":" | throw invalid
  let some evaluation := Sql.decodeBlob evaluation | throw invalid
  let some realization := Sql.decodeBlob realization | throw invalid
  unless evaluation.size == 32 && realization.size == 32 && evaluation != realization do throw invalid
  return (evaluation, realization)

/-- Check a trusted adapter predicate under the pin's write lock, both
before a fresh pin and when checking an existing pin. -/
public def pinWhen (sqlite registrations : System.FilePath) (identity condition : String) : IO Unit := do
  unless Agent.ReservationScope.valid identity do throw (IO.userError "invalid named queue identity")
  let status ← Hydra.Sql.SQLite.query sqlite registrations s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_queue_ledger_pin SELECT 1, X'{identity}'
      WHERE ({condition}) AND NOT EXISTS (SELECT 1 FROM hydra_jobset_runs)
        AND NOT EXISTS (SELECT 1 FROM hydra_realization_intents)
    ON CONFLICT DO NOTHING;
    SELECT lower(hex(identity)) FROM hydra_queue_ledger_pin WHERE singleton = 1 AND ({condition});
    COMMIT;"
  unless status == identity do throw (IO.userError "cannot change the registration source's named ledger")

/-- A dedicated source may opt in to exactly one named ledger before its
first enrollment. Other sources retain their original deployment policy. -/
public def pin (sqlite registrations : System.FilePath) (identity : String) : IO Unit :=
  pinWhen sqlite registrations identity "1"

/-- Recheck after reading the enrollment. This also fences a scheduler that
opened an empty, unpinned source before another process activated the pin. -/
public def checkLedger (sqlite registrations : System.FilePath) (identity : Option String) : IO Unit := do
  let pinned ← Hydra.Sql.SQLite.query sqlite registrations
    "SELECT lower(hex(identity)) FROM hydra_queue_ledger_pin WHERE singleton = 1;"
  unless pinned.isEmpty || identity == some pinned do
    throw (IO.userError "the registration source requires a different named ledger")

/-- Bind the initialized reserved ledger and proposal journal to the two
registration roles in this initialized source. Check and install the binding
in one transaction on the ledger before enabling queue admission. An unbound
ledger with previous requests or proposals needs an explicit migration. The
deployment keeps one protected writable registration history per identity. -/
public def bind (sqlite registrations ledger : System.FilePath) (vector := false) : IO Unit := do
  let (evaluation, realization) ← sourceIdentity sqlite registrations
  let identity ← if vector then do
      Agent.ReservationScope.openNamedSQLite sqlite ledger
      some <$> Agent.ReservationScope.readNamedSQLite sqlite ledger
    else pure none
  checkLedger sqlite registrations identity
  let evaluation := Sql.encodeBlob evaluation
  let realization := Sql.encodeBlob realization
  let requests := if vector then "hydra_resource_reserved_requests" else "hydra_reserved_requests"
  let status ← Hydra.Sql.SQLite.query sqlite ledger s!"
    BEGIN IMMEDIATE;
    {schema "hydra_queue_registration_binding"}
    INSERT INTO hydra_queue_registration_binding (singleton, evaluation, realization)
    SELECT 1, X'{evaluation}', X'{realization}'
    WHERE NOT EXISTS (SELECT 1 FROM {requests})
      AND NOT EXISTS (SELECT 1 FROM hydra_grant_proposals)
    ON CONFLICT DO NOTHING;
    SELECT COALESCE((
      SELECT CASE WHEN evaluation = X'{evaluation}' AND realization = X'{realization}'
        THEN 'bound' ELSE 'different' END
      FROM hydra_queue_registration_binding WHERE singleton = 1
    ), 'used');
    COMMIT;"
  match status with
  | "bound" => pure ()
  | "different" => throw (IO.userError "the scheduler ledger belongs to a different registration authority")
  | "used" => throw (IO.userError "a used scheduler ledger has no bound registration authority")
  | _ => throw (IO.userError "unexpected scheduler ledger registration binding")

end Hydra.Controller.DurableQueue.SQLiteIdentity
