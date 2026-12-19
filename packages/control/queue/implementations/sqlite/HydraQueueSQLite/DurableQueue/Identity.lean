module

public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraCompletionSQLite.History
import HydraWorkerRecoverySQLite.ReservationScope
import HydraSqlSQLite.Client
import HydraSqlApi.Batch
import all HydraQueueSQLite.DurableQueue.Pins.Core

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

private structure SourceCtx where
  sqlite : System.FilePath
  registrations : System.FilePath

private abbrev SourceM := ReaderT SourceCtx IO

private def querySource (sql : String) : SourceM String := do
  let ctx ← read
  Hydra.Sql.SQLite.query ctx.sqlite ctx.registrations sql

private def sourceIdentity : SourceM (ByteArray × ByteArray) := do
  let evaluation := Sql.encodeBlob (← IO.getRandomBytes 32)
  let realization := Sql.encodeBlob (← IO.getRandomBytes 32)
  let answer ← querySource s!"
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
private def checkPin (identity : Option String) : SourceM Bool := do
  let pinned ← querySource
    "SELECT lower(hex(identity)) FROM hydra_queue_ledger_pin WHERE singleton = 1;"
  unless pinned.isEmpty || identity == some pinned do
    throw (IO.userError "the registration source requires a different named ledger")
  return !pinned.isEmpty

/-- Check the source pin without checking the ledger's registration binding. -/
public def checkLedger (sqlite registrations : System.FilePath) (identity : Option String) : IO Unit :=
  discard ((checkPin identity).run ⟨sqlite, registrations⟩)

/-- Bind the initialized reserved ledger and proposal journal to the two
registration roles in this initialized source. Check and install the binding
in one transaction on the ledger before enabling queue admission. An unbound
ledger with previous requests or proposals needs an explicit migration. The
deployment keeps one protected writable registration history per identity. -/
private def install (ledger : System.FilePath) (vector : Bool) :
    SourceM (RegistrationAuthorization × Bool) := do
  let ctx ← read
  let (evaluation, realization) ← sourceIdentity
  let identity ← if vector then do
      Agent.ReservationScope.openNamedSQLite ctx.sqlite ledger
      some <$> Agent.ReservationScope.readNamedSQLite ctx.sqlite ledger
    else pure none
  let pinned ← checkPin identity
  let evaluation := Sql.encodeBlob evaluation
  let realization := Sql.encodeBlob realization
  let requests := if vector then "hydra_resource_reserved_requests" else "hydra_reserved_requests"
  let status ← Hydra.Sql.SQLite.query ctx.sqlite ledger s!"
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
  | "bound" => return (⟨⟨evaluation, realization⟩, identity⟩, pinned)
  | "different" => throw (IO.userError "the scheduler ledger belongs to a different registration authority")
  | "used" => throw (IO.userError "a used scheduler ledger has no bound registration authority")
  | _ => throw (IO.userError "unexpected scheduler ledger registration binding")

/-- Bind both registration roles for a gateway or consumer. -/
public def bind (sqlite registrations ledger : System.FilePath) (vector := false) : IO Unit :=
  discard ((install ledger vector).run ⟨sqlite, registrations⟩)

private def decode (row : String) : IO (RegistrationOrigin × Option String) := do
  let [evaluation, realization, scope] := row.splitOn ":"
    | throw (IO.userError "missing scheduler registration binding")
  unless Agent.ReservationScope.valid evaluation && Agent.ReservationScope.valid realization &&
      evaluation != realization && (scope == "-" || Agent.ReservationScope.valid scope) do
    throw (IO.userError "invalid scheduler registration binding")
  return (⟨evaluation, realization⟩, if scope == "-" then none else some scope)

/-- Read both role identities and the optional source pin together. -/
public def observe (sqlite registrations : System.FilePath) : IO RegistrationSourceView := do
  let (origin, required) ← decode (← Hydra.Sql.SQLite.query sqlite registrations Pins.source)
  return ⟨origin, required⟩

/-- Observe the reverse binding and activation under the reservation lineage guard. -/
public def authorize (sqlite ledger : System.FilePath) (lineage : Completion.LedgerLineage)
    (vector : Bool) : IO RegistrationAuthorization := do
  let scope := if vector then "(SELECT lower(hex(identity)) FROM hydra_resource_worker_scope WHERE singleton = 1)"
    else "'-'"
  let (origin, activation) ← decode (← Completion.SQLiteHistory.queryPinned lineage sqlite ledger s!"
    SELECT lower(hex(evaluation)) || ':' || lower(hex(realization)) || ':' || {scope}
    FROM hydra_queue_registration_binding WHERE singleton = 1;")
  return ⟨origin, activation⟩

/-- Capture the registration origin at binding time. Each submission checks
the source pin and observes the reverse binding under the opened store's
lineage guard. No check here reprovisions a missing identity. -/
public def openBinding (sqlite registrations ledger : System.FilePath) (vector : Bool)
    (lineage : Completion.LedgerLineage) : IO RegistrationBinding := do
  unless lineage.domain == (if vector then "hydra_resource_reserved" else "hydra_reserved") do
    throw (IO.userError "wrong reservation namespace for scheduler binding")
  lineage.verify
  let (expected, pinned) ← (install ledger vector).run ⟨sqlite, registrations⟩
  return ⟨expected, pinned, observe sqlite registrations, authorize sqlite ledger lineage vector⟩

end Hydra.Controller.DurableQueue.SQLiteIdentity
