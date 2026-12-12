module

public import Init.System.IO
public import Hydra.Completion.Reserved
import Hydra.Completion.SQLiteHistory
import Hydra.Completion.Sql

/-! The retained correlation identity of a logical reservation authority.
An address is a way to reach its worker. An identity does not authenticate
that transport or permit a second writable copy of the authority. -/

namespace Hydra.Agent.ReservationScope

/-- The canonical text emitted by the SQLite authority and used on the wire. -/
public def valid (value : String) : Bool :=
  value.utf8ByteSize == 64 && (Hydra.Completion.Sql.decodeBlob value).isSome

/-- Scoped commands require both the retained ledger identity and the allowed
claimant. An empty value is available in the legacy mode before activation. -/
public def permits (retained : Option String) (allowed actual : UInt64) (submitted : String) : Bool :=
  match retained with
  | none => submitted.isEmpty
  | some identity => identity == submitted && allowed == actual

/-- A scoped command accepted by the local check carries the exact retention
identity and claimant observed at that worker. -/
public theorem permits_scoped_iff {identity submitted : String} {allowed actual : UInt64} :
    permits (some identity) allowed actual submitted = true ↔
      identity = submitted ∧ allowed = actual := by
  simp [permits]

/-- A worker cache belongs to the reservation history opened with it.
Route activation can add a correlation token within that same history. -/
public def permitsWorker (pinned observed retained : Option String)
    (allowed actual : UInt64) (submitted : String) : Bool :=
  pinned == observed && permits retained allowed actual submitted

public theorem permitsWorker_iff {pinned observed retained : Option String}
    {allowed actual : UInt64} {submitted : String} :
    permitsWorker pinned observed retained allowed actual submitted = true ↔
      pinned = observed ∧ permits retained allowed actual submitted = true := by
  simp [permitsWorker]

/-- The scope row is provisioned only by the registry's activation transaction. -/
private def schema (table : String) : String := s!"
  CREATE TABLE IF NOT EXISTS {table} (
    singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
    identity BLOB NOT NULL CHECK (length(identity) = 32)
  ) STRICT;"

public def sqliteSchema : String := schema "hydra_native_worker_scope"

/-- The evidenced native route has its own protected reservation namespace. -/
public def evidencedSQLiteSchema : String := schema "hydra_native_worker_evidenced_scope"

/-- Read the scope of the actual SQLite reservation ledger used by the worker.
An absent row denotes the address-bound legacy deployment. -/
private def readFrom (sqlite database : System.FilePath) (table : String) : IO (Option String) := do
  let identity ← Hydra.Completion.SQLiteHistory.query sqlite database
    s!"SELECT lower(hex(identity)) FROM {table} WHERE singleton = 1;"
  if identity.isEmpty then return none
  unless valid identity do throw (IO.userError "malformed native worker ledger identity")
  return some identity

public def readSQLite (sqlite database : System.FilePath) : IO (Option String) :=
  readFrom sqlite database "hydra_native_worker_scope"

/-- Prepare an older reservation database for scope observation without
activating the address-independent mode. -/
public def openSQLite (sqlite database : System.FilePath) : IO (IO (Option String)) := do
  discard <| Hydra.Completion.SQLiteHistory.query sqlite database sqliteSchema
  return readSQLite sqlite database

/-- Observe the independently activated evidenced authority's scope. -/
public def openEvidencedSQLite (sqlite database : System.FilePath) : IO (IO (Option String)) := do
  discard <| Hydra.Completion.SQLiteHistory.query sqlite database evidencedSQLiteSchema
  return readFrom sqlite database "hydra_native_worker_evidenced_scope"

private def namedSQLiteSchema : String := s!"
    BEGIN IMMEDIATE;
    {schema "hydra_resource_worker_scope"}
    INSERT INTO hydra_resource_worker_scope VALUES (1, randomblob(32)) ON CONFLICT DO NOTHING;
    COMMIT;"

/-- Provision the named launch ledger's own correlation identity once,
independent of registration sources and scalar pools. The deployment
protects this ledger and retains one writable history. -/
public def openNamedSQLite (sqlite database : System.FilePath) : IO Unit := do
  discard <| Hydra.Completion.SQLiteHistory.query sqlite database namedSQLiteSchema

/-- Named worker commands always require a retained scope. -/
public def readNamedSQLite (sqlite database : System.FilePath) : IO String := do
  let some identity ← readFrom sqlite database "hydra_resource_worker_scope"
    | throw (IO.userError "missing named worker ledger identity")
  return identity

/-- The ledger family selects both the stable lineage and the independently
activated route identity. Their values must come from one snapshot. -/
public inductive Family where
  | scalar
  | evidenced
  | named

private def Family.tables : Family → String × String
  | .scalar => ("hydra_reserved", "hydra_native_worker_scope")
  | .evidenced => ("hydra_reserved_evidenced", "hydra_native_worker_evidenced_scope")
  | .named => ("hydra_resource_reserved", "hydra_resource_worker_scope")

/-- Prepare the route of the already opened worker ledger. A different
history at its path may neither gain a route nor supply activation state. -/
public def prepareSQLite (sqlite database : System.FilePath) (family : Family)
    (lineage : Hydra.Completion.LedgerLineage) : IO Unit := do
  unless lineage.domain == family.tables.1 do
    throw (IO.userError "unexpected SQLite worker route family")
  let sql := match family with
    | .scalar => sqliteSchema
    | .evidenced => evidencedSQLiteSchema
    | .named => namedSQLiteSchema
  discard <| Hydra.Completion.SQLiteHistory.queryPinned lineage sqlite database sql

/-- Read the permanent lineage and current activation together. The left
join preserves an unactivated legacy scalar pool. -/
public def Family.observationSQL (family : Family) : String :=
  let (pool, route) := family.tables
  s!"
    SELECT lower(hex(l.identity)) || ':' || lower(hex(r.identity))
    FROM {pool}_lineage AS l LEFT JOIN {route} AS r ON r.singleton = l.singleton
    WHERE l.singleton = 1;"

private def parseObservation (family : Family) (row : String) :
    Except IO.Error (String × Option String) := do
  let [identity, activation] := row.splitOn ":"
    | throw (IO.userError "missing worker reservation lineage")
  unless valid identity do throw (IO.userError "malformed worker reservation lineage")
  if activation.isEmpty then
    let .scalar := family | throw (IO.userError "worker route is not activated")
    return (identity, none)
  unless valid activation do throw (IO.userError "malformed worker route identity")
  return (identity, some activation)

private def decodeObservation (family : Family) (row : String) : IO (String × Option String) :=
  match parseObservation family row with
  | .error e => throw e
  | .ok value => pure value

/-- Observe the authority of a worker command. Legacy scalar deployments
can activate their route after startup without changing their ledger. -/
public def observeSQLite (sqlite database : System.FilePath) (family : Family) :
    IO (String × Option String) :=
  Hydra.Completion.SQLiteHistory.query sqlite database family.observationSQL >>= decodeObservation family

/-- Check the retained BLOB lineage in the same transaction as the activation
read. The two roles must use this exact SQLite history for one such read to
replace separate lineage checks. -/
public def observePinnedSQLite (sqlite database : System.FilePath) (family : Family)
    (lineage : Hydra.Completion.LedgerLineage) : IO (String × Option String) := do
  unless lineage.domain == family.tables.1 do
    throw (IO.userError "unexpected SQLite worker route family")
  Hydra.Completion.SQLiteHistory.queryPinned lineage sqlite database family.observationSQL >>=
    decodeObservation family

end Hydra.Agent.ReservationScope
