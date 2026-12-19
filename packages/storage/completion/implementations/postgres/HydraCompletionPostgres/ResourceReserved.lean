module

public import HydraCompletionApi.ResourceReservation.Json
public import HydraCompletionPostgres.Store
public import HydraCompletionPostgres.Reserved
import all HydraCompletionPostgres.Store
import all HydraCompletionPostgres.Reserved
import HydraCompletionSql.Codec
public import HydraFoundation.Distinct
import Std.Data.HashMap.Basic

/-! A named reservation pool on one protected PostgreSQL writer. Each
receipt retains a charge vector in immutable resource order. An omitted
resource has a null entry, distinct from an explicit zero. -/

namespace Hydra.Completion.ResourceReservedPostgres

open ResourceReservation (Binding Limit Load)

@[expose] public def scope : Postgres.RecoverableNamespace := .resourceReserved
@[expose] public def table := scope.sqlName
@[expose] public def maximum : Nat := 9223372036854775807

@[expose] public def bytes (value : String) := s!"decode('{Sql.encodeBlob value.toUTF8}', 'hex')"

@[expose] public def vector (values : Array String) :=
  s!"ARRAY[{String.intercalate "," values.toList}]::bigint[]"

@[expose] public def chargeVector (limits : Array Limit) (descriptor : String) : Except String (Array (Option Nat)) := do
  let binding ← Binding.decode descriptor
  let amounts := Std.HashMap.ofList (binding.demand.toList.map fun c => (c.name, c.units))
  let entries := limits.map fun l => amounts[l.name]?
  unless (entries.filter Option.isSome).size == amounts.size &&
      binding.demand.all (·.units ≤ maximum) do
    throw "PostgreSQL resource demand requires configured names and signed 64-bit quantities"
  return entries

@[expose] public def charges (limits : Array Limit) (descriptor : String) : Except String String := do
  return vector ((← chargeVector limits descriptor).map fun n => n.elim "NULL" toString)

-- Only a fresh namespace may acquire a new identity. Lock schema creation
-- before deciding freshness, including across concurrent first opens.
@[expose] public def configure (execute : Postgres.Transaction) (binding : String)
    (launch : Option String) : IO String := do
  let managed := if launch.isSome then "TRUE" else "FALSE"
  let history := if launch.isSome then Postgres.RecoverableNamespace.resourceLaunch else scope
  let prepare := s!"
    DO $prepare$ BEGIN
      PERFORM pg_advisory_xact_lock(hashtext('{table}.schema'));
      IF to_regnamespace('{table}') IS NOT NULL AND (
          to_regclass('{table}.recoverable_requests') IS NULL OR
          to_regclass('{table}.recoverable_grants') IS NULL OR
          to_regclass('{table}.pool') IS NULL OR
          to_regclass('{table}.slot_grants') IS NULL) THEN
        RAISE EXCEPTION 'incomplete PostgreSQL named reservation history';
      END IF;
      IF to_regnamespace('{table}') IS NOT NULL THEN
        IF NOT EXISTS (SELECT FROM {table}.pool WHERE singleton AND binding = {binding})
           OR (to_regclass('{table}.launches') IS NOT NULL) <> {managed}
           OR EXISTS (SELECT FROM pg_attribute WHERE attrelid = '{table}.recoverable_requests'::regclass
                AND attname = 'success_reference' AND NOT attisdropped) <> {managed} THEN
          RAISE EXCEPTION 'PostgreSQL named pool, limits or launch mode changed';
        END IF;
      END IF;
      PERFORM set_config('hydra.fresh_pool', (to_regnamespace('{table}') IS NULL)::text, true);
    END $prepare$;"
  let install := s!"
    DO $install$ BEGIN
      IF current_setting('hydra.fresh_pool')::boolean THEN
        CREATE TABLE {table}.pool (
          singleton boolean PRIMARY KEY CHECK (singleton),
          lineage uuid NOT NULL DEFAULT gen_random_uuid(),
          binding bytea NOT NULL
        );
        INSERT INTO {table}.pool (singleton, binding) VALUES (true, {binding});
        CREATE TABLE {table}.slot_grants (
          request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
          operation numeric(20,0) NOT NULL, held boolean NOT NULL, charges bigint[] NOT NULL,
          PRIMARY KEY (request_id, generation, operation),
          FOREIGN KEY (request_id, generation, operation)
            REFERENCES {table}.recoverable_grants (request_id, generation, operation)
        );
        CREATE INDEX held_grants ON {table}.slot_grants (held) WHERE held;
        ALTER TABLE {table}.recoverable_grants ADD FOREIGN KEY (request_id, generation, operation)
          REFERENCES {table}.slot_grants (request_id, generation, operation)
          DEFERRABLE INITIALLY DEFERRED;
      END IF;
    END $install$;
    {launch.getD ""}
    SELECT encode(uuid_send(lineage), 'hex') FROM {table}.pool WHERE singleton AND binding = {binding}"
  let id ← execute (prepare ++ Postgres.recoverableSchema history ++ install) false
  unless id.length == 32 && (Sql.decodeBlob id).isSome do
    throw (IO.userError "PostgreSQL named reservation pool or limits changed")
  return id

-- The next statement must see commits made while the pool lock was
-- pending. The transaction port supplies READ COMMITTED throughout.
@[expose] public def lock := s!"
  DO $lock$ BEGIN
    PERFORM 1 FROM {table}.pool WHERE singleton FOR UPDATE;
    IF NOT FOUND THEN RAISE EXCEPTION 'missing resource pool'; END IF;
  END $lock$;"

@[expose] public def heldUnits := s!"
  SELECT COALESCE(sum(s.charges[i]), 0) FROM {table}.slot_grants s WHERE s.held"

@[expose] public def grant (execute : Postgres.Transaction) (limits : Array Limit) (key : Key)
    (operation : UInt64) (request : GrantRecovery.Request UInt64 String) : IO ReservedGrant.Result := do
  let demand ← IO.ofExcept (charges limits request.descriptor)
  let quota := vector (limits.map fun l => toString l.maximum)
  let descriptor ← Sql.encodeDispatchDescriptor request.descriptor
  let expected := Sql.assignmentLiteral request.expected
  let input := s!"decode('{descriptor}', 'hex')"
  let receipt := Postgres.classifyGrantReceipt "g" (toString request.claimant) expected input
  let address := s!"{key.request}, {key.generation}, {operation}"
  let atOperation := s!"(request_id, generation, operation) = ({address})"
  let answer ← execute (lock ++ s!"
    DO $grant$
    DECLARE demand bigint[] := {demand}; quota bigint[] := {quota};
    BEGIN
      IF NOT EXISTS (SELECT FROM {table}.recoverable_grants WHERE {atOperation})
        AND NOT EXISTS (SELECT FROM generate_subscripts(quota, 1) AS i
          WHERE demand[i] > quota[i] - ({heldUnits})) THEN
        PERFORM {table}.record_grant_request({address}, {request.claimant}, {expected}, {input});
        INSERT INTO {table}.slot_grants (request_id, generation, operation, held, charges)
          SELECT request_id, generation, operation, assignment IS NOT NULL, demand
          FROM {table}.recoverable_grants WHERE {atOperation};
        IF NOT FOUND THEN RAISE EXCEPTION 'missing named grant comparison or charges'; END IF;
      END IF;
    END $grant$;
    SELECT COALESCE((SELECT {receipt} FROM {table}.recoverable_grants g WHERE {atOperation}),
      'reservation-refused')") false
  if answer == "reservation-refused" then return .reservationRefused
  return .grant (← Sql.parseGrantResult answer)

@[expose] public def release (execute : Postgres.Transaction) (key : Key)
    (assignment : Authorized.Assignment) : IO Bool := do
  match ← execute (lock ++ s!"
    WITH settled AS (
      UPDATE {table}.slot_grants AS s SET held = false FROM {table}.recoverable_grants AS g
      WHERE (s.request_id, s.generation, s.operation) = (g.request_id, g.generation, g.operation)
        AND s.held AND (g.request_id, g.generation) = ({key.request}, {key.generation})
        AND g.assignment::text = '{assignment}' RETURNING 1)
    SELECT count(*) FROM settled") false with
  | "0" => return false
  | "1" => return true
  | _ => throw (IO.userError "invalid PostgreSQL named release")

@[expose] public def capacity (execute : Postgres.Transaction) (limits : Array Limit) : IO (Array Load) := do
  let answer ← execute s!"
    SELECT ({heldUnits}) FROM generate_series(1, {limits.size}) AS i ORDER BY i" true
  let rows := if answer.isEmpty then #[] else (answer.splitOn "\n").toArray
  let invalid := IO.userError "invalid PostgreSQL named capacity"
  unless rows.size == limits.size do throw invalid
  (limits.zip rows).mapM fun (l, row) => do
    let some held := row.toNat? | throw invalid
    unless held ≤ l.maximum do throw invalid
    return ⟨l.name, l.maximum, held⟩

public abbrev Dispatch := GrantRecovery.Dispatch UInt64 UInt64 String

@[expose] public def winnerWhileHeld (execute : Postgres.Transaction) (limits : Array Limit) (key : Key)
    (held : Dispatch) : IO (Option Dispatch) := do
  let demand := (charges limits held.descriptor).toOption.getD "NULL::bigint[]"
  let descriptor ← Sql.encodeDispatchDescriptor held.descriptor
  Sql.parseDispatch (← execute s!"
    SELECT COALESCE((
      SELECT concat(g.operation, ':', g.claimant, ':', g.assignment, ':', encode(g.descriptor, 'hex'))
      FROM {table}.recoverable_requests AS r {Postgres.winningGrantJoin scope}
      JOIN {table}.recoverable_grants AS h ON (r.request_id, r.generation) = (h.request_id, h.generation)
      JOIN {table}.slot_grants AS s ON (s.request_id, s.generation, s.operation) =
        (h.request_id, h.generation, h.operation)
      WHERE (h.request_id, h.generation, h.operation) = ({key.request}, {key.generation}, {held.operation})
        AND h.claimant = {held.claimant} AND h.assignment::text = '{held.assignment}'
        AND h.descriptor = decode('{descriptor}', 'hex') AND s.held AND s.charges = {demand}
    ), 'none')" true)

/-- The immutable launch and completion mode of a PostgreSQL named pool. -/
public inductive Mode where
  /-- Status-only decisions with caller-authorized settlement. -/
  | ordinary
  /-- Evidence-bearing decisions with managed launch and settlement. -/
  | managed
  /-- Managed settlement with instance-bound permission on a dedicated warm fleet. -/
  | managedWarm
  deriving DecidableEq

-- Preserve the original byte representation for ordinary pools.
@[expose] public def poolBinding (pool : String) (limits : Array Limit) : Mode → String
  | .managedWarm => (Lean.toJson ("managed-warm", pool, limits)).compress
  | .managed => (Lean.toJson ("managed", pool, limits)).compress
  | .ordinary => (Lean.toJson (pool, limits)).compress

@[expose] public def ordered (pool : String) (limits : Array Limit) : IO (Array Limit) := do
  unless !pool.trimAscii.isEmpty && limits.allDistinctBy (·.name) &&
      limits.all (fun l => !l.name.trimAscii.isEmpty && l.maximum ≤ maximum) do
    throw (IO.userError "configure distinct named resources and signed 64-bit limits")
  return limits.qsort (fun a b => a.name < b.name)

/-- Check the provisioning constraints locally, without opening a ledger. -/
public def validateLimits (pool : String) (limits : Array Limit) : IO Unit :=
  discard <| ordered pool limits

@[expose] public def pinned (transaction : Postgres.Transaction) (binding id : String) (managed : Bool) :
    LedgerLineage × Postgres.Transaction :=
  let execute : Postgres.Transaction := fun sql _ => transaction s!"
    DO $pin$ BEGIN
      IF NOT EXISTS (SELECT FROM {table}.pool WHERE singleton AND binding = {binding}
          AND (to_regclass('{table}.launches') IS NOT NULL) = {if managed then "TRUE" else "FALSE"}
          AND uuid_send(lineage) = decode('{id}', 'hex')) THEN
        RAISE EXCEPTION 'PostgreSQL named reservation history changed';
      END IF;
    END $pin$;
    {sql}" false
  (⟨table, id, discard (execute "SELECT 1" true)⟩, execute)

-- A managed history must start with both the evidence column and the
-- launch journal. A client cannot add them to a status-only pool.
@[expose] public def provision (transaction : Postgres.Transaction) (pool : String) (limits : Array Limit)
    (launch : Option String) : IO (Array Limit × LedgerLineage × Postgres.Transaction) := do
  let limits ← ordered pool limits
  let binding := bytes (poolBinding pool limits (if launch.isSome then .managed else .ordinary))
  let id ← configure transaction binding launch
  return (limits, pinned transaction binding id launch.isSome)

@[expose] public def ordinary (limits : Array Limit) (lineage : LedgerLineage) (execute : Postgres.Transaction) :
    ResourceReservation.Store :=
  ⟨{
    lineage := some lineage
    reserve := Postgres.reserveRecoverable scope execute
    grant := grant execute limits
    lookupGrantReceipt := ReservedPostgres.lookupGrantReceipt table execute
    dispatch := ReservedPostgres.dispatch scope execute
    discover := ReservedPostgres.discover scope execute
    authority := ReservedPostgres.authority table execute
    resolve := Postgres.resolveRecoverable scope execute
    read := Postgres.readUsing (execute · true) s!"{table}.recoverable_requests"
    release := release execute
    held := ReservedPostgres.held table execute
  }, capacity execute limits, winnerWhileHeld execute limits⟩

/-- Attach to an existing ordinary named ledger without schema creation privileges.
The supplied history, mode and complete binding guard every operation. -/
public def reopen (transaction : Postgres.Transaction) (pool : String) (limits : Array Limit)
    (identity : String) : IO ResourceReservation.Store := do
  unless identity.length == 32 && (Sql.decodeBlob identity).isSome do
    throw (IO.userError "invalid PostgreSQL named ledger binding")
  let limits ← ordered pool limits
  let (lineage, execute) := pinned transaction (bytes (poolBinding pool limits .ordinary)) identity false
  lineage.verify
  return ordinary limits lineage execute

/-- Open an immutable named pool. The transaction port must provide one
protected writable history, trusted schema and READ COMMITTED transactions
acknowledged only after durable commit. The caller authenticates claimants
and settlement. Quantities must fit signed 64-bit integers. Each grant
descriptor occupies at most 16384 UTF-8 bytes. -/
public def openWith (transaction : Postgres.Transaction) (pool : String) (limits : Array Limit) :
    IO ResourceReservation.Store := do
  let (limits, lineage, execute) ← provision transaction pool limits none
  return ordinary limits lineage execute

end Hydra.Completion.ResourceReservedPostgres
