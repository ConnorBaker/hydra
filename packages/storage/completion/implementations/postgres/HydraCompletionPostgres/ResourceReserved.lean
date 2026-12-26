module

public import HydraCompletionApi.ResourceReservation.Json
public import HydraAuthority.GrantProposal
public import HydraCompletionPostgres.Store
public import HydraCompletionPostgres.Reserved
public import HydraCompletionPostgres.Evidence
public import HydraFoundation.Config
public import HydraFoundation.Distinct
import all HydraCompletionPostgres.Store
import all HydraCompletionPostgres.Reserved
import all HydraCompletionPostgres.Launch
import all HydraCompletionPostgres.Evidence
import HydraCompletionSql.Codec
import HydraSqlApi.Identifier
import HydraSqlPostgres.Codec
import Std.Data.HashMap.Basic

/-! A named reservation pool on one protected PostgreSQL writer. Each
receipt retains a charge vector in immutable resource order. An omitted
resource has a null entry, distinct from an explicit zero. -/

namespace Hydra.Completion.ResourceReservedPostgres

open Hydra.Sql.Postgres (Transaction)

open ResourceReservation (Binding Limit Load)

@[expose] public def scope : Postgres.RecoverableNamespace := .resourceReserved
@[expose] public def table := scope.sqlName
@[expose] public def maximum : Nat := Hydra.Config.maxSignedInt64

@[expose] public def bytes (value : String) := Hydra.Sql.Postgres.sqlUtf8Bytes value

/-- Validate PostgreSQL dispatch descriptor bounds (≤ 16384 UTF-8 bytes) and return
a proof-carrying `PgHex` without a `PgHex.parse` round-trip. -/
public def encodeDispatchDescriptorPg (descriptor : String) : IO Hydra.Sql.Postgres.PgHex := do
  let raw := descriptor.toUTF8
  if raw.size > 16384 then
    throw (IO.userError "SQL dispatch descriptor exceeds 16384 UTF-8 bytes")
  return Hydra.Sql.Postgres.PgHex.ofBytes raw

/-- Observed state of the fenced worker activation barrier schema on `hydra_resource_reserved`. -/
public inductive ActivationBarrierSchema where
  /-- Both `warm_worker_activations` table and enabled `guard_activation_barrier` trigger exist. -/
  | complete
  /-- Neither table nor trigger exists (legacy fleet without barrier). -/
  | absent
  /-- Trigger exists without `warm_worker_activations`. -/
  | missingTable
  /-- Table exists without `guard_activation_barrier`. -/
  | missingTrigger
  /-- Both exist, but `guard_activation_barrier` is disabled. -/
  | disabledTrigger
  deriving DecidableEq, Repr

/-- Read the activation barrier schema state on a read-only transaction, raising
a `[known_refusal]` error when the table or trigger is partially provisioned or disabled. -/
public def readActivationBarrierRo (tx : Hydra.Sql.ReadOnlyTx) : IO Bool := do
  let status ← tx.query s!"SELECT CASE
      WHEN to_regclass('{table}.warm_worker_activations') IS NOT NULL
        AND EXISTS (SELECT 1 FROM pg_catalog.pg_trigger t
          WHERE t.tgrelid = to_regclass('{table}.recoverable_grants')
            AND t.tgname = 'guard_activation_barrier'
            AND NOT t.tgisinternal
            AND t.tgenabled IN ('O', 'A')) THEN 'complete'
      WHEN to_regclass('{table}.warm_worker_activations') IS NULL
        AND NOT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger t
          WHERE t.tgrelid = to_regclass('{table}.recoverable_grants')
            AND t.tgname = 'guard_activation_barrier'
            AND NOT t.tgisinternal) THEN 'absent'
      WHEN to_regclass('{table}.warm_worker_activations') IS NULL THEN 'missing_table'
      WHEN NOT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger t
          WHERE t.tgrelid = to_regclass('{table}.recoverable_grants')
            AND t.tgname = 'guard_activation_barrier'
            AND NOT t.tgisinternal) THEN 'missing_trigger'
      ELSE 'disabled_trigger'
    END"
  match status with
  | "complete" => return true
  | "absent" => return false
  | "missing_table" =>
    throw (IO.userError "[known_refusal] incomplete workerActivationBarrier schema: missing warm_worker_activations table; provision a fresh fleet")
  | "missing_trigger" =>
    throw (IO.userError "[known_refusal] incomplete workerActivationBarrier schema: missing guard_activation_barrier trigger on recoverable_grants; provision a fresh fleet")
  | _ =>
    throw (IO.userError "[known_refusal] incomplete workerActivationBarrier schema: guard_activation_barrier trigger on recoverable_grants is disabled; provision a fresh fleet")

@[expose] public def vector (values : Array String) :=
  s!"ARRAY[{String.intercalate "," values.toList}]::bigint[]"

@[expose] public def chargeVector (limits : Array Limit) (descriptor : String) : Except String (Array (Option Nat)) := do
  let binding ← Binding.decode descriptor
  let canonicalLimits ← ResourceReservation.CanonicalLimits.ofArray limits
  let canonicalDemand ← ResourceReservation.CanonicalCharges.ofArray binding.demand
  unless canonicalDemand.entries.all (·.units ≤ maximum) do
    throw "PostgreSQL resource demand requires configured names and signed 64-bit quantities"
  -- Preserve caller limit ordering when `limits` is already canonical; otherwise
  -- fall back to name-keyed lookup so uncanonical `limits` keep exact behavior.
  if canonicalLimits.entries == limits then
    canonicalDemand.alignTo canonicalLimits |>.mapError fun _ =>
      "PostgreSQL resource demand requires configured names and signed 64-bit quantities"
  else
    let amounts := Std.HashMap.ofList (binding.demand.toList.map fun c => (c.name, c.units))
    let entries := limits.map fun l => amounts[l.name]?
    unless (entries.filter Option.isSome).size == amounts.size do
      throw "PostgreSQL resource demand requires configured names and signed 64-bit quantities"
    return entries

@[expose] public def charges (limits : Array Limit) (descriptor : String) : Except String String := do
  return vector ((← chargeVector limits descriptor).map fun n => n.elim "NULL" toString)

-- Only a fresh namespace may acquire a new identity. Lock schema creation
-- before deciding freshness, including across concurrent first opens.
@[expose] public def configure (execute : Transaction) (binding : String)
    (launch : Option String) : IO String := do
  let managed := if launch.isSome then "TRUE" else "FALSE"
  let history := if launch.isSome then Postgres.RecoverableNamespace.resourceLaunch else scope
  let prepare := s!"DO $prepare$ BEGIN
      PERFORM pg_advisory_xact_lock(hashtext('{table}.schema'));
      IF to_regnamespace('{table}') IS NOT NULL AND (
          to_regclass('{table}.recoverable_requests') IS NULL OR to_regclass('{table}.recoverable_grants') IS NULL OR
          to_regclass('{table}.pool') IS NULL OR to_regclass('{table}.slot_grants') IS NULL) THEN
        RAISE EXCEPTION 'incomplete PostgreSQL named reservation history';
      END IF;
      -- PostgreSQL resolves relation names before evaluating AND. On first
      -- install the pool does not exist yet, so plan this query only on reopen.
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
  let install := s!"DO $install$ BEGIN
      IF current_setting('hydra.fresh_pool')::boolean THEN
        CREATE TABLE {table}.pool (singleton boolean PRIMARY KEY CHECK (singleton),
          lineage uuid NOT NULL DEFAULT gen_random_uuid(), binding bytea NOT NULL);
        INSERT INTO {table}.pool (singleton, binding) VALUES (true, {binding});
        CREATE TABLE {table}.slot_grants (request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
          operation numeric(20,0) NOT NULL, held boolean NOT NULL, charges bigint[] NOT NULL,
          PRIMARY KEY (request_id, generation, operation),
          FOREIGN KEY (request_id, generation, operation) REFERENCES {table}.recoverable_grants (request_id, generation, operation));
        CREATE INDEX held_grants ON {table}.slot_grants (held) WHERE held;
        ALTER TABLE {table}.recoverable_grants ADD FOREIGN KEY (request_id, generation, operation)
          REFERENCES {table}.slot_grants (request_id, generation, operation) DEFERRABLE INITIALLY DEFERRED;
      END IF;
    END $install$; {launch.getD ""}
    SELECT encode(uuid_send(lineage), 'hex') FROM {table}.pool WHERE singleton AND binding = {binding}"
  let id ← execute (prepare ++ Postgres.recoverableSchema history ++ install) false
  Postgres.requireHexIdentity "PostgreSQL named reservation pool or limits changed" id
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

@[expose] public def grant (execute : Transaction) (limits : Array Limit) (key : Key)
    (operation : UInt64) (request : GrantRecovery.Request UInt64 String)
    (extraEligibilitySql : String := "true") : IO ReservedGrant.Result := do
  let demand ← IO.ofExcept (charges limits request.descriptor)
  let quota := vector (limits.map fun l => toString l.maximum)
  let _ ← Sql.encodeDispatchDescriptor request.descriptor
  let expected := Sql.assignmentLiteral request.expected
  let input := Hydra.Sql.Postgres.sqlUtf8Bytes request.descriptor
  let receipt := Postgres.classifyGrantReceipt "g" (toString request.claimant) expected input
  let address := s!"{key.request}, {key.generation}, {operation}"
  let atOperation := s!"(request_id, generation, operation) = ({address})"
  let answer ← execute (lock ++ s!"
    DO $grant$ DECLARE demand bigint[] := {demand}; quota bigint[] := {quota};
    BEGIN
      IF NOT EXISTS (SELECT FROM {table}.recoverable_grants WHERE {atOperation})
        AND NOT EXISTS (SELECT FROM generate_subscripts(quota, 1) AS i WHERE demand[i] > quota[i] - ({heldUnits}))
        AND (({extraEligibilitySql}) IS TRUE) THEN
        PERFORM {table}.record_grant_request({address}, {request.claimant}, {expected}, {input});
        INSERT INTO {table}.slot_grants (request_id, generation, operation, held, charges)
          SELECT request_id, generation, operation, assignment IS NOT NULL, demand
          FROM {table}.recoverable_grants WHERE {atOperation};
        IF NOT FOUND THEN RAISE EXCEPTION 'missing named grant comparison or charges'; END IF;
      END IF;
    END $grant$;
    SELECT COALESCE((SELECT {receipt} FROM {table}.recoverable_grants g WHERE {atOperation}), 'reservation-refused')") false
  Sql.parseReservedGrant answer

@[expose] public def release (execute : Transaction) (key : Key)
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

@[expose] public def capacity (execute : Transaction) (limits : Array Limit) : IO (Array Load) := do
  let answer ← execute s!"
    WITH totals AS (
      SELECT idx, sum(val) AS held
      FROM {table}.slot_grants s, unnest(s.charges) WITH ORDINALITY AS c(val, idx)
      WHERE s.held
      GROUP BY idx)
    SELECT COALESCE(t.held, 0)::text
    FROM generate_series(1, {limits.size}) AS i
    LEFT JOIN totals t ON t.idx = i
    ORDER BY i" true
  let rows := if answer.isEmpty then #[] else (answer.splitOn "\n").toArray
  let invalid := "invalid PostgreSQL named capacity"
  unless rows.size == limits.size do throw (IO.userError invalid)
  (limits.zip rows).mapM fun (l, row) => do
    let held ← Hydra.Sql.parseNatIO invalid row
    unless held ≤ l.maximum do throw (IO.userError invalid)
    return ⟨l.name, l.maximum, held⟩

public abbrev Dispatch := GrantRecovery.Dispatch UInt64 UInt64 String

@[expose] public def winnerWhileHeld (execute : Transaction) (limits : Array Limit) (key : Key)
    (held : Dispatch) : IO (Option Dispatch) := do
  let demand := (charges limits held.descriptor).toOption.getD "NULL::bigint[]"
  let _ ← Sql.encodeDispatchDescriptor held.descriptor
  Sql.parseDispatch (← execute s!"SELECT COALESCE((
      SELECT {Postgres.dispatchSelect "g"} FROM {table}.recoverable_requests AS r {Postgres.winningGrantJoin scope}
      JOIN {table}.recoverable_grants AS h ON (r.request_id, r.generation) = (h.request_id, h.generation)
      JOIN {table}.slot_grants AS s ON (s.request_id, s.generation, s.operation) = (h.request_id, h.generation, h.operation)
      WHERE (h.request_id, h.generation, h.operation) = ({key.request}, {key.generation}, {held.operation})
        AND h.claimant = {held.claimant} AND h.assignment::text = '{held.assignment}'
        AND h.descriptor = {Hydra.Sql.Postgres.sqlUtf8Bytes held.descriptor} AND s.held AND s.charges IS NOT DISTINCT FROM {demand}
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

@[expose] public def ordered (pool : String) (limits : Array Limit) : IO (Array Limit) :=
  return (← IO.ofExcept (Sql.validateLimits pool limits maximum)).entries

/-- Check the provisioning constraints locally, without opening a ledger. -/
public def validateLimits (pool : String) (limits : Array Limit) : IO Unit :=
  discard <| ordered pool limits

@[expose] public def pinned (transaction : Transaction) (binding id : String) (managed : Bool) :
    LedgerLineage × Transaction :=
  let idSql := (Hydra.Sql.Postgres.sqlHex? id).toOption.getD "NULL::bytea"
  let execute : Transaction := fun sql readOnly => transaction s!"DO $pin$ BEGIN
      IF NOT EXISTS (SELECT FROM {table}.pool WHERE singleton AND binding = {binding}
          AND (to_regclass('{table}.launches') IS NOT NULL) = {if managed then "TRUE" else "FALSE"}
          AND uuid_send(lineage) = {idSql}) THEN
        RAISE EXCEPTION 'PostgreSQL named reservation history changed';
      END IF;
    END $pin$; {sql}" readOnly
  (⟨table, id, discard (execute "SELECT 1" true)⟩, execute)

-- A managed history must start with both the evidence column and the
-- launch journal. A client cannot add them to a status-only pool.
@[expose] public def provision (transaction : Transaction) (pool : String) (limits : Array Limit)
    (launch : Option String) : IO (Array Limit × LedgerLineage × Transaction) := do
  let limits ← ordered pool limits
  let binding := bytes (poolBinding pool limits (if launch.isSome then .managed else .ordinary))
  let id ← configure transaction binding launch
  return (limits, pinned transaction binding id launch.isSome)

@[expose] public def ordinary (limits : Array Limit) (lineage : LedgerLineage) (execute : Transaction) :
    ResourceReservation.Store :=
  ⟨ReservedPostgres.mkStore scope execute
      (fun k op req => grant execute limits k op req)
      (Postgres.resolveRecoverable scope execute)
      (Postgres.readUsing (execute · true) s!"{table}.recoverable_requests")
      (release execute)
      (lineage := some lineage),
    capacity execute limits, winnerWhileHeld execute limits⟩

/-- Attach to an existing ordinary named ledger without schema creation privileges.
The supplied history, mode and complete binding guard every operation. -/
public def reopen (transaction : Transaction) (pool : String) (limits : Array Limit)
    (identity : String) : IO ResourceReservation.Store := do
  Postgres.requireHexIdentity "invalid PostgreSQL named ledger binding" identity
  let limits ← ordered pool limits
  let (lineage, execute) := pinned transaction (bytes (poolBinding pool limits .ordinary)) identity false
  lineage.verify
  return ordinary limits lineage execute

/-- Open an immutable named pool. The transaction port must provide one
protected writable history, trusted schema and READ COMMITTED transactions
acknowledged only after durable commit. The caller authenticates claimants
and settlement. Quantities must fit signed 64-bit integers. Each grant
descriptor occupies at most 16384 UTF-8 bytes. -/
public def openWith (transaction : Transaction) (pool : String) (limits : Array Limit) :
    IO ResourceReservation.Store := do
  let (limits, lineage, execute) ← provision transaction pool limits none
  return ordinary limits lineage execute

namespace HeldPage

open Lean (Json fromJson? toJson)

/-- The canonical resource order is part of the original pool binding. -/
public structure Window where
  /-- Hex identity of the named reservation ledger. -/
  history : String
  /-- Name of the configured reservation pool. -/
  pool : String
  /-- Resource limits in the writer’s canonical order. -/
  limits : Array Limit
  /-- Inclusive lower request bound. -/
  minimum : UInt64
  /-- Inclusive upper request bound. -/
  maximum : UInt64
  /-- Expected launch and completion binding. -/
  mode : Mode := .ordinary
  deriving DecidableEq

/-- The SQL position orders requests numerically, then generation and
operation as canonical decimal text, as in the SQLite inventory. -/
public structure Position where
  /-- Original request and generation. -/
  key : Key
  /-- Comparison within this generation. -/
  operation : UInt64
  deriving DecidableEq

/-- Retain the same request interval and protected ledger across calls.
Each page has its own statement snapshot. -/
public structure Cursor where
  /-- Original history, pool, limits and request interval. -/
  window : Window
  /-- Exclusive lower position for the next page. -/
  position : Position

/-- Exact successful comparison inputs, assignment and physical charges. -/
public structure Row where
  /-- Original inputs to the grant comparison. -/
  call : Hydra.GrantProposal.Call UInt64 UInt64 String
  /-- Assignment retained by that operation. -/
  assignment : Authorized.Assignment
  /-- Ordered resource vector with omissions preserved. -/
  charges : Array (Option Nat)
  deriving DecidableEq

/-- Project the cursor position of one comparison. -/
public def Row.position (row : Row) : Position := ⟨row.call.key, row.call.operation⟩

/-- The strict lexicographic order shared by both reservation inventories. -/
public def Position.before (x y : Position) : Bool :=
  (compare x.key.request y.key.request
    |>.then (compare (toString x.key.generation) (toString y.key.generation))
    |>.then (compare (toString x.operation) (toString y.operation))) == .lt

/-- Apply the request bounds and optional exclusive cursor. -/
public def Window.contains (w : Window) (after : Option Position) (r : Row) : Bool :=
  decide (w.minimum ≤ r.call.key.request ∧ r.call.key.request ≤ w.maximum) &&
    after.all (·.before r.position)

/-- Decode the exact canonical descriptor with the writer's vector rule.
Missing charge entries remain distinct from explicit zeroes. -/
public def Row.exact (row : Row) (w : Window) : Bool :=
  (chargeVector w.limits row.call.request.descriptor).toOption == some row.charges

/-- Canonical bytes retained by the reservation pool. -/
public def Window.binding (w : Window) := (poolBinding w.pool w.limits w.mode).toUTF8

/-- A page contains only the bounded suffix and a cursor for the final row. -/
public def checked (w : Window) (after : Option Position) (limit : Nat)
    (history : String) (binding : ByteArray) (rows : List Row) :
    Except String (List Row × Option Cursor) := do
  unless history == w.history && binding == w.binding && decide (rows.length ≤ limit) &&
      rows.all (fun r => w.contains after r && r.exact w) &&
      decide (rows.IsChain (fun a b => a.position.before b.position = true)) do
    throw "inconsistent held grant page"
  return (rows, rows.getLast?.map fun r => ⟨w, r.position⟩)

private def decodeRow (json : Json) : Except String Row := do
  let #[req, gen, op, claimant, expected, descriptor, assignment, charges] ← json.getArr?
    | throw "invalid held grant row"
  let id := fun field => do
    let some n := Hydra.Sql.parseUInt64 (← fromJson? field) | throw "invalid held grant identifier"
    return n
  let number := fun (text : String) => do
    let some n := text.toNat? | throw "invalid held assignment"
    unless toString n == text do throw "noncanonical held assignment"
    return n
  let expected : Option String ← fromJson? expected
  let some work := Sql.decodeBlob (← fromJson? descriptor) >>= String.fromUTF8? | throw "invalid held grant descriptor"
  return ⟨⟨⟨← id req, ← id gen⟩, ← id op, ⟨← id claimant, ← expected.mapM number, work⟩⟩,
    ← number (← fromJson? assignment), ← fromJson? charges⟩

private def columns (qualifier : String) :=
  s!"{qualifier}.request_id, {qualifier}.generation::text COLLATE \"C\", {qualifier}.operation::text COLLATE \"C\""

-- Successful comparison projection shared by held inventory and point reads.
-- JSON drops PostgreSQL array bounds, so validate the index origin first.
private def grantRow (g slot : String) :=
  s!"json_build_array({g}.request_id::text, {g}.generation::text, {g}.operation::text,
    {g}.claimant::text, {g}.expected, encode({g}.descriptor, 'hex'), {g}.assignment::text,
    CASE WHEN cardinality({slot}.charges) = 0 OR (array_ndims({slot}.charges) = 1 AND array_lower({slot}.charges, 1) = 1)
      THEN {slot}.charges END)"

private def statement (w : Window) (after : Option Position) (limit : Nat) :=
  let lower := after.elim "" fun p =>
    s!"AND ({columns "s"}) > ({p.key.request}, '{p.key.generation}', '{p.operation}')"
  let historySql := (Hydra.Sql.Postgres.sqlHex? w.history).toOption.getD "NULL::bytea"
  s!"SELECT json_build_array(encode(uuid_send(p.lineage), 'hex'), encode(p.binding, 'hex'),
      COALESCE((SELECT json_agg({grantRow "g" "g"} ORDER BY {columns "g"})
        FROM (SELECT r.*, s.charges FROM {table}.slot_grants s
          JOIN {table}.recoverable_grants r USING (request_id, generation, operation)
          WHERE s.held AND s.request_id BETWEEN {w.minimum} AND {w.maximum} {lower} ORDER BY {columns "s"} LIMIT {limit}) g), '[]'::json))
    FROM {table}.pool p WHERE p.singleton AND uuid_send(p.lineage) = {historySql}
      AND p.binding = {Hydra.Sql.Postgres.sqlBytes w.binding}"

/-- One untrusted query reply, before checking the header and vector. -/
public structure Observation where
  /-- Ledger identity returned by the statement. -/
  history : String
  /-- Exact pool and limits bytes. -/
  binding : ByteArray
  /-- Successful comparisons observed as still held. -/
  rows : List Row

/-- Decode one complete response, including the header for an empty page. -/
public def parse (reply : String) : Except String Observation := do
  if reply.isEmpty then throw "missing held page"
  let #[history, binding, rows] ← (← Json.parse reply).getArr? | throw "missing held page"
  let some raw := Sql.decodeBlob (← fromJson? binding) | throw "invalid pool binding"
  return ⟨← fromJson? history, raw, ← (← rows.getArr?).toList.mapM decodeRow⟩

/-- One read-only statement. The range and history are checked before
query construction and the writer supplies the protected snapshot. -/
public def query (execute : Transaction) (w : Window)
    (after : Option Cursor) (limit : Nat) : IO Observation := do
  unless w.history.length == 32 && (Sql.decodeBlob w.history).isSome &&
      0 < limit && limit ≤ 1024 && w.minimum ≤ w.maximum &&
      after.all (fun c => decide (c.window = w ∧ w.minimum ≤ c.position.key.request ∧
        c.position.key.request ≤ w.maximum)) do
    throw (IO.userError "invalid held grant window or cursor")
  IO.ofExcept (parse (← execute (statement w (after.map Cursor.position) limit) true))

/-- Construct a window from an opened authority and its configured limits. -/
public def window (lineage : LedgerLineage) (pool : String)
    (limits : Array Limit) (minimum maximum : UInt64)
    (mode : Mode := .ordinary) : Window :=
  ⟨lineage.identity, pool, limits.qsort (fun a b => a.name < b.name), minimum, maximum, mode⟩

/-- The pool header guards even an empty page. The supplied transaction
must read one protected writer and the original reservation history. -/
public def read (execute : Transaction) (lineage : LedgerLineage)
    (pool : String) (limits : Array Limit) (minimum maximum : UInt64)
    (after : Option Cursor) (limit : Nat) (mode : Mode := .ordinary) : IO (List Row × Option Cursor) := do
  unless lineage.domain == table do throw (IO.userError "expected the named reservation ledger")
  let w := window lineage pool limits minimum maximum mode
  let observed ← query execute w after limit
  IO.ofExcept (checked w (after.map Cursor.position) limit observed.history observed.binding observed.rows)

end HeldPage

namespace Decision

open Lean (Json fromJson?)

/-- Inputs to the original comparison, including its generation. -/
public abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

/-- A successful comparison with the current state of its own hold. -/
public structure Grant where
  /-- The original request, assignment and exact charge vector. -/
  row : HeldPage.Row
  /-- Whether the corresponding physical allocation remains charged. -/
  held : Bool
  deriving DecidableEq

/-- A decision and one comparison, all at one statement snapshot. -/
public structure View where
  /-- Current authority, including a pending request without any winner. -/
  entry : Authorized.Entry
  /-- The latest successful comparison, even after release or completion. -/
  winner : Option Grant
  /-- The original answer classified against the requested call. -/
  receipt : Option GrantRecovery.Result
  /-- Physical hold of an exactly matched successful call, including a superseded one. -/
  charged : Option Bool
  deriving DecidableEq

private def Grant.valid (w : HeldPage.Window) (key : Key) (g : Grant) : Bool :=
  g.row.call.key == key && g.row.exact w &&
    g.row.assignment == g.row.call.request.expected.elim 0 Nat.succ

private def Grant.classify (g : Grant) (call : Call) :=
  GrantRecovery.Record.classify ⟨g.row.call.request, .granted g.row.assignment⟩ call.request

/-- The same operation must reproduce the winner's classification. An older
successful comparison has a strictly lower assignment and its own hold. -/
public def consistent (call : Call) (view : View) : Bool :=
  view.entry.assignment == view.winner.map (·.row.assignment) &&
  view.winner.all (fun g => g.row.call.operation != call.operation ||
    view.receipt == some (g.classify call)) &&
  match view.receipt with
  | some (.recorded (.granted a)) =>
    view.winner.any fun g =>
      if g.row.call.operation == call.operation then
        decide (g.row.call = call) && a == g.row.assignment && view.charged == some g.held
      else decide (a < g.row.assignment) && view.charged.isSome
  | _ => view.charged.isNone

private def parseGrant (window : HeldPage.Window) (key : Key) (json : Json) :
    Except String (Option Grant) := do
  if json == .null then return none
  let #[row, held] ← json.getArr? | throw "invalid grant observation"
  let result : Grant := ⟨← HeldPage.decodeRow row, ← fromJson? held⟩
  unless result.valid window key do throw "invalid winning or historical comparison"
  return some result

public def parse (w : HeldPage.Window) (call : Call) (answer : String) : IO View := do
  if answer.isEmpty then throw (IO.userError "missing named decision history or pool binding")
  let invalid := IO.userError "inconsistent named grant decision"
  let json ← IO.ofExcept <|
    (Json.parse answer).mapError fun err =>
      s!"inconsistent named grant decision (bytes={answer.utf8ByteSize}): {err}"
  let .ok #[status, current, comparison, original] := json.getArr?
    | throw (IO.userError s!"inconsistent named grant decision (bytes={answer.utf8ByteSize}): expected 4-element JSON array")
  let entry ← Sql.parseAuthorityEntry (← IO.ofExcept (fromJson? status))
  let winner ← IO.ofExcept (parseGrant w call.key current)
  let receipt ← Sql.parseGrantReceiptLookup (← IO.ofExcept (fromJson? comparison))
  let charged ← match receipt with
    | some (.recorded (.granted a)) => do
      let some grant ← IO.ofExcept (parseGrant w call.key original) | throw invalid
      unless grant.row.call = call ∧ grant.row.assignment = a do throw invalid
      pure (some grant.held)
    | _ => pure none
  return ⟨entry, winner, receipt, charged⟩

public def statement (w : HeldPage.Window) (call : Call) (descriptor : String) :=
  let key := call.key
  let descriptorSql := (Hydra.Sql.Postgres.sqlHex? descriptor).toOption.getD "NULL::bytea"
  let historySql := (Hydra.Sql.Postgres.sqlHex? w.history).toOption.getD "NULL::bytea"
  let compare := Postgres.classifyGrantReceipt "c" (toString call.request.claimant)
    (Sql.assignmentLiteral call.request.expected) descriptorSql
  s!"SELECT json_build_array(
      CASE WHEN r.winning_operation IS NULL THEN coalesce(r.state, 'unknown')
        WHEN g.assignment IS NOT NULL THEN concat(r.state, ':', g.assignment) ELSE 'invalid' END,
      CASE WHEN r.winning_operation IS NOT NULL THEN json_build_array({HeldPage.grantRow "g" "s"}, s.held) END,
      CASE WHEN c.operation IS NULL THEN 'unrecorded'
        WHEN h.held IS NULL OR (c.assignment IS NULL AND h.held) THEN 'invalid' ELSE {compare} END,
      CASE WHEN c.assignment IS NOT NULL THEN json_build_array({HeldPage.grantRow "c" "h"}, h.held) END)
    FROM {table}.pool p
    LEFT JOIN {table}.recoverable_requests r ON (r.request_id, r.generation) = ({key.request}, {key.generation})
    LEFT JOIN {table}.recoverable_grants g ON (g.request_id, g.generation, g.operation) = (r.request_id, r.generation, r.winning_operation)
    LEFT JOIN {table}.slot_grants s ON (s.request_id, s.generation, s.operation) = (g.request_id, g.generation, g.operation)
    LEFT JOIN {table}.recoverable_grants c ON (c.request_id, c.generation, c.operation) = (r.request_id, r.generation, {call.operation})
    LEFT JOIN {table}.slot_grants h ON (h.request_id, h.generation, h.operation) = (c.request_id, c.generation, c.operation)
    WHERE p.singleton AND uuid_send(p.lineage) = {historySql} AND p.binding = {Hydra.Sql.Postgres.sqlBytes w.binding}"

private def query (execute : Transaction) (lineage : LedgerLineage)
    (pool : String) (limits : Array Limit) (call : Call) (mode : Mode) : IO View := do
  unless lineage.domain == table do throw (IO.userError "expected the named reservation ledger")
  Postgres.requireHexIdentity "expected the named reservation ledger" lineage.identity
  let w := HeldPage.window lineage pool limits call.key.request call.key.request mode
  let encoded ← Sql.encodeDispatchDescriptor call.request.descriptor
  parse w call (← execute (statement w call encoded) true)

/-- Observe only the original named ledger, canonical pool and selected mode. The caller
separately establishes enrollment and registration history correspondence. -/
public def read (execute : Transaction) (lineage : LedgerLineage)
    (pool : String) (limits : Array Limit) (call : Call) (mode : Mode := .ordinary) : IO View := do
  let result ← query execute lineage pool limits call mode
  unless consistent call result do throw (IO.userError "inconsistent named grant decision")
  return result

end Decision

namespace Launch

open Hydra.Agent.RecoveryPostgres
open ResourceReservation (Limit Load)

private structure Adapter where
  limits : Array Limit
  lineage : LedgerLineage
  execute : Transaction

private opaque representation : Σ carrier : Type, Adapter ≃ carrier := ⟨Adapter, Equiv.refl _⟩

/-- One history for named charges, exact success references and managed permissions. -/
public def Pool := representation.1

private def Pool.adapter (pool : Pool) : Adapter := representation.2.symm pool

/-- Open a new or previously managed pool. Use a protected READ COMMITTED
transaction on one retained writer, with replies after durable commit.
Authenticate callers and validate the evidence of completion and drain. -/
public def openWith (transaction : Transaction) (pool : String) (limits : Array Limit) :
    IO Pool := do
  let (limits, lineage, execute) ← provision transaction pool limits (some (schema .named))
  return representation.2 ⟨limits, lineage, execute⟩

/-- Attach an already-pinned transaction adapter without re-provisioning. -/
public def attachWith (limits : Array Limit) (lineage : LedgerLineage)
    (execute : Transaction) : Pool :=
  representation.2 ⟨limits, lineage, execute⟩

/-- Completion status and exact result reference survive retirement and settlement. -/
public def Pool.store (pool : Pool) : ReservedEvidenceStore UInt64 UInt64 String ByteArray :=
  let execute := pool.adapter.execute
  ReservedPostgres.mkStore scope execute
    (fun k op req => grant execute pool.adapter.limits k op req)
    (Postgres.Evidence.resolve table execute)
    (Postgres.Evidence.read table execute)
    (release execute)
    (lineage := some pool.adapter.lineage)

/-- One launch permission per exact dispatch. Acquisition requires a
managed execution occurrence. Unmanaged claims are always refused. -/
public def Pool.journal (pool : Pool) : Hydra.Agent.Recovery.Journal UInt64 UInt64 String :=
  launchJournal .named pool.adapter.execute (some pool.adapter.lineage)

/-- Every resource total on the same history as the journal. -/
public def Pool.capacity (pool : Pool) : IO (Array Load) :=
  ResourceReservedPostgres.capacity pool.adapter.execute pool.adapter.limits

/-- Check the exact held assignment and its complete retained charge vector. -/
public def Pool.winnerWhileHeld (pool : Pool) (key : Key) (dispatch : GrantRecovery.Dispatch UInt64 UInt64 String) :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) :=
  ResourceReservedPostgres.winnerWhileHeld pool.adapter.execute pool.adapter.limits key dispatch

/-- Observe a consumed permission for the still-held pending winner.
The execution boundary must independently arbitrate entry against drain. -/
public def Pool.readLaunchable (pool : Pool) (key : Key) (dispatch : GrantRecovery.Dispatch UInt64 UInt64 String) :
    IO (Option Hydra.Agent.Recovery.ManagedPermission) :=
  readLaunchableIn .named pool.adapter.execute key dispatch "true"

end Launch

/-- A trusted backend adapter can lock auxiliary writer state and supply a
predicate over that state at the turnover comparison. Both run in the same
transaction as the pool update. The locks must follow the pool lock. -/
public structure TurnoverGuard where
  /-- Lock the auxiliary inventory used by the condition. -/
  lock : String
  /-- SQL boolean expression selecting an eligible successor. -/
  condition : String

private def turnoverAddress (row : String) (call : Hydra.GrantProposal.Call UInt64 UInt64 String) : String :=
  s!"({row}.request_id, {row}.generation, {row}.operation) = " ++
    s!"({call.key.request}, {call.key.generation}, {call.operation})"

private def turnoverReceipt (row : String) (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (descriptor : String)
    (assignment : Nat) : String :=
  let descriptorSql := (Hydra.Sql.Postgres.sqlHex? descriptor).toOption.getD "NULL::bytea"
  s!"{turnoverAddress row call} AND {row}.claimant = {call.request.claimant}
    AND {row}.expected IS NOT DISTINCT FROM {Sql.assignmentLiteral call.request.expected}
    AND {row}.descriptor = {descriptorSql} AND {row}.assignment = {assignment}"

private def turnoverComparison (old next : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Authorized.Assignment) : Bool :=
  Sql.turnoverComparison old.key next.key old.operation next.operation
    old.request.claimant next.request.claimant next.request.expected assignment

private def turnoverWriter (transaction : Transaction) (pool : String) (limits : Array Limit) (identity : String) :
    IO (Array Limit × Transaction) := do
  Postgres.requireHexIdentity "invalid PostgreSQL named ledger binding" identity
  let limits ← ordered pool limits
  let (_, execute) := pinned transaction (bytes (poolBinding pool limits .ordinary)) identity false
  return (limits, execute)

private def turnoverStatement (guard : TurnoverGuard) (old next : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Nat)
    (before after demand evidence : String) : String :=
  let afterSql := (Hydra.Sql.Postgres.sqlHex? after).toOption.getD "NULL::bytea"
  let evidenceSql := (Hydra.Sql.Postgres.sqlHex? evidence).toOption.getD "NULL::bytea"
  let key := s!"r.request_id = {old.key.request} AND r.generation = {old.key.generation}"
  let source := turnoverReceipt "g" old before assignment
  let target := turnoverReceipt "g" next after assignment.succ
  let slotJoin := s!"JOIN {table}.slot_grants s USING (request_id, generation, operation)"
  let original := s!"SELECT 1 FROM {table}.recoverable_grants g {slotJoin} WHERE {source}"
  let successor := s!"SELECT 1 FROM {table}.recoverable_grants g {slotJoin} WHERE {target}"
  lock ++ guard.lock ++ s!"
  DO $turnover$
  DECLARE charge bigint[] := {demand}; result text;
  BEGIN
    PERFORM set_config('hydra.turnover_applied', 'false', true);
    PERFORM FROM {table}.recoverable_requests r
      WHERE {key} AND r.state = 'pending' AND r.winning_operation = {old.operation} FOR UPDATE;
    IF NOT FOUND THEN RETURN; END IF;
    IF NOT EXISTS ({original} AND s.held AND s.charges IS NOT DISTINCT FROM charge)
      OR EXISTS (SELECT 1 FROM {table}.recoverable_grants g WHERE {turnoverAddress "g" next})
      OR ({guard.condition}) IS NOT TRUE THEN RETURN; END IF;
    result := {table}.record_grant_request({next.key.request}, {next.key.generation}, {next.operation},
      {next.request.claimant}, {Sql.assignmentLiteral next.request.expected}, {afterSql});
    IF result IS DISTINCT FROM '{assignment.succ}' THEN RAISE EXCEPTION 'unexpected PostgreSQL turnover receipt'; END IF;
    UPDATE {table}.slot_grants s SET held = false WHERE {turnoverAddress "s" old} AND s.held;
    IF NOT FOUND THEN RAISE EXCEPTION 'missing PostgreSQL turnover release'; END IF;
    INSERT INTO {table}.slot_grants(request_id, generation, operation, held, charges)
      VALUES ({next.key.request}, {next.key.generation}, {next.operation}, true, charge);
    INSERT INTO {table}.turnover_receipts(request_id, generation, operation, predecessor, evidence)
      VALUES ({next.key.request}, {next.key.generation}, {next.operation}, {old.operation}, {evidenceSql});
    IF NOT EXISTS ({original} AND NOT s.held AND s.charges IS NOT DISTINCT FROM charge)
      OR NOT EXISTS ({successor} AND s.held AND s.charges IS NOT DISTINCT FROM charge)
      OR NOT EXISTS (SELECT FROM {table}.recoverable_requests r WHERE {key}
          AND r.state = 'pending' AND r.winning_operation = {next.operation})
      OR NOT EXISTS (SELECT FROM {table}.turnover_receipts p WHERE {turnoverAddress "p" next}
          AND p.predecessor = {old.operation} AND p.evidence = {evidenceSql}) THEN
      RAISE EXCEPTION 'missing PostgreSQL turnover charges, winner or receipt';
    END IF;
    PERFORM set_config('hydra.turnover_applied', 'true', true);
  END $turnover$;
  SELECT current_setting('hydra.turnover_applied');"

/-- Enable provenance for future turnovers on an existing ordinary ledger.
Earlier grants and earlier transfers supply no record at this boundary. -/
public def provisionTurnoverReceipts (transaction : Transaction) (pool : String) (limits : Array Limit)
    (identity : String) : IO Unit := do
  let (_, execute) ← turnoverWriter transaction pool limits identity
  let result ← execute (lock ++ s!"
    CREATE TABLE IF NOT EXISTS {table}.turnover_receipts (
      request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
      operation numeric(20,0) NOT NULL, predecessor numeric(20,0) NOT NULL,
      evidence bytea NOT NULL CHECK (octet_length(evidence) > 0),
      PRIMARY KEY (request_id, generation, operation), CHECK (operation <> predecessor),
      FOREIGN KEY (request_id, generation, operation) REFERENCES {table}.recoverable_grants (request_id, generation, operation),
      FOREIGN KEY (request_id, generation, predecessor) REFERENCES {table}.recoverable_grants (request_id, generation, operation));
    CREATE OR REPLACE FUNCTION {table}.retain_turnover() RETURNS trigger LANGUAGE plpgsql AS $keep$
    BEGIN RAISE EXCEPTION 'immutable turnover receipt'; END $keep$;
    CREATE OR REPLACE TRIGGER retain_turnover BEFORE UPDATE OR DELETE OR TRUNCATE
      ON {table}.turnover_receipts FOR EACH STATEMENT EXECUTE FUNCTION {table}.retain_turnover();
    SELECT 'installed'") false
  unless result == "installed" do throw (IO.userError "unconfirmed PostgreSQL turnover receipt installation")

/-- Transfer an exact pending charged grant to the conditional successor on
one protected ordinary ledger. The whole charge vector is preserved even
when the pool is saturated. Failed comparisons record no grant. A lost
reply requires an exact turnover receipt read. The caller supplies trusted
physical retirement evidence and authorization for the next descriptor. -/
public def turnoverWhen (transaction : Transaction) (pool : String) (limits : Array Limit) (identity : String)
    (old : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Authorized.Assignment)
    (next : Hydra.GrantProposal.Call UInt64 UInt64 String) (guard : TurnoverGuard)
    (evidence : ByteArray) : IO Bool := do
  unless turnoverComparison old next assignment do return false
  if evidence.isEmpty then throw (IO.userError "empty PostgreSQL turnover evidence")
  let (limits, execute) ← turnoverWriter transaction pool limits identity
  let prior ← IO.ofExcept (chargeVector limits old.request.descriptor)
  let demand ← IO.ofExcept (chargeVector limits next.request.descriptor)
  unless prior == demand do return false
  let before ← Sql.encodeDispatchDescriptor old.request.descriptor
  let after ← Sql.encodeDispatchDescriptor next.request.descriptor
  let demand := vector (demand.map fun n => n.elim "NULL" toString)
  let answer ← execute (turnoverStatement guard old next assignment before after demand (Sql.encodeBlob evidence)) false
  Sql.parseBoolIO "true" "false" "unconfirmed PostgreSQL turnover" answer

/-- Recover the evidence from the same transaction as this exact grant pair's
turnover. The immutable comparison has the same meaning after later release
or resolution of the successor. The pool must explicitly provision receipts. -/
public def readTurnoverReceipt (transaction : Transaction) (pool : String) (limits : Array Limit)
    (identity : String) (old : Hydra.GrantProposal.Call UInt64 UInt64 String)
    (assignment : Authorized.Assignment) (next : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    IO (Option ByteArray) := do
  unless turnoverComparison old next assignment do return none
  let (_, execute) ← turnoverWriter transaction pool limits identity
  let before ← Sql.encodeDispatchDescriptor old.request.descriptor
  let after ← Sql.encodeDispatchDescriptor next.request.descriptor
  let result ← execute s!"SELECT COALESCE((SELECT encode(p.evidence, 'hex') FROM {table}.turnover_receipts p
      JOIN {table}.recoverable_grants o ON (p.request_id, p.generation, p.predecessor) = (o.request_id, o.generation, o.operation)
      JOIN {table}.recoverable_grants n ON (p.request_id, p.generation, p.operation) = (n.request_id, n.generation, n.operation)
      WHERE {turnoverReceipt "o" old before assignment} AND {turnoverReceipt "n" next after assignment.succ}), 'none')" false
  if result == "none" then return none
  let some evidence := Sql.decodeBlob result | throw (IO.userError "invalid PostgreSQL turnover receipt")
  if evidence.isEmpty then throw (IO.userError "empty PostgreSQL turnover receipt")
  return some evidence

end Hydra.Completion.ResourceReservedPostgres
