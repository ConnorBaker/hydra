module

public import HydraCompletionApi.Reserved
public import HydraCompletionPostgres.Store
import all HydraCompletionPostgres.Store
import HydraSqlApi.Identifier
import HydraSqlPostgres.Codec
import HydraCompletionSql.Codec

/-! One durable unit-slot pool on the configured PostgreSQL writer. Its
recoverable authority has a dedicated schema. The pool retains a tag for each
grant comparison and charges each successful assignment until exact settlement. -/

namespace Hydra.Completion.ReservedPostgres

open Hydra.Sql.Postgres (Transaction)

-- Launch-mode DDL must take its pool lock before touching the dependent
-- tag table. Even CREATE INDEX IF NOT EXISTS takes a conflicting ShareLock.
private def schema (schemaName : String) (poolBinding := "") : String := s!"
CREATE TABLE IF NOT EXISTS {schemaName}.slot_pool (
  singleton boolean PRIMARY KEY CHECK (singleton), name bytea NOT NULL,
  slots numeric(20, 0) NOT NULL CHECK (slots BETWEEN 0 AND 18446744073709551615));{poolBinding}
CREATE TABLE IF NOT EXISTS {schemaName}.slot_grants (
  request_id numeric(20, 0) NOT NULL, generation numeric(20, 0) NOT NULL,
  operation numeric(20, 0) NOT NULL, held boolean NOT NULL,
  PRIMARY KEY (request_id, generation, operation),
  FOREIGN KEY (request_id, generation, operation)
    REFERENCES {schemaName}.recoverable_grants (request_id, generation, operation));
CREATE INDEX IF NOT EXISTS slot_grants_held ON {schemaName}.slot_grants (held) WHERE held;
CREATE OR REPLACE FUNCTION {schemaName}.require_slot_grant() RETURNS trigger LANGUAGE plpgsql AS $require_slot$
BEGIN
  IF NOT EXISTS (SELECT 1 FROM {schemaName}.slot_grants
      WHERE (request_id, generation, operation) = (NEW.request_id, NEW.generation, NEW.operation)) THEN
    RAISE EXCEPTION 'grant receipt requires the configured slot pool';
  END IF;
  RETURN NULL;
END;
$require_slot$;
DO $activate_pool$
BEGIN
  IF NOT EXISTS (SELECT 1 FROM pg_trigger WHERE tgname = 'require_slot_grant'
      AND tgrelid = '{schemaName}.recoverable_grants'::regclass) THEN
    LOCK TABLE {schemaName}.recoverable_grants IN SHARE ROW EXCLUSIVE MODE;
    IF EXISTS (SELECT 1 FROM {schemaName}.recoverable_grants) THEN
      RAISE EXCEPTION 'slot pool mode requires a recoverable history without grant receipts';
    END IF;
    CREATE CONSTRAINT TRIGGER require_slot_grant AFTER INSERT ON {schemaName}.recoverable_grants
      DEFERRABLE INITIALLY DEFERRED FOR EACH ROW EXECUTE FUNCTION {schemaName}.require_slot_grant();
  END IF;
END;
$activate_pool$;
CREATE OR REPLACE FUNCTION {schemaName}.reserve_slot_grant(
  input_request numeric, input_generation numeric, input_operation numeric,
  input_claimant numeric, input_expected text, input_descriptor bytea
) RETURNS text LANGUAGE plpgsql VOLATILE AS $reserve_slot$
DECLARE quota numeric; receipt text;
BEGIN
  SELECT slots INTO STRICT quota FROM {schemaName}.slot_pool WHERE singleton FOR UPDATE;
  IF EXISTS (SELECT 1 FROM {schemaName}.slot_grants
      WHERE (request_id, generation, operation) = (input_request, input_generation, input_operation)) THEN
    -- A retained tag (even released) names one immutable comparison. Avoid
    -- a placeholder write and generation lock, but only for ordinary writers.
    -- Probe *after* locking the pool: a missed early read could otherwise keep
    -- relation locks while waiting for the pool, inverting maintenance order.
    IF current_setting('transaction_isolation') = 'read committed'
        AND NOT row_security_active('{schemaName}.recoverable_requests')
        AND NOT row_security_active('{schemaName}.recoverable_grants')
        AND has_table_privilege('{schemaName}.recoverable_requests', 'SELECT')
        AND has_table_privilege('{schemaName}.recoverable_requests', 'INSERT')
        AND has_table_privilege('{schemaName}.recoverable_requests', 'UPDATE')
        AND has_table_privilege('{schemaName}.recoverable_grants', 'SELECT')
        AND has_function_privilege('{schemaName}.record_grant_request(numeric,numeric,numeric,numeric,text,bytea)', 'EXECUTE') THEN
      SELECT {Postgres.classifyGrantReceipt "g" "input_claimant" "input_expected" "input_descriptor"} INTO STRICT receipt
      FROM {schemaName}.recoverable_grants AS g
      WHERE (g.request_id, g.generation, g.operation) = (input_request, input_generation, input_operation);
      RETURN receipt;
    END IF;
    RETURN {schemaName}.record_grant_request(input_request, input_generation, input_operation,
      input_claimant, input_expected, input_descriptor);
  END IF;
  IF (SELECT count(*) FROM {schemaName}.slot_grants WHERE held) >= quota THEN RETURN 'reservation-refused'; END IF;
  receipt := {schemaName}.record_grant_request(input_request, input_generation, input_operation,
    input_claimant, input_expected, input_descriptor);
  INSERT INTO {schemaName}.slot_grants (request_id, generation, operation, held)
    SELECT request_id, generation, operation, assignment IS NOT NULL FROM {schemaName}.recoverable_grants
    WHERE (request_id, generation, operation) = (input_request, input_generation, input_operation);
  RETURN receipt;
END;
$reserve_slot$;
CREATE OR REPLACE FUNCTION {schemaName}.release_slot_grant(
  input_request numeric, input_generation numeric, input_assignment text
) RETURNS boolean LANGUAGE plpgsql VOLATILE AS $release_slot$
BEGIN
  PERFORM 1 FROM {schemaName}.slot_pool WHERE singleton FOR UPDATE;
  UPDATE {schemaName}.slot_grants AS s SET held = false FROM {schemaName}.recoverable_grants AS g
    WHERE (s.request_id, s.generation, s.operation) = (g.request_id, g.generation, g.operation)
      AND s.held AND (g.request_id, g.generation) = (input_request, input_generation)
      AND g.assignment::text = input_assignment;
  RETURN FOUND;
END;
$release_slot$;
"

private def grant (schemaName : String) (execute : Transaction) (key : Key) (operation : UInt64)
    (request : GrantRecovery.Request UInt64 String) : IO ReservedGrant.Result := do
  let _ ← Sql.encodeDispatchDescriptor request.descriptor
  let expected := Sql.assignmentLiteral request.expected
  let command := s!"SELECT {schemaName}.reserve_slot_grant(
    {key.request}, {key.generation}, {operation}, {request.claimant},
    {expected}, {Hydra.Sql.Postgres.sqlUtf8Bytes request.descriptor})"
  let answer ← execute command false
  if answer == "reservation-refused" then return .reservationRefused
  return .grant (← Sql.parseGrantResult answer)

public def lookupGrantReceipt (schemaName : String) (execute : Transaction)
    (key : Key) (operation : UInt64)
    (request : GrantRecovery.Request UInt64 String) : IO (Option GrantRecovery.Result) := do
  let _ ← Sql.encodeDispatchDescriptor request.descriptor
  let expected := Sql.assignmentLiteral request.expected
  let classify := Postgres.classifyGrantReceipt "g" (toString request.claimant) expected
    (Hydra.Sql.Postgres.sqlUtf8Bytes request.descriptor)
  let command := s!"SELECT COALESCE((
    SELECT {classify} FROM {schemaName}.recoverable_grants AS g
    WHERE (g.request_id, g.generation, g.operation) = ({key.request}, {key.generation}, {operation})
  ), 'unrecorded')"
  Sql.parseGrantReceiptLookup (← execute command true)

private def heldGrantJoin (schemaName : String) : String := s!"
    JOIN {schemaName}.slot_grants AS s
      ON (g.request_id, g.generation, g.operation) = (s.request_id, s.generation, s.operation)
      AND s.held"

public def dispatch (scope : Postgres.RecoverableNamespace) (execute : Transaction) (key : Key) :
    IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)) := do
  let schemaName := scope.sqlName
  let command := s!"SELECT COALESCE((
    SELECT {Postgres.dispatchSelect "g"}
    FROM {schemaName}.recoverable_requests AS r {Postgres.winningGrantJoin scope} {heldGrantJoin schemaName}
    WHERE (r.request_id, r.generation) = ({key.request}, {key.generation}) AND r.state = 'pending'
  ), 'none')"
  Sql.parseDispatch (← execute command true)

public def discover (scope : Postgres.RecoverableNamespace) (execute : Transaction) :
    IO (Array Key) := do
  let schemaName := scope.sqlName
  let command := s!"SELECT concat(r.request_id, ':', r.generation)
    FROM {schemaName}.recoverable_requests AS r {Postgres.winningGrantJoin scope} {heldGrantJoin schemaName}
    WHERE r.state = 'pending'"
  Sql.parseDispatchKeys (← execute command true)

public def authority (schemaName : String) (execute : Transaction) (key : Key) :
    IO Authorized.Entry := do
  let command := s!"SELECT COALESCE((SELECT CASE
      WHEN r.state = 'unknown' THEN 'unknown'
      WHEN r.state = 'pending' AND r.winning_operation IS NULL THEN 'pending'
      WHEN g.assignment IS NOT NULL THEN concat(r.state, ':', g.assignment) ELSE 'invalid' END
    FROM {schemaName}.recoverable_requests AS r LEFT JOIN {schemaName}.recoverable_grants AS g
      ON (r.request_id, r.generation, r.winning_operation) = (g.request_id, g.generation, g.operation)
    WHERE (r.request_id, r.generation) = ({key.request}, {key.generation})), 'unknown')"
  Sql.parseAuthorityEntry (← execute command true)

private def release (schemaName : String) (execute : Transaction) (key : Key)
    (assignment : Authorized.Assignment) : IO Bool := do
  let command := s!"SELECT {schemaName}.release_slot_grant(
    {key.request}, {key.generation}, '{assignment}')"
  match ← execute command false with
  | "t" => return true
  | "f" => return false
  | _ => throw (IO.userError "invalid slot release response from PostgreSQL completion store")

public def held (schemaName : String) (execute : Transaction) :
    IO (Array (Key × Authorized.Assignment)) := do
  let command := s!"SELECT concat(g.request_id, ':', g.generation, ':', g.assignment)
    FROM {schemaName}.recoverable_grants AS g {heldGrantJoin schemaName}"
  Sql.parseHeldSlots "invalid held slot from PostgreSQL completion store" (← execute command true)

/-- Shared `ReservedStore` assembly for all PostgreSQL completion pools
(`Reserved`, `Evidence`, `ResourceReserved.ordinary`, and `ResourceReserved.Pool.store`). -/
@[expose] public def mkStore {Decision Read : Type}
    (scope : Postgres.RecoverableNamespace) (execute : Transaction)
    (grant : Key → UInt64 → GrantRecovery.Request UInt64 String → IO ReservedGrant.Result)
    (resolve : Key → UInt64 → Authorized.Assignment → Decision → IO Authorized.ResolveResult)
    (read : Key → IO Read)
    (release : Key → Authorized.Assignment → IO Bool)
    (lineage : Option LedgerLineage := none) :
    ReservedStoreM IO UInt64 UInt64 String Decision Read :=
  let schemaName := scope.sqlName
  { lineage
    reserve := Postgres.reserveRecoverable scope execute
    grant
    lookupGrantReceipt := lookupGrantReceipt schemaName execute
    dispatch := dispatch scope execute
    discover := discover scope execute
    authority := authority schemaName execute
    resolve
    read
    release
    held := held schemaName execute }

private def openAt (scope : Postgres.RecoverableNamespace) (execute : Transaction)
    (pool : String) (slots : UInt64) (extension := "") (poolBinding := "") : IO ReservedStore := do
  let schemaName := scope.sqlName
  let name ← Sql.encodeDispatchDescriptor pool
  let nameSql := Hydra.Sql.Postgres.sqlUtf8Bytes pool
  let configure := s!"
    INSERT INTO {schemaName}.slot_pool (singleton, name, slots)
    VALUES (true, {nameSql}, {slots}) ON CONFLICT (singleton) DO NOTHING;
    DO $check_pool$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM {schemaName}.slot_pool
          WHERE singleton AND name = {nameSql} AND slots = {slots}) THEN
        RAISE EXCEPTION 'PostgreSQL completion ledger already owns a different slot pool';
      END IF;
    END $check_pool$;
    SELECT concat(encode(name, 'hex'), ':', slots) FROM {schemaName}.slot_pool WHERE singleton;"
  unless (← execute
      (Postgres.recoverableSchema scope ++ schema schemaName poolBinding ++ extension ++ configure) false) == s!"{name}:{slots}" do
    throw (IO.userError "PostgreSQL completion ledger already owns a different slot pool")
  return mkStore scope execute
    (grant schemaName execute)
    (Postgres.resolveRecoverable scope execute)
    (Postgres.readUsing (execute · true) s!"{schemaName}.recoverable_requests")
    (release schemaName execute)

/-- Configure one named pool with an immutable slot quota and reopen it with
the same name and quota through the supplied PostgreSQL transaction port. -/
public def openWith (execute : Transaction) (pool : String) (slots : UInt64) :
    IO ReservedStore :=
  openAt .reserved execute pool slots

/-- Use the separate evaluator authority. Provisioning can compare the
gateway policy in the same transaction as the pool. -/
public def openEvaluationWith (execute : Transaction) (pool : String) (slots : UInt64)
    (bootstrap : String) : IO ReservedStore :=
  openAt .reservedEvaluation execute pool slots bootstrap

end Hydra.Completion.ReservedPostgres
