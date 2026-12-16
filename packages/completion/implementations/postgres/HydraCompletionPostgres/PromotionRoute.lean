module

public import HydraSqlPostgres.Transaction
public import HydraCompletionPromotion.Route
import HydraCompletionSql.PromotionJson
public import HydraCompletionSql.RouteObservation
import all Init.System.ST
import HydraSql.Batch
import Lean.Data.Json

/-! A promotion route authority reachable independently of the data writer.
The transaction provider supplies the current, exclusively admitted authority
and protects acknowledged route transactions under its deployment fault policy.
This adapter serializes reservations and publication within that authority. -/

namespace Hydra.Completion.PromotionRoute.Postgres

open Hydra.Sql.Postgres (Transaction)
open Hydra.Completion.Promotion
open Lean (FromJson ToJson toJson)

/-- The logical PostgreSQL route database. Physical PostgreSQL replication
preserves this system identifier and database name across writer replacement. -/
public structure Identity where
  /-- The system identifier of the cluster that owns route records. -/
  systemId : Nat
  /-- The name of the database within that cluster. -/
  database : String
  deriving DecidableEq, FromJson, ToJson

/-- Reject malformed route authority identifiers before connecting. -/
public def Identity.valid (identity : Identity) : Bool :=
  identity.systemId > 0 && identity.systemId < UInt64.size && !identity.database.isEmpty &&
    !identity.database.contains '\x00'

public def schema : String := r#"
DO $$ BEGIN PERFORM pg_advisory_xact_lock(218913221, 0); END $$;
CREATE SCHEMA IF NOT EXISTS hydra_promotion_route;
CREATE TABLE IF NOT EXISTS hydra_promotion_route.routes (
  id bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
  scope bytea NOT NULL,
  initial_route bytea NOT NULL,
  initial_position bytea NOT NULL,
  current_route bytea NOT NULL,
  protected_position bytea NOT NULL,
  pending_operation bigint
);
CREATE INDEX IF NOT EXISTS route_scope_lookup ON hydra_promotion_route.routes (md5(scope));

CREATE TABLE IF NOT EXISTS hydra_promotion_route.operations (
  id bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
  route_id bigint NOT NULL REFERENCES hydra_promotion_route.routes (id),
  operation bytea NOT NULL,
  request bytea NOT NULL,
  receipt bytea
);
CREATE INDEX IF NOT EXISTS route_operation_lookup
  ON hydra_promotion_route.operations (route_id, md5(operation));
CREATE UNIQUE INDEX IF NOT EXISTS one_pending_operation
  ON hydra_promotion_route.operations (route_id) WHERE receipt IS NULL;

CREATE OR REPLACE FUNCTION hydra_promotion_route.provision(
  wanted_scope bytea, wanted_route bytea, wanted_position bytea
) RETURNS text LANGUAGE plpgsql VOLATILE SET search_path = pg_catalog, pg_temp AS $provision$
DECLARE
  route hydra_promotion_route.routes%ROWTYPE;
BEGIN
  -- Serialize creation before there is a row to lock. Hash collisions only
  -- serialize unrelated scopes. Scope identity always compares full bytes.
  PERFORM pg_advisory_xact_lock(218913222, hashtext(encode(wanted_scope, 'hex')));
  SELECT * INTO route FROM hydra_promotion_route.routes
    WHERE md5(scope) = md5(wanted_scope) AND scope = wanted_scope;
  IF FOUND THEN
    IF route.initial_route = wanted_route AND route.initial_position = wanted_position THEN
      RETURN 'existing';
    END IF;
    RETURN 'conflict';
  END IF;
  INSERT INTO hydra_promotion_route.routes
    (scope, initial_route, initial_position, current_route, protected_position)
    VALUES (wanted_scope, wanted_route, wanted_position, wanted_route, wanted_position)
    RETURNING * INTO STRICT route;
  IF route.scope <> wanted_scope OR route.initial_route <> wanted_route
      OR route.initial_position <> wanted_position OR route.current_route <> wanted_route
      OR route.protected_position <> wanted_position OR route.pending_operation IS NOT NULL THEN
    RAISE EXCEPTION 'incorrect PostgreSQL promotion binding';
  END IF;
  RETURN 'created';
END;
$provision$;

CREATE OR REPLACE FUNCTION hydra_promotion_route.reserve(
  wanted_scope bytea, wanted_operation bytea, wanted_request bytea,
  expected_route bytea, expected_position bytea, eligible boolean
) RETURNS text LANGUAGE plpgsql VOLATILE SET search_path = pg_catalog, pg_temp AS $reserve$
DECLARE
  route hydra_promotion_route.routes%ROWTYPE;
  recorded hydra_promotion_route.operations%ROWTYPE;
  reserved bigint;
BEGIN
  SELECT * INTO route FROM hydra_promotion_route.routes
    WHERE md5(scope) = md5(wanted_scope) AND scope = wanted_scope FOR UPDATE;
  IF NOT FOUND THEN RETURN 'refused'; END IF;
  SELECT * INTO recorded FROM hydra_promotion_route.operations
    WHERE route_id = route.id AND md5(operation) = md5(wanted_operation) AND operation = wanted_operation;
  IF FOUND THEN
    IF recorded.request <> wanted_request THEN RETURN 'conflict'; END IF;
    IF recorded.receipt IS NOT NULL THEN RETURN 'completed:' || encode(recorded.receipt, 'hex'); END IF;
    IF route.pending_operation = recorded.id AND route.current_route = expected_route
        AND route.protected_position = expected_position THEN
      RETURN 'pending';
    END IF;
    RAISE EXCEPTION 'inconsistent PostgreSQL promotion reservation';
  END IF;
  IF NOT eligible OR route.pending_operation IS NOT NULL OR route.current_route <> expected_route
      OR route.protected_position <> expected_position THEN
    RETURN 'refused';
  END IF;
  INSERT INTO hydra_promotion_route.operations (route_id, operation, request)
    VALUES (route.id, wanted_operation, wanted_request) RETURNING id INTO STRICT reserved;
  UPDATE hydra_promotion_route.routes SET pending_operation = reserved WHERE id = route.id;
  IF NOT FOUND THEN RAISE EXCEPTION 'missing PostgreSQL promotion withdrawal'; END IF;
  PERFORM 1 FROM hydra_promotion_route.routes r JOIN hydra_promotion_route.operations o
    ON (r.id, r.pending_operation) = (o.route_id, o.id)
    WHERE r.id = route.id AND r.scope = wanted_scope AND r.current_route = expected_route
      AND r.protected_position = expected_position AND r.initial_route = route.initial_route
      AND r.initial_position = route.initial_position AND o.id = reserved
      AND o.operation = wanted_operation AND o.request = wanted_request AND o.receipt IS NULL;
  IF NOT FOUND THEN RAISE EXCEPTION 'incorrect PostgreSQL promotion withdrawal'; END IF;
  RETURN 'pending';
END;
$reserve$;

CREATE OR REPLACE FUNCTION hydra_promotion_route.publish(
  wanted_scope bytea, wanted_operation bytea, wanted_request bytea,
  expected_route bytea, expected_position bytea, replacement bytea,
  protected_cut bytea, proposed_receipt bytea
) RETURNS text LANGUAGE plpgsql VOLATILE SET search_path = pg_catalog, pg_temp AS $publish$
DECLARE
  route hydra_promotion_route.routes%ROWTYPE;
  recorded hydra_promotion_route.operations%ROWTYPE;
BEGIN
  SELECT * INTO route FROM hydra_promotion_route.routes
    WHERE md5(scope) = md5(wanted_scope) AND scope = wanted_scope FOR UPDATE;
  IF NOT FOUND THEN RETURN 'refused'; END IF;
  SELECT * INTO recorded FROM hydra_promotion_route.operations
    WHERE route_id = route.id AND md5(operation) = md5(wanted_operation) AND operation = wanted_operation;
  IF NOT FOUND THEN RETURN 'refused'; END IF;
  IF recorded.request <> wanted_request THEN RETURN 'conflict'; END IF;
  IF recorded.receipt IS NOT NULL THEN RETURN 'published:' || encode(recorded.receipt, 'hex'); END IF;
  IF route.pending_operation IS DISTINCT FROM recorded.id OR route.current_route <> expected_route
      OR route.protected_position <> expected_position THEN
    RETURN 'refused';
  END IF;
  UPDATE hydra_promotion_route.operations SET receipt = proposed_receipt WHERE id = recorded.id;
  IF NOT FOUND THEN RAISE EXCEPTION 'missing PostgreSQL promotion receipt'; END IF;
  UPDATE hydra_promotion_route.routes SET current_route = replacement,
    protected_position = protected_cut, pending_operation = NULL WHERE id = route.id;
  IF NOT FOUND THEN RAISE EXCEPTION 'missing PostgreSQL promotion publication'; END IF;
  PERFORM 1 FROM hydra_promotion_route.routes r JOIN hydra_promotion_route.operations o
    ON r.id = o.route_id
    WHERE r.id = route.id AND r.scope = wanted_scope AND r.current_route = replacement
      AND r.protected_position = protected_cut AND r.initial_route = route.initial_route
      AND r.initial_position = route.initial_position AND r.pending_operation IS NULL
      AND o.id = recorded.id AND o.operation = wanted_operation AND o.request = wanted_request
      AND o.receipt = proposed_receipt;
  IF NOT FOUND THEN RAISE EXCEPTION 'incorrect PostgreSQL promotion publication'; END IF;
  RETURN 'published:' || encode(proposed_receipt, 'hex');
END;
$publish$;
"#

private def blob (value : String) : String :=
  s!"decode('{Hydra.Sql.encodeBlob value.toUTF8}', 'hex')"

private def jsonBlob [ToJson α] (value : α) : String :=
  blob (toJson value).compress

/-- Guard adapter SQL against a libpq connection to a different cluster. -/
public def systemIdentityStatement (systemId : Nat) : String :=
  s!"DO $$ BEGIN
    IF (SELECT system_identifier::text FROM pg_catalog.pg_control_system()) <> '{systemId}' THEN
      RAISE EXCEPTION 'unexpected PostgreSQL system identifier';
    END IF;
  END $$;"

private def bindIdentity (execute : Transaction) (identity : Identity) : Transaction :=
  fun statement readOnly => do
    unless identity.valid do throw (IO.userError "invalid PostgreSQL route authority identity")
    execute (systemIdentityStatement identity.systemId ++ s!"
      DO $$ BEGIN
        IF pg_catalog.current_database()::text <> pg_catalog.convert_from({blob identity.database}, 'UTF8') THEN
          RAISE EXCEPTION 'unexpected PostgreSQL route authority database';
        END IF;
      END $$;\n" ++ statement) readOnly

private def requireWriter (execute : Transaction) : Transaction := fun statement readOnly =>
  execute ("SET LOCAL statement_timeout = '20s'; SET LOCAL lock_timeout = '10s';
    DO $$ BEGIN
      IF pg_is_in_recovery() OR current_setting('fsync') <> 'on' THEN
        RAISE EXCEPTION 'promotion routes require the durable authority writer';
      END IF;
    END $$;\n" ++ statement) readOnly

private def provision (execute : Transaction) (scope : String) (route : Route) (position : Position) :
    IO Provision := do
  if scope.isEmpty || route.writer.isEmpty || position.lineage.isEmpty then return .invalid
  SqlObservation.provision (← execute s!"SELECT hydra_promotion_route.provision(
    {blob scope}, {jsonBlob route}, {jsonBlob position})" false)

private def readView (execute : Transaction) (scope : String) : IO View := do
  let key := blob scope
  let answer ← execute s!"
    SELECT CASE WHEN route.pending_operation IS NULL
      THEN 'active:' || encode(route.current_route, 'hex') || ':' || encode(route.protected_position, 'hex')
      WHEN operation.receipt IS NULL AND operation.request IS NOT NULL
      THEN 'pending:' || encode(operation.operation, 'hex') || ':' || encode(operation.request, 'hex')
        || ':' || encode(route.current_route, 'hex') || ':' || encode(route.protected_position, 'hex')
      ELSE 'inconsistent' END
    FROM hydra_promotion_route.routes AS route LEFT JOIN hydra_promotion_route.operations AS operation
      ON (route.id, route.pending_operation) = (operation.route_id, operation.id)
    WHERE md5(route.scope) = md5({key}) AND route.scope = {key};" true
  SqlObservation.view scope answer

/-- Observe an existing route without initializing the ledger. The authority
provider must select a writer whose accepted route history survives retries. -/
public def observeWith (execute : Transaction) (scope : String) : IO View :=
  readView (requireWriter execute) scope

/-- Read a route from the named independent database in the transaction
that checks the connection's identity. No registry is initialized. -/
public def observeNamed (execute : Transaction) (identity : Identity) (scope : String) : IO View :=
  observeWith (bindIdentity execute identity) scope

/-- Full predecessor comparison and operation lookup on the named writer. -/
public def reservationQuery (request : Request) : String :=
  s!"SELECT hydra_promotion_route.reserve(
    {blob request.scope}, {blob request.operation}, {jsonBlob request},
    {jsonBlob request.expected}, {jsonBlob request.watermark}, {request.valid})"

private def begin (execute : Transaction) (request : Request) : IO Begin :=
  execute (reservationQuery request) false >>= SqlObservation.begin request

private def install (execute : Transaction) (checked : VerifiedPromotion) : IO Install := do
  let receipt := checked.receipt
  let request := receipt.request
  SqlObservation.install request (← execute s!"SELECT hydra_promotion_route.publish(
    {blob request.scope}, {blob request.operation}, {jsonBlob request},
    {jsonBlob request.expected}, {jsonBlob request.watermark}, {jsonBlob request.candidate},
    {jsonBlob receipt.fence.watermark}, {jsonBlob receipt})" false)

/-- Use one independently durable route authority. Its transaction provider
must exclude stale authority writers and preserve successful observations across
its own covered failovers. Route reservation and publication take the same
scope lock. Publication installs the new route, watermark and receipt in one
commit. Keep the route database available independently of the data writer. -/
public def openWith (execute : Transaction) : IO Store := do
  let execute := requireWriter execute
  let _ ← execute schema false
  return ⟨provision execute, readView execute, ⟨begin execute, install execute⟩⟩

/-- Open and mutate only the explicitly identified route database. -/
public def openNamed (execute : Transaction) (identity : Identity) : IO Store :=
  openWith (bindIdentity execute identity)

/-- Identity, writer and durability checks run inside each transaction. -/
public def namedTransaction (execute : Transaction) (identity : Identity) : Transaction :=
  requireWriter (bindIdentity execute identity)

/-- Feed the observed reply from that named reservation transaction to
the decoder after opening the schema on the same logical database. -/
public theorem completed_retry {execute : Transaction} {identity : Identity}
    {r s t : ST.Internal.Void IO.RealWorld} {opened answer encoded : String} {p : VerifiedPromotion}
    (ready : namedTransaction execute identity schema false r = .ok opened s)
    (observed : namedTransaction execute identity (reservationQuery p.receipt.request) false s =
      .ok answer t)
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : SqlObservation.DecodesReceipt encoded p.receipt) :
    (openNamed execute identity >>= fun store => store.routes.begin p.receipt.request) r =
      .ok (.completed p.receipt) t := by
  let sql := namedTransaction execute identity
  have store : openNamed execute identity r =
      .ok ⟨provision sql, readView sql, ⟨begin sql, install sql⟩⟩ s := by
    unfold openNamed openWith
    change EST.bind _ _ _ = _
    unfold EST.bind
    unfold namedTransaction at ready
    rw [ready]
    rfl
  change EST.bind _ _ _ = _
  unfold EST.bind
  rw [store]
  exact SqlObservation.completed_transaction observed tag value

end Hydra.Completion.PromotionRoute.Postgres
