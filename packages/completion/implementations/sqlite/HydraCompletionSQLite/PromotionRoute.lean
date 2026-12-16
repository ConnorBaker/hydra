module

public import HydraCompletionPromotion.Route
import HydraCompletionSql.PromotionJson
public import HydraCompletionSql.RouteObservation
public import HydraSqlSQLite.Client
import HydraSql.Batch
import Lean.Data.Json
import all Init.System.ST

/-!
# SQLite promotion route authority

One independently retained SQLite ledger owns the routes. A committed prepare
withdraws the route and retains the exact pending request. A checked
promotion advances the route and its required applied position together with
the immutable operation receipt. Nothing in the route ledger establishes that
a database can safely serve: fencing and applied-history evidence come from the
promotion coordinator's deployment.
-/

namespace Hydra.Completion.PromotionRoute.SQLite

open Lean (ToJson toJson)
open Hydra.Completion.Promotion
open Hydra.Sql.SQLite (initializeStoreLines queryLines)

/-- Repeated provisioning observes the immutable initial binding. -/
public abbrev Provision := PromotionRoute.Provision

/-- An independently committed snapshot of one routing scope. -/
public abbrev View := PromotionRoute.View

/-- Durable routing operations. The calling protocol authorizes provisioning
and promotion for the scope. A reader selects a writer only from an active view. -/
public abbrev Store := PromotionRoute.Store

public def schema : String := "
BEGIN IMMEDIATE;
CREATE TABLE IF NOT EXISTS hydra_promotion_routes (
  scope BLOB PRIMARY KEY NOT NULL,
  initial_route BLOB NOT NULL,
  initial_position BLOB NOT NULL,
  current_route BLOB NOT NULL,
  protected_position BLOB NOT NULL,
  pending_operation BLOB,
  FOREIGN KEY (scope, pending_operation) REFERENCES hydra_promotion_operations (scope, operation)
) STRICT;
CREATE TABLE IF NOT EXISTS hydra_promotion_operations (
  scope BLOB NOT NULL REFERENCES hydra_promotion_routes (scope),
  operation BLOB NOT NULL,
  request BLOB NOT NULL,
  receipt BLOB,
  PRIMARY KEY (scope, operation)
) STRICT;
CREATE UNIQUE INDEX IF NOT EXISTS hydra_promotion_one_pending
  ON hydra_promotion_operations (scope) WHERE receipt IS NULL;
COMMIT;"

private def blob (text : String) : String :=
  s!"X'{Hydra.Sql.encodeBlob text.toUTF8}'"

private def jsonBlob [ToJson α] (value : α) : String :=
  blob (toJson value).compress

-- Under the writer lock, save one row on eligibility and none on replay.
-- Each eligible write must affect one row and pass readback before COMMIT.
private def guardTable : String := "
    CREATE TEMP TABLE promotion_guard (ok INTEGER NOT NULL CHECK (ok = 1));"

private def checkWrite (predicate : String) : String := s!"
    UPDATE OR ROLLBACK promotion_guard SET ok = changes() = 1 AND EXISTS (
      SELECT 1 FROM {predicate}
    );"

private def provision (executable database : System.FilePath) (scope : String) (route : Route)
    (position : Position) : IO Provision := do
  if scope.isEmpty || route.writer.isEmpty || position.lineage.isEmpty then
    return .invalid
  let key := blob scope
  let initial := jsonBlob route
  let watermark := jsonBlob position
  let answer ← queryLines executable database s!"
    BEGIN IMMEDIATE;
    {guardTable}
    INSERT INTO promotion_guard SELECT 1 WHERE NOT EXISTS (
      SELECT 1 FROM hydra_promotion_routes WHERE scope = {key});
    INSERT INTO hydra_promotion_routes
      (scope, initial_route, initial_position, current_route, protected_position)
    VALUES ({key}, {initial}, {watermark}, {initial}, {watermark})
    ON CONFLICT (scope) DO NOTHING;
    {checkWrite s!"hydra_promotion_routes WHERE scope = {key}
        AND initial_route = {initial} AND initial_position = {watermark}
        AND current_route = {initial} AND protected_position = {watermark}
        AND pending_operation IS NULL"}
    SELECT CASE WHEN EXISTS (SELECT 1 FROM promotion_guard) THEN 'created'
      WHEN initial_route = {initial} AND initial_position = {watermark} THEN 'existing'
      ELSE 'conflict' END
    FROM hydra_promotion_routes WHERE scope = {key};
    COMMIT;"
  SqlObservation.provision answer

/-- Read the committed route from an existing authority without provisioning
or changing the registry. -/
public def observe (executable database : System.FilePath) (scope : String) : IO View := do
  let answer ← queryLines executable database s!"
    SELECT CASE
      WHEN route.pending_operation IS NULL
        THEN 'active:' || lower(hex(route.current_route)) || ':'
          || lower(hex(route.protected_position))
      WHEN operation.receipt IS NULL AND operation.request IS NOT NULL
        THEN 'pending:' || lower(hex(operation.operation)) || ':' || lower(hex(operation.request))
          || ':' || lower(hex(route.current_route)) || ':' || lower(hex(route.protected_position))
      ELSE 'inconsistent' END
    FROM hydra_promotion_routes AS route LEFT JOIN hydra_promotion_operations AS operation
      ON (route.scope, route.pending_operation) = (operation.scope, operation.operation)
    WHERE route.scope = {blob scope};"
  SqlObservation.view scope answer

/-- The exact locked comparison, companion writes and receipt lookup. -/
public def reservationBatch (request : Request) : String :=
  let scope := blob request.scope
  let operation := blob request.operation
  let original := jsonBlob request
  let expected := jsonBlob request.expected
  let position := jsonBlob request.watermark
  let eligible := if request.valid then "1" else "0"
  s!"
    BEGIN IMMEDIATE;
    {guardTable}
    INSERT INTO promotion_guard SELECT 1
    FROM hydra_promotion_routes
    WHERE {eligible} AND scope = {scope} AND pending_operation IS NULL
      AND current_route = {expected} AND protected_position = {position}
      AND NOT EXISTS (
        SELECT 1 FROM hydra_promotion_operations
        WHERE scope = {scope} AND operation = {operation}
      );
    INSERT INTO hydra_promotion_operations (scope, operation, request)
    SELECT {scope}, {operation}, {original} FROM promotion_guard;
    {checkWrite s!"hydra_promotion_operations WHERE scope = {scope} AND operation = {operation}
        AND request = {original} AND receipt IS NULL"}
    UPDATE hydra_promotion_routes SET pending_operation = {operation}
    WHERE scope = {scope} AND EXISTS (SELECT 1 FROM promotion_guard);
    {checkWrite s!"hydra_promotion_routes WHERE scope = {scope} AND pending_operation = {operation}
        AND current_route = {expected} AND protected_position = {position}"}
    SELECT COALESCE((
      SELECT CASE WHEN operation.request <> {original} THEN 'conflict'
        WHEN operation.receipt IS NOT NULL THEN 'completed:' || lower(hex(operation.receipt))
        WHEN route.pending_operation = {operation}
          AND route.current_route = {expected} AND route.protected_position = {position}
          THEN 'pending'
        ELSE 'inconsistent' END
      FROM hydra_promotion_operations AS operation JOIN hydra_promotion_routes AS route
        ON operation.scope = route.scope
      WHERE operation.scope = {scope} AND operation.operation = {operation}
    ), 'refused');
    COMMIT;"

private def begin (executable database : System.FilePath) (request : Request) : IO Begin :=
  queryLines executable database (reservationBatch request) >>= SqlObservation.begin request

private def install (executable database : System.FilePath) (verified : VerifiedPromotion) :
    IO Install := do
  let receipt := verified.receipt
  let request := receipt.request
  let scope := blob request.scope
  let operation := blob request.operation
  let original := jsonBlob request
  let expected := jsonBlob request.expected
  let position := jsonBlob request.watermark
  let proposed := jsonBlob receipt
  -- The operation fixes the request. Concurrent recovery attempts can supply
  -- different valid observations and all read the first committed receipt.
  let answer ← queryLines executable database s!"
    BEGIN IMMEDIATE;
    {guardTable}
    INSERT INTO promotion_guard SELECT 1 FROM hydra_promotion_operations
    WHERE scope = {scope} AND operation = {operation} AND request = {original} AND receipt IS NULL
      AND EXISTS (
        SELECT 1 FROM hydra_promotion_routes WHERE scope = {scope} AND pending_operation = {operation}
          AND current_route = {expected} AND protected_position = {position}
      );
    UPDATE hydra_promotion_operations SET receipt = {proposed}
    WHERE scope = {scope} AND operation = {operation} AND EXISTS (SELECT 1 FROM promotion_guard);
    {checkWrite s!"hydra_promotion_operations WHERE scope = {scope} AND operation = {operation}
        AND request = {original} AND receipt = {proposed}"}
    UPDATE hydra_promotion_routes
    SET current_route = {jsonBlob request.candidate},
      protected_position = {jsonBlob receipt.fence.watermark},
      pending_operation = NULL
    WHERE scope = {scope} AND EXISTS (SELECT 1 FROM promotion_guard);
    {checkWrite s!"hydra_promotion_routes WHERE scope = {scope} AND pending_operation IS NULL
        AND current_route = {jsonBlob request.candidate}
        AND protected_position = {jsonBlob receipt.fence.watermark}"}
    SELECT COALESCE((
      SELECT CASE WHEN request <> {original} THEN 'conflict'
        WHEN receipt IS NULL THEN 'refused'
        ELSE 'published:' || lower(hex(receipt)) END
      FROM hydra_promotion_operations WHERE scope = {scope} AND operation = {operation}
    ), 'refused');
    COMMIT;"
  SqlObservation.install request answer

/-- Operations on the absolute database path returned by schema initialization. -/
private def connected (executable database : System.FilePath) : Store :=
  {
    provision := provision executable database
    observe := observe executable database
    routes := ⟨begin executable database, install executable database⟩
  }

/-- Open an independent routing ledger. Preserve this file and its durable
commits across coordinator changes. All routing readers and coordinators for
the scope must use this authority. Admission on a returned route still requires
fencing at the writer, including for clients retaining an earlier observation. -/
public def openStore (executable database : System.FilePath) : IO Store := do
  let database ← initializeStoreLines executable database schema
  return connected executable database

/-- Reopening and retrying the historical reservation recovers the first
checked receipt at the state returned by the actual SQLite batch. -/
public theorem completed_retry {executable path database : System.FilePath}
    {r s t : ST.Internal.Void IO.RealWorld} {answer encoded : String} {p : VerifiedPromotion}
    (opened : initializeStoreLines executable path schema r = .ok database s)
    (observed : queryLines executable database (reservationBatch p.receipt.request) false s =
      .ok answer t)
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : SqlObservation.DecodesReceipt encoded p.receipt) :
    (openStore executable path >>= fun store => store.routes.begin p.receipt.request) r =
      .ok (.completed p.receipt) t := by
  have ready : openStore executable path r = .ok (connected executable database) s := by
    unfold openStore
    change EST.bind _ _ _ = _
    unfold EST.bind
    rw [opened]
    rfl
  change EST.bind _ _ _ = _
  unfold EST.bind
  rw [ready]
  exact SqlObservation.completed_transaction observed tag value

end Hydra.Completion.PromotionRoute.SQLite
