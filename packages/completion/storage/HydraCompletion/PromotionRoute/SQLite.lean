module

public import HydraCompletion.PromotionRoute.Store
import HydraCompletion.PromotionRoute.SqlObservation
import HydraCompletionSql.SQLiteHistory
import HydraCompletionSql.Codec
import Lean.Data.Json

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
open Hydra.Completion.SQLiteHistory (initializeStore query)

/-- Repeated provisioning observes the immutable initial binding. -/
public abbrev Provision := PromotionRoute.Provision

/-- An independently committed snapshot of one routing scope. -/
public abbrev View := PromotionRoute.View

/-- Durable routing operations. The calling protocol authorizes provisioning
and promotion for the scope. A reader selects a writer only from an active view. -/
public abbrev Store := PromotionRoute.Store

private def schema : String := "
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
  s!"X'{Sql.encodeBlob text.toUTF8}'"

private def jsonBlob [ToJson α] (value : α) : String :=
  blob (toJson value).compress

private def provision (executable database : System.FilePath) (scope : String) (route : Route)
    (position : Position) : IO Provision := do
  if scope.isEmpty || route.writer.isEmpty || position.lineage.isEmpty then
    return .invalid
  let key := blob scope
  let initial := jsonBlob route
  let watermark := jsonBlob position
  let answer ← query executable database s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_promotion_routes
      (scope, initial_route, initial_position, current_route, protected_position)
    VALUES ({key}, {initial}, {watermark}, {initial}, {watermark})
    ON CONFLICT (scope) DO NOTHING;
    SELECT CASE WHEN changes() = 1 THEN 'created'
      WHEN initial_route = {initial} AND initial_position = {watermark} THEN 'existing'
      ELSE 'conflict' END
    FROM hydra_promotion_routes WHERE scope = {key};
    COMMIT;"
  SqlObservation.provision answer

/-- Read the committed route from an existing authority without provisioning
or changing the registry. -/
public def observe (executable database : System.FilePath) (scope : String) : IO View := do
  let answer ← query executable database s!"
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

private def begin (executable database : System.FilePath) (request : Request) : IO Begin := do
  let scope := blob request.scope
  let operation := blob request.operation
  let original := jsonBlob request
  let expected := jsonBlob request.expected
  let position := jsonBlob request.watermark
  let eligible := if request.valid then "1" else "0"
  -- SQLite's changes() transfers the outcome of the immediately preceding
  -- write to the companion update in the same locked transaction.
  let answer ← query executable database s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_promotion_operations (scope, operation, request)
    SELECT scope, {operation}, {original}
    FROM hydra_promotion_routes
    WHERE {eligible} AND scope = {scope} AND pending_operation IS NULL
      AND current_route = {expected} AND protected_position = {position}
      AND NOT EXISTS (
        SELECT 1 FROM hydra_promotion_operations
        WHERE scope = {scope} AND operation = {operation}
      );
    UPDATE hydra_promotion_routes SET pending_operation = {operation}
    WHERE scope = {scope} AND changes() = 1;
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
  SqlObservation.begin request answer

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
  let answer ← query executable database s!"
    BEGIN IMMEDIATE;
    UPDATE hydra_promotion_operations SET receipt = {proposed}
    WHERE scope = {scope} AND operation = {operation} AND request = {original} AND receipt IS NULL
      AND EXISTS (
        SELECT 1 FROM hydra_promotion_routes WHERE scope = {scope} AND pending_operation = {operation}
          AND current_route = {expected} AND protected_position = {position}
      );
    UPDATE hydra_promotion_routes
    SET current_route = {jsonBlob request.candidate},
      protected_position = {jsonBlob receipt.fence.watermark},
      pending_operation = NULL
    WHERE scope = {scope} AND changes() = 1;
    SELECT COALESCE((
      SELECT CASE WHEN request <> {original} THEN 'conflict'
        WHEN receipt IS NULL THEN 'refused'
        ELSE 'published:' || lower(hex(receipt)) END
      FROM hydra_promotion_operations WHERE scope = {scope} AND operation = {operation}
    ), 'refused');
    COMMIT;"
  SqlObservation.install request answer

/-- Open an independent routing ledger. Preserve this file and its durable
commits across coordinator changes. All routing readers and coordinators for
the scope must use this authority. Admission on a returned route still requires
fencing at the writer, including for clients retaining an earlier observation. -/
public def openStore (executable database : System.FilePath) : IO Store := do
  let database ← initializeStore executable database schema
  return {
    provision := provision executable database
    observe := observe executable database
    routes := ⟨begin executable database, install executable database⟩
  }

end Hydra.Completion.PromotionRoute.SQLite
