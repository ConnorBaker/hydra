import Hydra.Agent.NamedObservation
import Hydra.Agent.Recovery
import Hydra.Agent.ReservationScope
import Hydra.Completion.SQLiteHistory
import Hydra.Completion.Sql
import Batteries.Tactic.OpenPrivate

/-! Optional history for a direct worker sharing the named SQLite ledger.
Only the worker that checked the successful bundle may submit the observation.
A stored result is neither a decision nor evidence of current availability. -/

namespace Hydra.Agent.NamedObservationSQLite

open Control Hydra.Completion
open Hydra.Store.Realization (Activity)
open private Tables.mk exactGrant from Hydra.Agent.Recovery

private def invalid := IO.userError "inconsistent named worker observation"

-- Absorb brief contention with scheduler updates. Optional diagnostics
-- must not inherit the ordinary five-second ledger busy timeout.
private def writeBusyMs := 25

private def schema := "
  CREATE TABLE IF NOT EXISTS hydra_resource_worker_observations (
    request_id TEXT NOT NULL,
    generation TEXT NOT NULL,
    assignment TEXT NOT NULL,
    version INTEGER NOT NULL CHECK (version = 1),
    lineage BLOB NOT NULL CHECK (length(lineage) = 32),
    evidence BLOB NOT NULL CHECK (length(evidence) BETWEEN 1 AND 32768),
    observed INTEGER NOT NULL CHECK (observed = (reply IS NOT NULL)),
    reply BLOB CHECK (reply IS NULL OR length(reply) BETWEEN 1 AND 2097152),
    PRIMARY KEY (request_id, generation, assignment),
    FOREIGN KEY (request_id, generation, assignment)
      REFERENCES hydra_resource_worker_launches (request_id, generation, assignment)
  ) STRICT;"

/-- Install the optional table at direct worker startup. A missed setup
can be retried by the first writer. Readers never create the table. -/
def prepare (sqlite database : System.FilePath) (lineage : LedgerLineage) (scope : String) : IO Unit := do
  unless lineage.domain == "hydra_resource_reserved" && ReservationScope.valid scope do throw invalid
  let active := s!"EXISTS (SELECT 1 FROM hydra_resource_worker_scope
    WHERE singleton = 1 AND identity = X'{scope}')"
  discard <| SQLiteHistory.queryPinnedWhen lineage sqlite database writeBusyMs active schema

-- The direct journal predicate checks scope, every dispatch field and
-- absence of a managed occurrence. Require the winner in the same read.
private def grant (lineage : LedgerLineage) (scope : String) (h : DispatchHandle) : IO String := do
  unless lineage.domain == "hydra_resource_reserved" && ReservationScope.valid scope do throw invalid
  let some bytes := Sql.decodeBlob scope | throw invalid
  let tables := Tables.mk lineage.domain "hydra_resource_worker" (some bytes) none
  let exact := exactGrant tables h.key h.dispatch (← Sql.encodeDispatchDescriptor h.dispatch.descriptor)
  return s!"
    FROM hydra_resource_reserved_grants AS g
    JOIN hydra_resource_reserved_requests AS r
      ON (g.request_id, g.generation, g.operation) = (r.request_id, r.generation, r.winning_operation)
    JOIN hydra_resource_worker_launches AS l
      ON (g.request_id, g.generation, g.assignment) = (l.request_id, l.generation, l.assignment)
    WHERE {exact} AND l.state IN ('claimed', 'retired-claimed')"

/-- A first write requires a charged pending grant and a direct claim.
Only an exact retry can match an existing record. Busy or conflicting
writes raise an error which the optional observer must handle separately. -/
def write (sqlite database : System.FilePath) (lineage : LedgerLineage) (scope : String)
    (h : DispatchHandle) (evidence : Evidence) (rows : Option (Array Activity)) : IO Unit := do
  let some (request, reply) := NamedObservation.encode scope h evidence rows | throw invalid
  let source ← grant lineage scope h
  let payload := reply.elim "NULL" fun bytes => s!"X'{Sql.encodeBlob bytes}'"
  let claimed := s!"EXISTS (SELECT 1 {source})"
  let result ← SQLiteHistory.queryPinnedWhen lineage sqlite database writeBusyMs claimed s!"
    BEGIN IMMEDIATE;
    {schema}
    CREATE TEMP TABLE candidate AS SELECT g.request_id, g.generation, g.assignment,
      X'{Sql.encodeBlob request}' AS evidence, {payload} AS reply,
      (r.state = 'pending' AND g.slot_held = 1 AND l.state = 'claimed') AS fresh
      {source};
    INSERT INTO hydra_resource_worker_observations
      (request_id, generation, assignment, version, lineage, evidence, observed, reply)
      SELECT request_id, generation, assignment, 1, X'{lineage.identity}', evidence,
        reply IS NOT NULL, reply FROM candidate WHERE fresh
      ON CONFLICT (request_id, generation, assignment) DO NOTHING;
    SELECT EXISTS (SELECT 1 FROM candidate AS c
      CROSS JOIN hydra_resource_worker_observations AS o USING (request_id, generation, assignment)
      WHERE o.version = 1 AND o.lineage = X'{lineage.identity}' AND o.evidence = c.evidence
        AND o.observed = (c.reply IS NOT NULL) AND o.reply IS c.reply);
    COMMIT;"
  unless result == "1" do throw invalid

/-- Require a successful decision and the same direct claim, including a
retired claim. Only a clean miss returns none. A missing table, lock failure,
wrong identity or malformed payload leaves the observation unavailable. -/
def read (sqlite database : System.FilePath) (lineage : LedgerLineage) (scope : String)
    (h : DispatchHandle) : IO (Option (Evidence × Option (Array Activity))) := do
  let source ← grant lineage scope h
  let result ← SQLiteHistory.queryPinnedWhen lineage sqlite database 0 "1" s!"
    SELECT COALESCE((
      SELECT CASE WHEN o.version = 1 AND o.lineage = X'{lineage.identity}'
          AND typeof(o.evidence) = 'blob' AND length(o.evidence) BETWEEN 1 AND 32768
          AND o.observed = (o.reply IS NOT NULL)
          AND (o.reply IS NULL OR (typeof(o.reply) = 'blob' AND length(o.reply) BETWEEN 1 AND 2097152))
        THEN lower(hex(o.evidence)) || ':' || COALESCE(lower(hex(o.reply)), '')
        ELSE 'invalid' END
      FROM hydra_resource_worker_observations AS o
      WHERE {SQLiteHistory.keyCondition h.key "o."} AND o.assignment = '{h.dispatch.assignment}'
    ), 'absent')
    {source} AND r.state = 'succeeded';"
  if result == "absent" then return none
  let [header, tail] := result.splitOn ":" | throw invalid
  let some request := Sql.decodeBlob header | throw invalid
  let reply ← if tail.isEmpty then pure none else do
    let some bytes := Sql.decodeBlob tail | throw invalid
    pure (some bytes)
  let some found := NamedObservation.decode scope h request reply | throw invalid
  return some found

end Hydra.Agent.NamedObservationSQLite
