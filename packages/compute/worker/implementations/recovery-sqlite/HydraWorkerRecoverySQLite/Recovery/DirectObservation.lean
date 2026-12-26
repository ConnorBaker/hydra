module

public import HydraWorker.Control
public import HydraCompletionApi.Reserved
public import HydraFoundation.Hex
import all HydraWorkerRecoverySQLite.Recovery
import HydraWorker.ReservationScope.Core
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec
import HydraSqlSQLite.Client

/-! Optional SQLite storage for a direct worker's result and activity trace.
The caller checks the encoding against the handle and evidence. The journal
checks the same dispatch and claim in the transaction that uses the bytes. -/

namespace Hydra.Agent.Recovery.DirectObservation

open Control Hydra.Completion

private def invalid := IO.userError "inconsistent named worker observation"

/-- Validated named-reservation lineage and 32-byte lowercase hexadecimal scope. -/
public structure ReservedScope where
  private mk ::
  /-- Lineage pinned to the `hydra_resource_reserved` domain. -/
  lineage : LedgerLineage
  /-- Canonical lowercase hexadecimal representation of the 32-byte scope. -/
  scope : Hydra.Hex.HexDigest 32
  /-- Decoded 32-byte raw scope identifier. -/
  bytes : ByteArray
  /-- Lineage belongs to the named reservation domain. -/
  domainValid : lineage.domain = "hydra_resource_reserved"
  /-- Decoded scope matches the canonical hex digest. -/
  bytesDecoded : Hydra.Hex.decode scope.val = some bytes
  /-- Decoded scope has exact 32-byte length. -/
  bytesValid : bytes.size = 32

/-- Validate a raw lineage and hex-encoded scope string into a `ReservedScope`. -/
public def ReservedScope.validate (lineage : LedgerLineage) (scope : String) : IO ReservedScope := do
  if hdom : lineage.domain = "hydra_resource_reserved" then
    if hhex : Hydra.Hex.isLowerHex 64 scope = true then
      match hdec : Hydra.Hex.decode scope with
      | none => throw invalid
      | some bytes =>
        if hlen : bytes.size = 32 then
          return ⟨lineage, ⟨scope, hhex⟩, bytes, hdom, hdec, hlen⟩
        else throw invalid
    else throw invalid
  else throw invalid

/-- Byte array refined to lie within `[lo, hi]` inclusive byte bounds. -/
public abbrev BoundedBlob (lo hi : Nat) :=
  { bytes : ByteArray // lo ≤ bytes.size ∧ bytes.size ≤ hi }

/-- Validate a byte array against inclusive byte bounds `[lo, hi]`. -/
public def BoundedBlob.validate (lo hi : Nat) (bytes : ByteArray) : IO (BoundedBlob lo hi) := do
  if h : lo ≤ bytes.size ∧ bytes.size ≤ hi then
    return ⟨bytes, h⟩
  else throw invalid

/-- Format a bounded blob as a SQLite hexadecimal BLOB literal. -/
public def BoundedBlob.sqlBlob {lo hi : Nat} (blob : BoundedBlob lo hi) : String :=
  Hydra.Sql.SQLite.sqlBlob blob.val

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

/-- Install the optional table using an already-validated `ReservedScope`. -/
public def prepareScoped (sqlite database : System.FilePath) (target : ReservedScope) : IO Unit := do
  let active := s!"EXISTS (SELECT 1 FROM hydra_resource_worker_scope
    WHERE singleton = 1 AND identity = {Hydra.Sql.SQLite.sqlBlob target.bytes})"
  discard <| SQLiteHistory.queryPinnedWhen target.lineage sqlite database writeBusyMs active schema

/-- Install the optional table at direct worker startup. A missed setup
can be retried by the first writer. Readers never create the table. -/
public def prepare (sqlite database : System.FilePath) (lineage : LedgerLineage) (scope : String) : IO Unit := do
  let target ← ReservedScope.validate lineage scope
  prepareScoped sqlite database target

-- The direct journal predicate checks scope, every dispatch field and
-- absence of a managed occurrence. Require the winner in the same read.
private def grant (target : ReservedScope) (h : DispatchHandle) : IO String := do
  let exact ← directObservationGrant target.bytes h.key h.dispatch
  return s!"
    FROM hydra_resource_reserved_grants AS g
    JOIN hydra_resource_reserved_requests AS r
      ON (g.request_id, g.generation, g.operation) = (r.request_id, r.generation, r.winning_operation)
    JOIN hydra_resource_worker_launches AS l
      ON (g.request_id, g.generation, g.assignment) = (l.request_id, l.generation, l.assignment)
    WHERE {exact} AND l.state IN ('claimed', 'retired-claimed')"

/-- Write an observation using validated `ReservedScope` and `BoundedBlob` inputs. -/
public def writeScoped (sqlite database : System.FilePath) (target : ReservedScope)
    (h : DispatchHandle) (request : BoundedBlob 1 32768)
    (reply : Option (BoundedBlob 1 2097152)) : IO Unit := do
  let source ← grant target h
  let payload := reply.elim "NULL" BoundedBlob.sqlBlob
  let claimed := s!"EXISTS (SELECT 1 {source})"
  let result ← SQLiteHistory.queryPinnedWhen target.lineage sqlite database writeBusyMs claimed s!"
    BEGIN IMMEDIATE;
    {schema}
    CREATE TEMP TABLE candidate AS SELECT g.request_id, g.generation, g.assignment,
      {request.sqlBlob} AS evidence, {payload} AS reply,
      (r.state = 'pending' AND g.slot_held = 1 AND l.state = 'claimed') AS fresh
      {source};
    INSERT INTO hydra_resource_worker_observations
      (request_id, generation, assignment, version, lineage, evidence, observed, reply)
      SELECT request_id, generation, assignment, 1, X'{target.lineage.identity}', evidence,
        reply IS NOT NULL, reply FROM candidate WHERE fresh
      ON CONFLICT (request_id, generation, assignment) DO NOTHING;
    SELECT EXISTS (SELECT 1 FROM candidate AS c
      CROSS JOIN hydra_resource_worker_observations AS o USING (request_id, generation, assignment)
      WHERE o.version = 1 AND o.lineage = X'{target.lineage.identity}' AND o.evidence = c.evidence
        AND o.observed = (c.reply IS NOT NULL) AND o.reply IS c.reply);
    COMMIT;"
  unless result == "1" do throw invalid

/-- A first write requires a charged pending grant and a direct claim.
Only an exact retry can match an existing record. Busy or conflicting
writes raise an error which the optional observer must handle separately. -/
public def write (sqlite database : System.FilePath) (lineage : LedgerLineage) (scope : String)
    (h : DispatchHandle) (request : ByteArray) (reply : Option ByteArray) : IO Unit := do
  let target ← ReservedScope.validate lineage scope
  let request ← BoundedBlob.validate 1 32768 request
  let reply ← reply.mapM (BoundedBlob.validate 1 2097152)
  writeScoped sqlite database target h request reply

/-- Read an observation using an already-validated `ReservedScope`. -/
public def readScoped (sqlite database : System.FilePath) (target : ReservedScope)
    (h : DispatchHandle) : IO (Option (BoundedBlob 1 32768 × Option (BoundedBlob 1 2097152))) := do
  let source ← grant target h
  let result ← SQLiteHistory.queryPinnedWhen target.lineage sqlite database 0 "1" s!"
    SELECT COALESCE((
      SELECT CASE WHEN o.version = 1 AND o.lineage = X'{target.lineage.identity}'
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
  let some rawRequest := Sql.decodeBlob header | throw invalid
  let request ← BoundedBlob.validate 1 32768 rawRequest
  let reply ← if tail.isEmpty then pure none else do
    let some rawReply := Sql.decodeBlob tail | throw invalid
    pure (some (← BoundedBlob.validate 1 2097152 rawReply))
  return some (request, reply)

/-- Require a successful decision and the same direct claim, including a
retired claim. Only a clean miss returns none. A missing table, lock failure,
wrong identity or malformed payload leaves the observation unavailable. -/
public def read (sqlite database : System.FilePath) (lineage : LedgerLineage) (scope : String)
    (h : DispatchHandle) : IO (Option (ByteArray × Option ByteArray)) := do
  let target ← ReservedScope.validate lineage scope
  return (← readScoped sqlite database target h).map fun (req, rep) =>
    (req.val, rep.map (·.val))

end Hydra.Agent.Recovery.DirectObservation
