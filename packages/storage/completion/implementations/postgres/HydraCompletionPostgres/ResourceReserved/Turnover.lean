module

public import HydraCompletionPostgres.ResourceReserved
public import HydraAuthority.GrantProposal
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionPostgres.Store
import HydraCompletionSql.Codec

namespace Hydra.Completion.ResourceReservedPostgres

open ResourceReservation (Limit)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Tx" => Hydra.Sql.Postgres.Transaction

private def address (row : String) (call : Call) : String :=
  s!"({row}.request_id, {row}.generation, {row}.operation) = " ++
    s!"({call.key.request}, {call.key.generation}, {call.operation})"

private def receipt (row : String) (call : Call) (descriptor : String)
    (assignment : Nat) : String :=
  s!"{address row call} AND {row}.claimant = {call.request.claimant}
    AND {row}.expected IS NOT DISTINCT FROM {Sql.assignmentLiteral call.request.expected}
    AND {row}.descriptor = decode('{descriptor}', 'hex') AND {row}.assignment = {assignment}"

private def comparison (old next : Call) (assignment : Authorized.Assignment) : Bool :=
  old.key == next.key && old.operation != next.operation && old.request.claimant == next.request.claimant &&
    next.request.expected == some assignment

private def writer (transaction : Tx) (pool : String) (limits : Array Limit) (identity : String) :
    IO (Array Limit × Tx) := do
  unless identity.length == 32 && (Sql.decodeBlob identity).isSome do
    throw (IO.userError "invalid PostgreSQL named ledger binding")
  let limits ← ordered pool limits
  let (_, execute) := pinned transaction (bytes (poolBinding pool limits .ordinary)) identity false
  return (limits, execute)

/-- Enable provenance for future turnovers on an existing ordinary ledger.
Earlier grants and earlier transfers supply no record at this boundary. -/
public def provisionTurnoverReceipts (transaction : Tx) (pool : String) (limits : Array Limit)
    (identity : String) : IO Unit := do
  let (_, execute) ← writer transaction pool limits identity
  let result ← execute (lock ++ s!"
    CREATE TABLE IF NOT EXISTS {table}.turnover_receipts (
      request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
      operation numeric(20,0) NOT NULL, predecessor numeric(20,0) NOT NULL,
      evidence bytea NOT NULL CHECK (octet_length(evidence) > 0),
      PRIMARY KEY (request_id, generation, operation),
      CHECK (operation <> predecessor),
      FOREIGN KEY (request_id, generation, operation)
        REFERENCES {table}.recoverable_grants (request_id, generation, operation),
      FOREIGN KEY (request_id, generation, predecessor)
        REFERENCES {table}.recoverable_grants (request_id, generation, operation)
    );
    CREATE OR REPLACE FUNCTION {table}.retain_turnover() RETURNS trigger LANGUAGE plpgsql AS $keep$
    BEGIN RAISE EXCEPTION 'immutable turnover receipt'; END $keep$;
    CREATE OR REPLACE TRIGGER retain_turnover BEFORE UPDATE OR DELETE OR TRUNCATE
      ON {table}.turnover_receipts FOR EACH STATEMENT EXECUTE FUNCTION {table}.retain_turnover();
    SELECT 'installed'") false
  unless result == "installed" do throw (IO.userError "unconfirmed PostgreSQL turnover receipt installation")

/-- A trusted backend adapter can lock auxiliary writer state and supply a
predicate over that state at the turnover comparison. Both run in the same
transaction as the pool update. The locks must follow the pool lock. -/
public structure TurnoverGuard where
  /-- Lock the auxiliary inventory used by the condition. -/
  lock : String
  /-- SQL boolean expression selecting an eligible successor. -/
  condition : String

/-- Render the atomic transfer. The caller checks same key, claimant and
complete charge vector before supplying the encoded receipts. Acquire
both the named pool and request lock before the comparison. Resolution can
hold the request lock without holding the pool lock. -/
private def statement (guard : TurnoverGuard) (old next : Call) (assignment : Nat)
    (before after demand evidence : String) : String :=
  let key := s!"r.request_id = {old.key.request} AND r.generation = {old.key.generation}"
  let source := receipt "g" old before assignment
  let target := receipt "g" next after assignment.succ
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
      OR EXISTS (SELECT 1 FROM {table}.recoverable_grants g WHERE {address "g" next})
      OR ({guard.condition}) IS NOT TRUE THEN RETURN;
    END IF;

    result := {table}.record_grant_request({next.key.request}, {next.key.generation}, {next.operation},
      {next.request.claimant}, {Sql.assignmentLiteral next.request.expected}, decode('{after}', 'hex'));
    IF result IS DISTINCT FROM '{assignment.succ}' THEN
      RAISE EXCEPTION 'unexpected PostgreSQL turnover receipt';
    END IF;
    UPDATE {table}.slot_grants s SET held = false WHERE {address "s" old} AND s.held;
    IF NOT FOUND THEN RAISE EXCEPTION 'missing PostgreSQL turnover release'; END IF;
    INSERT INTO {table}.slot_grants(request_id, generation, operation, held, charges)
      VALUES ({next.key.request}, {next.key.generation}, {next.operation}, true, charge);
    INSERT INTO {table}.turnover_receipts(request_id, generation, operation, predecessor, evidence)
      VALUES ({next.key.request}, {next.key.generation}, {next.operation}, {old.operation}, decode('{evidence}', 'hex'));
    IF NOT EXISTS ({original} AND NOT s.held AND s.charges IS NOT DISTINCT FROM charge)
      OR NOT EXISTS ({successor} AND s.held AND s.charges IS NOT DISTINCT FROM charge)
      OR NOT EXISTS (SELECT FROM {table}.recoverable_requests r WHERE {key}
          AND r.state = 'pending' AND r.winning_operation = {next.operation})
      OR NOT EXISTS (SELECT FROM {table}.turnover_receipts p WHERE {address "p" next}
          AND p.predecessor = {old.operation} AND p.evidence = decode('{evidence}', 'hex')) THEN
      RAISE EXCEPTION 'missing PostgreSQL turnover charges, winner or receipt';
    END IF;
    PERFORM set_config('hydra.turnover_applied', 'true', true);
  END $turnover$;
  SELECT current_setting('hydra.turnover_applied');"

/-- Transfer an exact pending charged grant to the conditional successor on
one protected ordinary ledger. The whole charge vector is preserved even
when the pool is saturated. Failed comparisons record no grant. A lost
reply requires an exact turnover receipt read. The caller supplies trusted
physical retirement evidence and authorization for the next descriptor. -/
public def turnoverWhen (transaction : Tx) (pool : String) (limits : Array Limit) (identity : String)
    (old : Call) (assignment : Authorized.Assignment) (next : Call) (guard : TurnoverGuard)
    (evidence : ByteArray) : IO Bool := do
  unless comparison old next assignment do return false
  if evidence.isEmpty then throw (IO.userError "empty PostgreSQL turnover evidence")
  let (limits, execute) ← writer transaction pool limits identity
  let prior ← IO.ofExcept (chargeVector limits old.request.descriptor)
  let demand ← IO.ofExcept (chargeVector limits next.request.descriptor)
  unless prior == demand do return false
  let before ← Sql.encodeDispatchDescriptor old.request.descriptor
  let after ← Sql.encodeDispatchDescriptor next.request.descriptor
  let demand := vector (demand.map fun n => n.elim "NULL" toString)
  let answer ← execute (statement guard old next assignment before after demand (Sql.encodeBlob evidence)) false
  match answer with
  | "true" => return true
  | "false" => return false
  | _ => throw (IO.userError "unconfirmed PostgreSQL turnover")

/-- Recover the evidence from the same transaction as this exact grant pair's
turnover. The immutable comparison has the same meaning after later release
or resolution of the successor. The pool must explicitly provision receipts. -/
public def readTurnoverReceipt (transaction : Tx) (pool : String) (limits : Array Limit)
    (identity : String) (old : Call) (assignment : Authorized.Assignment) (next : Call) :
    IO (Option ByteArray) := do
  unless comparison old next assignment do return none
  let (_, execute) ← writer transaction pool limits identity
  let before ← Sql.encodeDispatchDescriptor old.request.descriptor
  let after ← Sql.encodeDispatchDescriptor next.request.descriptor
  let source := receipt "o" old before assignment
  let target := receipt "n" next after assignment.succ
  let result ← execute s!"
    SELECT COALESCE((SELECT encode(p.evidence, 'hex') FROM {table}.turnover_receipts p
      JOIN {table}.recoverable_grants o
        ON (p.request_id, p.generation, p.predecessor) = (o.request_id, o.generation, o.operation)
      JOIN {table}.recoverable_grants n
        ON (p.request_id, p.generation, p.operation) = (n.request_id, n.generation, n.operation)
      WHERE {source} AND {target}), 'none')" false
  if result == "none" then return none
  let some evidence := Sql.decodeBlob result | throw (IO.userError "invalid PostgreSQL turnover receipt")
  if evidence.isEmpty then throw (IO.userError "empty PostgreSQL turnover receipt")
  return some evidence

end Hydra.Completion.ResourceReservedPostgres
