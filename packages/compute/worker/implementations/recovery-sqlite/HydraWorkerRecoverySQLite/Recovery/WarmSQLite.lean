module

import HydraCompletionSql.Codec
import HydraSqlSQLite.Client
public import HydraFoundation.Hex
public import HydraWorkerRecovery.WorkerInstance

/-! SQLite predicates shared by the launch journal and replica controller.
A gate affects fresh claims only. Closing it leaves grant admission, receipts,
retirement and settlement available. -/

namespace Hydra.Agent.Recovery.WarmSQLite

open Hydra.Completion

-- The launch journal also needs the scaler membership test before the
-- first warm enrollment. Introduce a missing counter only for a new
-- scaler table with no existing gates.
public def schema := "
  CREATE TABLE IF NOT EXISTS hydra_resource_worker_gate (
    claimant TEXT PRIMARY KEY NOT NULL,
    scope BLOB NOT NULL CHECK (length(scope) = 32),
    instance BLOB CHECK (instance IS NULL OR length(instance) BETWEEN 1 AND 128)
  ) STRICT;
  CREATE TEMP TABLE provision AS SELECT NOT EXISTS (
    SELECT 1 FROM sqlite_schema WHERE name = 'hydra_resource_worker_scaler') AS fresh;
  CREATE TABLE IF NOT EXISTS hydra_resource_worker_scaler (
    claimant TEXT PRIMARY KEY NOT NULL,
    epoch INTEGER NOT NULL CHECK (epoch > 0 OR (epoch = 0 AND claimant = ''))
  ) STRICT;
  INSERT INTO hydra_resource_worker_scaler SELECT '', 0 FROM provision WHERE fresh
    AND NOT EXISTS (SELECT 1 FROM hydra_resource_worker_gate);"

-- NULL and an empty BLOB have the same SQLite hex encoding. Keep the
-- closed case distinct so corrupt bindings cannot look closed.
public def binding := "CASE WHEN instance IS NULL THEN '-' ELSE lower(hex(instance)) END"

public def decodeBinding (value : String) : IO (Option WorkerInstance) := do
  if value == "-" then return none
  let some text := (Sql.decodeBlob value).bind String.fromUTF8?
    | throw (IO.userError "invalid SQLite worker instance bytes")
  return some (← IO.ofExcept (WorkerInstance.parse text))

public def gateShape := "
    SELECT EXISTS (SELECT 1 FROM pragma_table_list
      WHERE schema = 'main' AND name = 'hydra_resource_worker_gate' AND strict = 1)
      AND count(*) = 3 AND sum(
      (name = 'claimant' AND type = 'TEXT' AND pk = 1 AND [notnull] = 1)
      OR (name = 'scope' AND type = 'BLOB' AND [notnull] = 1)
      OR (name = 'instance' AND type = 'BLOB' AND [notnull] = 0)
    ) = 3 FROM pragma_table_xinfo('hydra_resource_worker_gate')"

-- A legacy open flag has no lifetime. Refuse both legacy and mixed
-- schemas before enrolling a scaler or exposing a warm listener.
public def checkGates (query : String → IO String) (scope : String) (claimants : Array UInt64) : IO Unit := do
  unless (← query s!"BEGIN IMMEDIATE;
    {schema}
    {gateShape};
    COMMIT;") == "1" do
    throw (IO.userError "expected worker instance gates, migrate legacy gates offline")
  let keys := String.intercalate "," (claimants.toList.map fun who => s!"'{who}'")
  let rows ← query s!"SELECT CASE WHEN scope = X'{scope}' THEN 'gate:' || {binding}
    ELSE 'wrong scope' END FROM hydra_resource_worker_gate
    WHERE claimant IN ({keys});"
  unless rows.isEmpty do
    for row in rows.splitOn "\n" do
      let ["gate", value] := row.splitOn ":" | throw (IO.userError "invalid worker gate")
      discard (decodeBinding value)

-- A disjoint fleet can advance the global counter. A serving gate still
-- needs its own positive epoch within that history.
public def enrolled (who : String) := s!"EXISTS (
    SELECT 1 FROM hydra_resource_worker_scaler AS s
    JOIN hydra_resource_worker_scaler AS counter ON counter.claimant = ''
    WHERE s.claimant = {who} AND typeof(s.epoch) = 'integer'
      AND typeof(counter.epoch) = 'integer' AND s.epoch BETWEEN 1 AND counter.epoch)"

/-- Explicit gate authorization mode replacing three parallel `Option` fields.
Impossible mixed combinations are unrepresentable. -/
public inductive GateMode where
  /-- Unenrolled claimant: neither a gate nor a scaler row may exist. -/
  | unmanaged
  /-- Enrolled warm claimant presenting an admitted worker instance for `scope`. -/
  | managed (scope : Hydra.Hex.HexDigest 32) (claimant : UInt64) (worker : WorkerInstance)

-- Both the INSERT and the classification of a prior claim require the
-- presented lifetime. A plain journal never acts for an enrolled claimant.
public def permits (mode : GateMode) : String :=
  match mode with
  | .unmanaged => "NOT EXISTS (
      SELECT 1 FROM hydra_resource_worker_gate WHERE claimant = g.claimant)
    AND NOT EXISTS (SELECT 1 FROM hydra_resource_worker_scaler WHERE claimant = g.claimant)"
  | .managed scope claimant worker => s!"g.claimant = '{claimant}'
    AND {enrolled "g.claimant"} AND EXISTS (
      SELECT 1 FROM hydra_resource_worker_gate
      WHERE claimant = g.claimant AND scope = X'{scope.val}'
        AND instance = {Hydra.Sql.SQLite.sqlUtf8Blob worker.text})"

public def active (scope : String) : String := s!"
  EXISTS (SELECT 1 FROM hydra_resource_worker_scope
    WHERE singleton = 1 AND identity = X'{scope}')
  AND EXISTS (SELECT 1 FROM hydra_resource_worker_launch_authority WHERE enabled = 1)"

-- A held attempt contributes demand even after takeover or logical
-- completion, including an attempt that requested no resource units.
-- The named schema requires a held grant to have an assignment. State
-- that implication here so SQLite can use the partial claimant index.
public def charged (who : String) : String := s!"EXISTS (
    SELECT 1 FROM hydra_resource_reserved_grants AS g
    WHERE g.claimant = {who} AND g.slot_held = 1 AND g.assignment IS NOT NULL)"

-- Sample before issuing the enrollment command so an orphaned command
-- cannot replace a newer enrollment. Claimants are decimal UInt64s. The
-- empty key holds the global counter in the same upsert as the fleet.
public def previous := "
  BEGIN IMMEDIATE;
  SELECT epoch FROM hydra_resource_worker_scaler WHERE claimant = '';
  COMMIT;"

-- Enrollment is atomic across the supplied fleet. Never silently close
-- a charged identity or reset an existing gate on controller restart.
public def enroll (scope : String) (claimants : Array UInt64) (prior : Nat) : String :=
  let insertFleet :=
    if claimants.isEmpty then ""
    else s!"INSERT INTO fleet VALUES {String.intercalate ", " (claimants.toList.map fun x => s!"('{x}')")};\n    "
  s!"BEGIN IMMEDIATE;
    CREATE INDEX IF NOT EXISTS hydra_resource_grants_claimant ON
      hydra_resource_reserved_grants(claimant, slot_held) WHERE assignment IS NOT NULL;
    CREATE TEMP TABLE fleet (id TEXT PRIMARY KEY NOT NULL) STRICT;
    {insertFleet}CREATE TEMP TABLE ready AS
    SELECT {active scope}
      AND EXISTS (SELECT 1 FROM hydra_resource_worker_scaler
        WHERE claimant = '' AND epoch = {prior} AND epoch < 9223372036854775807)
      AND NOT EXISTS (SELECT 1 FROM hydra_resource_worker_scaler
        WHERE typeof(epoch) <> 'integer' OR epoch < 0 OR epoch > {prior}
          OR (epoch = 0 AND claimant <> ''))
      AND (SELECT count(*) FROM fleet) = {claimants.size} AND NOT EXISTS (
      SELECT 1 FROM fleet AS f LEFT JOIN hydra_resource_worker_gate AS w ON f.id = w.claimant
      LEFT JOIN hydra_resource_worker_scaler AS s ON f.id = s.claimant
      WHERE (w.claimant IS NULL) <> (s.claimant IS NULL)
        OR w.scope <> X'{scope}' OR (w.claimant IS NULL AND {charged "f.id"})) AS ok;
    INSERT INTO hydra_resource_worker_gate (claimant, scope, instance)
      SELECT id, X'{scope}', NULL FROM fleet WHERE (SELECT ok FROM ready) = 1
      ON CONFLICT (claimant) DO NOTHING;
    INSERT INTO hydra_resource_worker_scaler (claimant, epoch)
      SELECT id, {prior + 1} FROM (SELECT id FROM fleet UNION ALL SELECT '')
      WHERE (SELECT ok FROM ready) = 1
      ON CONFLICT (claimant) DO UPDATE SET epoch = excluded.epoch;
    SELECT ok FROM ready;
    COMMIT;"

public def selected (scope : String) (who : UInt64) (owner : Nat) := s!"
  claimant = '{who}' AND scope = X'{scope}' AND {active scope}
  AND {enrolled s!"'{who}'"}
  AND EXISTS (SELECT 1 FROM hydra_resource_worker_scaler
    WHERE claimant = '{who}' AND epoch = {owner})"

-- Successful assignments remain in the grant inventory after release.
-- The count therefore detects even a whole claim and release between
-- idle observations, without changing the grant writer.
public def generationFor (who : String) := s!"(SELECT count(*)
  FROM hydra_resource_reserved_grants WHERE claimant = {who} AND assignment IS NOT NULL)"

public def generation (who : UInt64) := generationFor s!"'{who}'"

public def observe (scope : String) (who : UInt64) (owner : Nat) : String := s!"
  SELECT {charged s!"'{who}'"} || ':' || {binding} || ':' || {generation who}
  FROM hydra_resource_worker_gate WHERE {selected scope who owner};"

public def closeIdle (scope : String) (who : UInt64) (count owner : Nat) : String := s!"
  BEGIN IMMEDIATE;
  UPDATE hydra_resource_worker_gate SET instance = NULL
  WHERE {selected scope who owner} AND {generation who} = {count} AND NOT {charged s!"'{who}'"};
  SELECT changes() FROM hydra_resource_worker_gate WHERE {selected scope who owner};
  COMMIT;"

public def reopen (scope : String) (who : UInt64) (owner : Nat) (worker : WorkerInstance) : String := s!"
  BEGIN IMMEDIATE;
  UPDATE hydra_resource_worker_gate SET instance = {Hydra.Sql.SQLite.sqlUtf8Blob worker.text}
  WHERE {selected scope who owner};
  SELECT changes();
  COMMIT;"

end Hydra.Agent.Recovery.WarmSQLite
