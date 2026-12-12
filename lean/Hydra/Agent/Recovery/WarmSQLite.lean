module

import Hydra.Completion.Sql

/-! SQLite predicates shared by the launch journal and replica controller.
A gate affects fresh claims only. Closing it leaves grant admission, receipts,
retirement and settlement available. -/

namespace Hydra.Agent.Recovery.WarmSQLite

open Hydra.Completion

private def schema := "
  CREATE TABLE IF NOT EXISTS hydra_resource_worker_gate (
    claimant TEXT PRIMARY KEY NOT NULL,
    scope BLOB NOT NULL CHECK (length(scope) = 32),
    enabled INTEGER NOT NULL CHECK (enabled IN (0, 1))
  ) STRICT;"

-- Included in the same INSERT that consumes a fresh permission. Only
-- explicitly configured direct listeners can use an enrolled identity.
private def permits (scope : Option ByteArray) (required : Option UInt64) : String :=
  match required with
  | none => "NOT EXISTS (SELECT 1 FROM hydra_resource_worker_gate WHERE claimant = g.claimant)"
  | some claimant =>
    match scope with
    | none => "0"
    | some bytes => s!"g.claimant = '{claimant}' AND EXISTS (
        SELECT 1 FROM hydra_resource_worker_gate
        WHERE claimant = g.claimant AND scope = X'{Sql.encodeBlob bytes}' AND enabled = 1)"

private def active (scope : String) : String := s!"
  EXISTS (SELECT 1 FROM hydra_resource_worker_scope
    WHERE singleton = 1 AND identity = X'{scope}')
  AND EXISTS (SELECT 1 FROM hydra_resource_worker_launch_authority WHERE enabled = 1)"

-- A held attempt contributes demand even after takeover or logical
-- completion, including an attempt that requested no resource units.
private def charged (who : String) : String := s!"EXISTS (
    SELECT 1 FROM hydra_resource_reserved_grants AS g
    WHERE g.claimant = {who} AND g.slot_held = 1)"

-- Enrollment is atomic across the supplied fleet. Never silently close
-- a charged identity or reset an existing gate on controller restart.
private def enroll (scope : String) (claimants : Array UInt64) : String :=
  let rows := String.intercalate ", " (claimants.toList.map fun x => s!"('{x}')")
  s!"BEGIN IMMEDIATE;
    {schema}
    CREATE INDEX IF NOT EXISTS hydra_resource_grants_claimant ON
      hydra_resource_reserved_grants(claimant, slot_held) WHERE assignment IS NOT NULL;
    CREATE TEMP TABLE fleet (id TEXT PRIMARY KEY NOT NULL) STRICT;
    INSERT INTO fleet VALUES {rows};
    CREATE TEMP TABLE ready AS
    SELECT {active scope} AND (SELECT count(*) FROM fleet) = {claimants.size} AND NOT EXISTS (
      SELECT 1 FROM fleet AS f LEFT JOIN hydra_resource_worker_gate AS w ON f.id = w.claimant
      WHERE w.scope <> X'{scope}' OR (w.claimant IS NULL AND {charged "f.id"})) AS ok;
    INSERT INTO hydra_resource_worker_gate (claimant, scope, enabled)
      SELECT id, X'{scope}', 0 FROM fleet WHERE (SELECT ok FROM ready) = 1
      ON CONFLICT (claimant) DO NOTHING;
    SELECT ok FROM ready;
    COMMIT;"

private def selected (scope : String) (who : UInt64) := s!"
  claimant = '{who}' AND scope = X'{scope}' AND {active scope}"

-- Successful assignments remain in the grant inventory after release.
-- The count therefore detects even a whole claim and release between
-- idle observations, without changing the grant writer.
private def generation (who : UInt64) := s!"(SELECT count(*)
  FROM hydra_resource_reserved_grants WHERE claimant = '{who}' AND assignment IS NOT NULL)"

private def observe (scope : String) (who : UInt64) : String := s!"
  SELECT {charged s!"'{who}'"} || ':' || enabled || ':' || {generation who}
  FROM hydra_resource_worker_gate WHERE {selected scope who};"

private def closeIdle (scope : String) (who : UInt64) (count : Nat) : String := s!"
  BEGIN IMMEDIATE;
  UPDATE hydra_resource_worker_gate SET enabled = 0
  WHERE {selected scope who} AND {generation who} = {count} AND NOT {charged s!"'{who}'"};
  SELECT changes() FROM hydra_resource_worker_gate WHERE {selected scope who};
  COMMIT;"

private def reopen (scope : String) (who : UInt64) : String := s!"
  BEGIN IMMEDIATE;
  UPDATE hydra_resource_worker_gate SET enabled = 1 WHERE {selected scope who};
  SELECT changes();
  COMMIT;"

end Hydra.Agent.Recovery.WarmSQLite
