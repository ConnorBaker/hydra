module

public import HydraElasticity.WarmPool
public import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionPostgres.ResourceReserved.HeldPage
public import HydraSqlPostgres.Transaction
import HydraSql.Batch
import HydraWorker.ReservationScope.Core
import HydraWorkerRecovery.WorkerInstance

/-!
Scaler observations and gate decisions on a protected ordinary named pool.
The caller supplies READ COMMITTED transactions on one retained writer and
restricts schema changes to provisioning. Serialize turns within one scaler
epoch. Replace the scaler after an uncertain write before resuming turns.

These gates do not grant or prevent launches by themselves. A launch adapter
must check the admitted worker in its own claim transaction before physical
contraction can rely on this ledger. No writer promotion is implemented here.
-/

namespace Hydra.Controller.WarmPool.Postgres

open Hydra.Completion.ResourceReservedPostgres
open Hydra.Sql.Postgres (Transaction)

/-- The native ledger UUID and the separate deployment scope are immutable.
The roster is fixed at installation. Only ordinary reservations are supported. -/
public structure Config where
  /-- Original PostgreSQL pool UUID in 32 lowercase hexadecimal digits. -/
  history : String
  /-- Name of the ordinary reservation pool. -/
  pool : String
  /-- Resource limits compared in canonical name order. -/
  limits : Array Hydra.Completion.ResourceReservation.Limit
  /-- Independent deployment identity in 64 lowercase hexadecimal digits. -/
  scope : String
  /-- Nonempty set of distinct workers provisioned together. -/
  claimants : Array UInt64

private structure Binding where
  lock : String
  roster : String
  scope : String

-- As in grant and release, take the pool lock before the statement
-- reading grants. A statement that waited for the lock can have an old snapshot.
private def bind (c : Config) : IO Binding := do
  unless c.history.length == 32 && (Sql.decodeBlob c.history).isSome &&
      Agent.ReservationScope.valid c.scope && !c.claimants.isEmpty &&
      c.claimants.toList.eraseDups.length == c.claimants.size do
    throw (IO.userError "invalid PostgreSQL warm pool identity, scope or roster")
  let w : HeldPage.Window :=
    ⟨c.history, c.pool, c.limits.qsort (fun a b => a.name < b.name), 0, 0, .ordinary⟩
  let roster := String.intercalate "," ((c.claimants.qsort (· < ·)).toList.map toString)
  return {
    roster := s!"ARRAY[{roster}]::numeric[]"
    scope := s!"decode('{c.scope}', 'hex')"
    lock := s!"
      DO $lock$ BEGIN
        PERFORM 1 FROM hydra_resource_reserved.pool
          WHERE singleton AND uuid_send(lineage) = decode('{c.history}', 'hex')
            AND binding = decode('{Sql.encodeBlob w.binding}', 'hex')
            AND to_regclass('hydra_resource_reserved.launches') IS NULL
          FOR UPDATE;
        IF NOT FOUND THEN RAISE EXCEPTION 'missing or changed ordinary named pool'; END IF;
      END $lock$;"
  }

-- A superseded or completed assignment can still occupy its slot. Even
-- an all-zero resource vector must prevent closure while the slot is held.
private def assignments := "
  FROM hydra_resource_reserved.recoverable_grants g
  JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation)
  WHERE g.assignment IS NOT NULL"

private def held (claimant : String) :=
  s!"EXISTS (SELECT 1 {assignments} AND s.held AND g.claimant = {claimant})"

/-- Install closed gates once, separately from runtime access. Never adopt
an active claimant or rebuild missing rows on a scaler restart. -/
public def provision (tx : Transaction) (c : Config) : IO Unit := do
  let b ← bind c
  let answer ← tx s!"{b.lock}
    CREATE TABLE hydra_resource_reserved.warm_fleet (
      singleton boolean PRIMARY KEY CHECK (singleton),
      lineage uuid NOT NULL, binding bytea NOT NULL,
      scope bytea NOT NULL CHECK (octet_length(scope) = 32),
      claimants numeric[] NOT NULL, epoch bigint NOT NULL CHECK (epoch >= 0));
    CREATE TABLE hydra_resource_reserved.warm_workers (
      claimant numeric(20,0) PRIMARY KEY,
      instance bytea CHECK (octet_length(instance) BETWEEN 1 AND 128));
    DO $install$ BEGIN
      IF {held s!"ANY({b.roster})"} THEN RAISE EXCEPTION 'new warm claimant has a hold'; END IF;
    END $install$;
    INSERT INTO hydra_resource_reserved.warm_fleet
      SELECT singleton, lineage, binding, {b.scope}, {b.roster}, 0 FROM hydra_resource_reserved.pool;
    INSERT INTO hydra_resource_reserved.warm_workers (claimant) SELECT unnest({b.roster});
    SELECT 'installed'" false
  unless answer == "installed" do throw (IO.userError "unconfirmed warm pool installation")

private def guardFleet (b : Binding) (epoch : Option Nat) :=
  let owner := epoch.elim "true" fun n => s!"f.epoch = {n}"
  s!"{b.lock}
    DO $guard$ BEGIN
      IF NOT EXISTS (
        SELECT 1 FROM hydra_resource_reserved.warm_fleet f
        JOIN hydra_resource_reserved.pool p USING (singleton, lineage, binding)
        WHERE {owner} AND f.scope = {b.scope} AND f.claimants = {b.roster}
          AND f.claimants = ARRAY(SELECT claimant FROM hydra_resource_reserved.warm_workers ORDER BY claimant)
      ) THEN RAISE EXCEPTION 'missing, changed or superseded warm fleet'; END IF;
    END $guard$;"

private def decode (value : String) : IO Demand := do
  let [charge, uid, count] := value.splitOn ":" | throw (IO.userError "missing warm worker")
  let some generation := count.toNat? | throw (IO.userError "invalid warm grant count")
  unless charge == "true" || charge == "false" do throw (IO.userError "invalid warm hold")
  let admitted ← if uid == "-" then pure none else do
    let some text := (Sql.decodeBlob uid).bind String.fromUTF8?
      | throw (IO.userError "invalid warm worker identity")
    pure (some (← IO.ofExcept (Agent.WorkerInstance.parse text)))
  return ⟨charge == "true", admitted, generation⟩

/-- Acquire the next epoch without resetting any admitted instance.
An enrollment delayed past another successful acquisition fails. -/
public def openLedger (tx : Transaction) (c : Config) : IO Ledger := do
  let b ← bind c
  let read := "SELECT epoch FROM hydra_resource_reserved.warm_fleet"
  let some prior := (← tx (guardFleet b none ++ read) false).toNat?
    | throw (IO.userError "missing warm scaler epoch")
  let answer ← tx (guardFleet b (some prior) ++
    "UPDATE hydra_resource_reserved.warm_fleet SET epoch = epoch + 1 RETURNING epoch") false
  unless answer.toNat? == some (prior + 1) do throw (IO.userError "unconfirmed warm scaler epoch")
  let run := fun (who : UInt64) (sql : String) => do
    unless c.claimants.contains who do throw (IO.userError "worker outside configured fleet")
    tx (guardFleet b (some (prior + 1)) ++ sql) false
  let generation := s!"(SELECT count(*) {assignments} AND g.claimant = w.claimant)"
  let charged := held "w.claimant"
  return {
    observe := fun who => do
      decode (← run who s!"
        SELECT {charged}::text || ':' || COALESCE(encode(w.instance, 'hex'), '-') || ':' || {generation}
        FROM hydra_resource_reserved.warm_workers w WHERE w.claimant = {who}")
    closeIdle := fun who count => do
      let result ← run who s!"
        WITH closed AS (
          UPDATE hydra_resource_reserved.warm_workers w SET instance = NULL
          WHERE w.claimant = {who} AND {generation} = {count} AND NOT {charged} RETURNING 1)
        SELECT count(*) FROM closed"
      match result with
      | "1" => return true
      | "0" => return false
      | _ => throw (IO.userError "unconfirmed warm gate closure")
    reopen := fun who worker => do
      let result ← run who s!"
        UPDATE hydra_resource_reserved.warm_workers
        SET instance = decode('{Sql.encodeBlob worker.text.toUTF8}', 'hex')
        WHERE claimant = {who} RETURNING 1"
      unless result == "1" do throw (IO.userError "unconfirmed warm gate activation")
  }

end Hydra.Controller.WarmPool.Postgres
