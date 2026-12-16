module

public import HydraElasticity.WarmPool.Storage
public import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionPostgres.ResourceReserved.HeldPage
public import HydraSqlPostgres.Transaction
import HydraSql.Batch
public import HydraWorker.NamedAuthority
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

/-- The ledger UUID, worker protocol history and deployment scope are immutable.
The roster and reservation mode are fixed at installation. -/
public structure Config where
  /-- Original PostgreSQL pool UUID in 32 lowercase hexadecimal digits. -/
  history : String
  /-- Independently provisioned worker history in 64 lowercase hexadecimal digits. -/
  wireHistory : String
  /-- Name of the reservation pool. -/
  pool : String
  /-- Resource limits compared in canonical name order. -/
  limits : Array Hydra.Completion.ResourceReservation.Limit
  /-- Independent deployment identity in 64 lowercase hexadecimal digits. -/
  scope : String
  /-- Nonempty set of distinct workers provisioned together. -/
  claimants : Array UInt64

/-- Select the route from the fixed wire history, deployment scope and claimant. -/
public def Config.route (c : Config) (claimant : UInt64) : Agent.NamedAuthority.Route :=
  ⟨c.wireHistory, c.scope, claimant⟩

private structure Fleet where
  roster : String
  wireHistory : String
  scope : String

private structure Binding extends Fleet where
  poolMatch : String
  lock : String

private def fleet (c : Config) : IO Fleet := do
  unless Agent.ReservationScope.valid c.wireHistory && Agent.ReservationScope.valid c.scope &&
      !c.claimants.isEmpty &&
      c.claimants.toList.eraseDups.length == c.claimants.size do
    throw (IO.userError "invalid PostgreSQL warm pool identity, scope or roster")
  let roster := String.intercalate "," ((c.claimants.qsort (· < ·)).toList.map toString)
  return {
    roster := s!"ARRAY[{roster}]::numeric[]"
    wireHistory := s!"decode('{c.wireHistory}', 'hex')"
    scope := s!"decode('{c.scope}', 'hex')"
  }

private def validHistory (history : String) : Bool :=
  history.length == 32 && (Sql.decodeBlob history).isSome

private def matchesPool (c : Config) (mode : Mode) :=
  let w : HeldPage.Window :=
    ⟨c.history, c.pool, c.limits.qsort (fun a b => a.name < b.name), 0, 0, mode⟩
  s!"p.singleton AND p.binding = decode('{Sql.encodeBlob w.binding}', 'hex')
    AND (to_regclass('hydra_resource_reserved.launches') IS NOT NULL) = {if mode == .ordinary then "false" else "true"}"

-- As in grant and release, take the pool lock before the statement
-- reading grants. A statement that waited for the lock can have an old snapshot.
private def bind (c : Config) (mode : Mode := .ordinary) : IO Binding := do
  unless validHistory c.history do throw (IO.userError "invalid PostgreSQL warm pool history")
  let poolMatch := s!"{matchesPool c mode} AND uuid_send(p.lineage) = decode('{c.history}', 'hex')"
  return {
    toFleet := ← fleet c
    poolMatch
    lock := s!"
      DO $lock$ BEGIN
        PERFORM 1 FROM hydra_resource_reserved.pool p WHERE {poolMatch} FOR UPDATE;
        IF NOT FOUND THEN RAISE EXCEPTION 'missing or changed named pool'; END IF;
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

private def install (b : Fleet) := s!"
    CREATE TABLE hydra_resource_reserved.warm_fleet (
      singleton boolean PRIMARY KEY CHECK (singleton),
      lineage uuid NOT NULL, binding bytea NOT NULL,
      wire_history bytea NOT NULL CHECK (octet_length(wire_history) = 32),
      scope bytea NOT NULL CHECK (octet_length(scope) = 32),
      claimants numeric[] NOT NULL, epoch bigint NOT NULL CHECK (epoch >= 0));
    CREATE TABLE hydra_resource_reserved.warm_workers (
      claimant numeric(20,0) PRIMARY KEY,
      instance bytea CHECK (octet_length(instance) BETWEEN 1 AND 128));
    DO $install$ BEGIN
      IF {held s!"ANY({b.roster})"} THEN RAISE EXCEPTION 'new warm claimant has a hold'; END IF;
    END $install$;
    INSERT INTO hydra_resource_reserved.warm_fleet
      SELECT singleton, lineage, binding, {b.wireHistory}, {b.scope}, {b.roster}, 0
      FROM hydra_resource_reserved.pool;
    INSERT INTO hydra_resource_reserved.warm_workers (claimant) SELECT unnest({b.roster});
"

/-- Install closed gates once, separately from runtime access. Never adopt
an active claimant or rebuild missing rows on a scaler restart. -/
public def provision (tx : Transaction) (c : Config) : IO Unit := do
  let b ← bind c
  let answer ← tx s!"{b.lock}{install b.toFleet}
    SELECT 'installed'" false
  unless answer == "installed" do throw (IO.userError "unconfirmed warm pool installation")

private def fleetMatch (b : Fleet) :=
  s!"f.wire_history = {b.wireHistory}
    AND f.scope = {b.scope} AND f.claimants = {b.roster}
    AND f.claimants = ARRAY(SELECT claimant FROM hydra_resource_reserved.warm_workers ORDER BY claimant)"

-- Both observations check the same fleet and pool in one statement.
private def joinedFleet :=
  "hydra_resource_reserved.pool p
    JOIN hydra_resource_reserved.warm_fleet f USING (singleton, lineage, binding)"

private def recoverBound (tx : Transaction) (c : Config) (mode : Mode) : IO Config := do
  unless c.history.isEmpty do throw (IO.userError "expected an unpinned history for recovery")
  let b ← fleet c
  let history ← tx s!"
    SELECT encode(uuid_send(p.lineage), 'hex') FROM {joinedFleet}
    WHERE {matchesPool c mode} AND {fleetMatch b}" true
  unless validHistory history do throw (IO.userError "missing or changed provisioned PostgreSQL warm pool")
  return {c with history}

private def guardFleet (b : Binding) (epoch : Option Nat) :=
  let owner := epoch.elim "true" fun n => s!"f.epoch = {n}"
  s!"{b.lock}
    DO $guard$ BEGIN
      IF NOT EXISTS (SELECT FROM pg_attribute
        WHERE attrelid = 'hydra_resource_reserved.warm_fleet'::regclass
          AND attname = 'wire_history' AND NOT attisdropped) THEN
        RAISE EXCEPTION 'warm fleet lacks worker history, offline migration required';
      END IF;
      IF NOT EXISTS (
        SELECT 1 FROM hydra_resource_reserved.warm_fleet f
        JOIN hydra_resource_reserved.pool p USING (singleton, lineage, binding)
        WHERE {owner} AND {fleetMatch b.toFleet}
      ) THEN RAISE EXCEPTION 'missing, changed or superseded warm fleet'; END IF;
    END $guard$;"

private def instanceBytes := "COALESCE(encode(w.instance, 'hex'), '-')"

private def decodeInstance (uid : String) : IO (Option Agent.WorkerInstance) := do
  if uid == "-" then return none
  let some text := (Sql.decodeBlob uid).bind String.fromUTF8?
    | throw (IO.userError "invalid warm worker identity")
  return some (← IO.ofExcept (Agent.WorkerInstance.parse text))

/-- Check the submitted worker route against the configured listener and
the retained ordinary fleet. A matching closed gate returns none. An open
gate names the admitted instance only at this observation. Neither result
confers permission to launch or authenticates the caller. -/
public def observeRoute (tx : Transaction) (c : Config) (claimant : UInt64)
    (submitted : Agent.NamedAuthority.Route) : IO (Option Agent.WorkerInstance) := do
  let b ← bind c
  unless c.claimants.contains claimant && submitted == ⟨c.wireHistory, c.scope, claimant⟩ do
    throw (IO.userError "unexpected warm worker route")
  decodeInstance (← tx s!"{guardFleet b none}
    SELECT {instanceBytes} FROM hydra_resource_reserved.warm_workers w
    WHERE w.claimant = {claimant}" false)

private def decode (value : String) : IO Demand := do
  let [charge, uid, count] := value.splitOn ":" | throw (IO.userError "missing warm worker")
  let some generation := count.toNat? | throw (IO.userError "invalid warm grant count")
  unless charge == "true" || charge == "false" do throw (IO.userError "invalid warm hold")
  let admitted ← decodeInstance uid
  return ⟨charge == "true", admitted, generation⟩

private def grantCount := s!"(SELECT count(*) {assignments} AND g.claimant = w.claimant)"

private def demandColumns :=
  s!"{held "w.claimant"}::text || ':' || {instanceBytes} || ':' || {grantCount}"

-- This is one statement under READ COMMITTED. In particular the roster,
-- epochs, grants and gates cannot be read across different snapshots.
private def inspectBound (tx : Transaction) (c : Config) (b : Binding) :
    IO (Array Observation) := do
  let ordered := String.intercalate "," (c.claimants.toList.map toString)
  let result ← tx s!"
    SELECT w.claimant::text || ':' || f.epoch::text || ':' || {demandColumns}
    FROM {joinedFleet},
         unnest(ARRAY[{ordered}]::numeric[]) WITH ORDINALITY AS requested(claimant, position)
    JOIN hydra_resource_reserved.warm_workers w USING (claimant)
    WHERE {b.poolMatch} AND {fleetMatch b.toFleet}
    ORDER BY requested.position" true
  let invalid := IO.userError "missing or inconsistent warm worker in inspected PostgreSQL fleet"
  let rows := result.splitOn "\n"
  unless rows.length == c.claimants.size do throw invalid
  let mut snapshot := #[]
  for row in rows, claimant in c.claimants do
    let who :: epochText :: columns := row.splitOn ":" | throw invalid
    let some epoch := epochText.toNat? | throw invalid
    unless who == toString claimant do throw invalid
    snapshot := snapshot.push (claimant, epoch, ← decode (String.intercalate ":" columns))
  return snapshot

private def enrollWithEpoch (tx : Transaction) (c : Config) (b : Binding)
    (activationGuard : UInt64 → Agent.WorkerInstance → String := fun _ _ => "") : IO (Nat × Ledger) := do
  let read := "SELECT epoch FROM hydra_resource_reserved.warm_fleet"
  let some prior := (← tx (guardFleet b none ++ read) false).toNat?
    | throw (IO.userError "missing warm scaler epoch")
  let answer ← tx (guardFleet b (some prior) ++
    "UPDATE hydra_resource_reserved.warm_fleet SET epoch = epoch + 1 RETURNING epoch") false
  unless answer.toNat? == some (prior + 1) do throw (IO.userError "unconfirmed warm scaler epoch")
  let run := fun (who : UInt64) (sql : String) => do
    unless c.claimants.contains who do throw (IO.userError "worker outside configured fleet")
    tx (guardFleet b (some (prior + 1)) ++ sql) false
  let charged := held "w.claimant"
  return (prior + 1, {
    observe := fun who => do
      decode (← run who s!"
        SELECT {demandColumns}
        FROM hydra_resource_reserved.warm_workers w WHERE w.claimant = {who}")
    closeIdle := fun who count => do
      let result ← run who s!"
        WITH closed AS (
          UPDATE hydra_resource_reserved.warm_workers w SET instance = NULL
          WHERE w.claimant = {who} AND {grantCount} = {count} AND NOT {charged} RETURNING 1)
        SELECT count(*) FROM closed"
      match result with
      | "1" => return true
      | "0" => return false
      | _ => throw (IO.userError "unconfirmed warm gate closure")
    reopen := fun who worker => do
      let result ← run who s!"
        UPDATE hydra_resource_reserved.warm_workers
        SET instance = decode('{Sql.encodeBlob worker.text.toUTF8}', 'hex')
        WHERE claimant = {who}{activationGuard who worker} RETURNING 1"
      unless result == "1" do throw (IO.userError "unconfirmed warm gate activation")
  })

private def enroll (tx : Transaction) (c : Config) (b : Binding)
    (activationGuard : UInt64 → Agent.WorkerInstance → String := fun _ _ => "") : IO Ledger :=
  Prod.snd <$> enrollWithEpoch tx c b activationGuard

/-- Acquire the next epoch without resetting any admitted instance.
An enrollment delayed past another successful acquisition fails. -/
public def openLedger (tx : Transaction) (c : Config) : IO Ledger := do
  let b ← bind c
  enroll tx c b

end Hydra.Controller.WarmPool.Postgres
