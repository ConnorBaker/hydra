module

public import HydraElasticity.WarmPool.Storage
public import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionPostgres.ResourceReserved
public import HydraSqlPostgres.Transaction
import HydraSqlApi.Batch
import HydraSqlApi.Reply
public import HydraWorker.NamedAuthority
import HydraWorker.ReservationScope.Core
import HydraWorkerRecovery.WorkerInstance
public import HydraFoundation.Distinct
import Std.Sync.Mutex

/-!
Scaler observations and gate decisions on a protected ordinary named pool.
The caller supplies READ COMMITTED transactions on one retained writer and
restricts schema changes to provisioning. Serialize turns within one scaler
epoch. An uncertain gate write disables this ledger across all claimants.
Replace the scaler and enroll again before resuming turns.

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

private def hexSql (hex : String) : String := s!"decode('{hex}', 'hex')"

/-- Validate and merge new logical claimants into an existing nonempty distinct
roster, rejecting empty inputs, duplicates, and overlaps. -/
@[expose] public def expandClaimants (existing additions : Array UInt64) :
    Except String (Array UInt64) :=
  if existing.isEmpty then .error "existing warm pool roster cannot be empty"
  else if additions.isEmpty then .error "claimant additions cannot be empty"
  else if !existing.allDistinct then .error "existing warm pool roster contains duplicates"
  else if !additions.allDistinct then .error "claimant additions contain duplicates"
  else if additions.any (existing.contains ·) then .error "claimant additions overlap existing roster"
  else .ok ((existing ++ additions).qsort (· < ·))

private def rosterSql (claimants : Array UInt64) : String :=
  let roster := String.intercalate "," ((claimants.qsort (· < ·)).toList.map toString)
  s!"ARRAY[{roster}]::numeric[]"

private def checkClaimant (c : Config) (claimant : UInt64)
    (msg : String := "worker outside configured fleet") : IO Unit := do
  unless c.claimants.contains claimant do throw (IO.userError msg)

private def fleet (c : Config) : IO Fleet := do
  unless Agent.ReservationScope.valid c.wireHistory && Agent.ReservationScope.valid c.scope &&
      !c.claimants.isEmpty && c.claimants.allDistinct do
    throw (IO.userError "invalid PostgreSQL warm pool identity, scope or roster")
  return {
    roster := rosterSql c.claimants
    wireHistory := hexSql c.wireHistory
    scope := hexSql c.scope
  }

-- As in grant and release, take the pool lock before the statement
-- reading grants. A statement that waited for the lock can have an old snapshot.
private def bind (c : Config) (mode : Mode := .ordinary) : IO Binding := do
  unless c.history.length == 32 && (Sql.decodeBlob c.history).isSome do
    throw (IO.userError "invalid PostgreSQL warm pool history")
  let w : HeldPage.Window :=
    ⟨c.history, c.pool, c.limits.qsort (fun a b => a.name < b.name), 0, 0, mode⟩
  let poolMatch := s!"p.singleton AND uuid_send(p.lineage) = {hexSql c.history}
    AND p.binding = {hexSql (Sql.encodeBlob w.binding)}
    AND (to_regclass('hydra_resource_reserved.launches') IS NOT NULL) = {if mode == .ordinary then "false" else "true"}"
  return {
    toFleet := ← fleet c
    poolMatch
    lock := s!"DO $lock$ BEGIN
        PERFORM 1 FROM hydra_resource_reserved.pool p WHERE {poolMatch} FOR UPDATE;
        IF NOT FOUND THEN RAISE EXCEPTION 'missing or changed named pool'; END IF;
      END $lock$;"
  }

-- A superseded or completed assignment can still occupy its slot. Even
-- an all-zero resource vector must prevent closure while the slot is held.
private def assignments := "FROM hydra_resource_reserved.recoverable_grants g
  JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation)
  WHERE g.assignment IS NOT NULL"

private def held (claimant : String) :=
  s!"EXISTS (SELECT 1 {assignments} AND s.held AND g.claimant = {claimant})"

private def install (b : Fleet) := s!"
    CREATE TABLE hydra_resource_reserved.warm_fleet (
      singleton boolean PRIMARY KEY CHECK (singleton), lineage uuid NOT NULL, binding bytea NOT NULL,
      wire_history bytea NOT NULL CHECK (octet_length(wire_history) = 32),
      scope bytea NOT NULL CHECK (octet_length(scope) = 32),
      claimants numeric[] NOT NULL, epoch bigint NOT NULL CHECK (epoch >= 0),
      pulse bigint NOT NULL DEFAULT 0 CHECK (pulse >= 0),
      elected boolean NOT NULL DEFAULT false);
    CREATE TABLE hydra_resource_reserved.warm_workers (
      claimant numeric(20,0) PRIMARY KEY, instance bytea CHECK (octet_length(instance) BETWEEN 1 AND 128));
    DO $install$ BEGIN
      IF {held s!"ANY({b.roster})"} THEN RAISE EXCEPTION 'new warm claimant has a hold'; END IF;
    END $install$;
    INSERT INTO hydra_resource_reserved.warm_fleet
      (singleton, lineage, binding, wire_history, scope, claimants, epoch)
      SELECT singleton, lineage, binding, {b.wireHistory}, {b.scope}, {b.roster}, 0 FROM hydra_resource_reserved.pool;
    INSERT INTO hydra_resource_reserved.warm_workers (claimant) SELECT unnest({b.roster});
"

/-- Install closed gates once, separately from runtime access. Never adopt
an active claimant or rebuild missing rows on a scaler restart. -/
public def provision (tx : Transaction) (c : Config) : IO Unit := do
  let b ← bind c
  unless (← tx s!"{b.lock}{install b.toFleet} SELECT 'installed'" false) == "installed" do
    throw (IO.userError "unconfirmed warm pool installation")

private def fleetMatch (b : Fleet) :=
  s!"f.wire_history = {b.wireHistory} AND f.scope = {b.scope} AND f.claimants = {b.roster}
    AND f.claimants = ARRAY(SELECT claimant FROM hydra_resource_reserved.warm_workers ORDER BY claimant)"

private def guardFleet (b : Binding) (epoch : Option Nat) :=
  let owner := epoch.elim "true" fun n => s!"f.epoch = {n}"
  s!"{b.lock}
    DO $guard$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM hydra_resource_reserved.warm_fleet f
          JOIN hydra_resource_reserved.pool p USING (singleton, lineage, binding)
          WHERE {owner} AND {fleetMatch b.toFleet}) THEN
        RAISE EXCEPTION 'missing, changed or superseded warm fleet';
      END IF;
    END $guard$;"

private def guardFleetRead (b : Binding) (epoch : Option Nat := none) :=
  let owner := epoch.elim "true" fun n => s!"f.epoch = {n}"
  s!"DO $guard$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM hydra_resource_reserved.warm_fleet f
          JOIN hydra_resource_reserved.pool p USING (singleton, lineage, binding)
          WHERE {b.poolMatch} AND {owner} AND {fleetMatch b.toFleet}) THEN
        RAISE EXCEPTION 'missing, changed or superseded warm fleet';
      END IF;
    END $guard$;"

private def instanceBytes := "COALESCE(encode(w.instance, 'hex'), '-')"

private def decodeInstance (uid : String) : IO (Option Agent.WorkerInstance) := do
  if uid == "-" then return none
  let text ← Sql.decodeTextBlobIO "invalid warm worker identity" uid
  return some (← IO.ofExcept (Agent.WorkerInstance.parse text))

private def readInstance (tx : Transaction) (b : Binding) (claimant : UInt64) :
    IO (Option Agent.WorkerInstance) := do
  decodeInstance (← tx s!"{guardFleet b none}
    SELECT {instanceBytes} FROM hydra_resource_reserved.warm_workers w
    WHERE w.claimant = {claimant}" false)

/-- Check the submitted worker route against the configured listener and
the retained ordinary fleet. A matching closed gate returns none. An open
gate names the admitted instance only at this observation. Neither result
confers permission to launch or authenticates the caller. -/
public def observeRoute (tx : Transaction) (c : Config) (claimant : UInt64)
    (submitted : Agent.NamedAuthority.Route) : IO (Option Agent.WorkerInstance) := do
  let b ← bind c
  unless c.claimants.contains claimant && submitted == ⟨c.wireHistory, c.scope, claimant⟩ do
    throw (IO.userError "unexpected warm worker route")
  readInstance tx b claimant

private def decode (value : String) : IO Demand := do
  let [charge, uid, count] := value.splitOn ":" | throw (IO.userError "missing warm worker")
  let generation ← Sql.parseNatIO "invalid warm grant count" count
  unless charge == "true" || charge == "false" do throw (IO.userError "invalid warm hold")
  return ⟨charge == "true", ← decodeInstance uid, generation⟩

private def grantCount := s!"(SELECT count(*) {assignments} AND g.claimant = w.claimant)"

private def demandColumns :=
  s!"{held "w.claimant"}::text || ':' || {instanceBytes} || ':' || {grantCount}"

-- Construct a local handle only after the writer confirms the exact epoch.
private def scalerAt (tx : Transaction) (c : Config) (b : Binding) (epoch : Nat)
    (activationGuard : UInt64 → Agent.WorkerInstance → String)
    (onTurn : Option (UInt64 → IO Unit) := none) : IO Scaler := do
  -- Hold the lock through reply validation. A waiting lane must see a
  -- disabled ledger before it can submit another command in this epoch.
  let usable ← Std.Mutex.new true
  let checkEnabled (msg : String) : Std.AtomicT Bool IO Unit := do
    unless ← get do throw (IO.userError msg)
  let run := fun (who : UInt64) (mutating : Bool) (sql : String) => show IO String from usable.atomically do
    checkEnabled "uncertain warm gate write, replace the scaler"
    checkClaimant c who
    if mutating then set false
    let result ← tx (guardFleet b (some epoch) ++ sql) false
    if mutating then
      unless result == "0" || result == "1" do throw (IO.userError "invalid warm gate update count")
      set true
    return result
  let charged := held "w.claimant"
  let ledger : Ledger := {
    observe := fun who => do decode (← run who false s!"SELECT {demandColumns} FROM hydra_resource_reserved.warm_workers w WHERE w.claimant = {who}")
    closeIdle := fun who count => do
      let result ← run who true s!"WITH closed AS (
          UPDATE hydra_resource_reserved.warm_workers w SET instance = NULL
          WHERE w.claimant = {who} AND {grantCount} = {count} AND NOT {charged} RETURNING 1)
        SELECT count(*) FROM closed"
      return result == "1"
    reopen := fun who worker => do
      let result ← run who true s!"WITH activated AS (
          UPDATE hydra_resource_reserved.warm_workers SET instance = {hexSql (Sql.encodeBlob worker.text.toUTF8)}
          WHERE claimant = {who}{activationGuard who worker} RETURNING 1)
        SELECT count(*) FROM activated"
      unless result == "1" do throw (IO.userError "unconfirmed warm gate activation")
  }
  let checkUsable : IO Unit := usable.atomically (checkEnabled "uncertain warm gate write, replace the scaler")
  let completed : UInt64 → IO Unit := match onTurn with
    | none => fun _ => pure ()
    | some record => fun who => usable.atomically do
      checkEnabled "disabled warm scaler"
      checkClaimant c who
      set false
      record who
      set true
  return ⟨epoch, ledger, checkUsable, completed⟩

private def enrollWithEpoch (tx : Transaction) (c : Config) (b : Binding)
    (activationGuard : UInt64 → Agent.WorkerInstance → String := fun _ _ => "") : IO Scaler := do
  let prior ← Sql.parseNatIO "missing warm scaler epoch"
    (← tx (guardFleet b none ++ "SELECT epoch FROM hydra_resource_reserved.warm_fleet") false)
  let answer ← tx (guardFleet b (some prior) ++
    "UPDATE hydra_resource_reserved.warm_fleet SET epoch = epoch + 1 RETURNING epoch") false
  unless answer.toNat? == some (prior + 1) do throw (IO.userError "unconfirmed warm scaler epoch")
  scalerAt tx c b (prior + 1) activationGuard

private def enroll (tx : Transaction) (c : Config) (b : Binding)
    (activationGuard : UInt64 → Agent.WorkerInstance → String := fun _ _ => "") : IO Ledger :=
  (·.ledger) <$> enrollWithEpoch tx c b activationGuard

/-- Acquire the next epoch without resetting any admitted instance.
An enrollment delayed past another successful acquisition fails. -/
public def openLedger (tx : Transaction) (c : Config) : IO Ledger := do
  let b ← bind c
  enroll tx c b

end Hydra.Controller.WarmPool.Postgres
