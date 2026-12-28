module

public import HydraElasticity.WarmPool.Storage
public import HydraCompletionApi.ResourceReservation.Json
public import HydraCompletionPostgres.ResourceReserved
public import HydraSqlPostgres.Transaction
import HydraSqlApi.Batch
import HydraSqlApi.Reply
public import HydraWorker.NamedAuthority
import HydraWorker.ReservationScope.Core
import HydraWorkerRecovery.WorkerInstance
public import HydraFoundation.Distinct
public import Std.Data.ExtTreeSet.Basic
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
open Hydra.Sql.Postgres (PgHex Transaction)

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

/-- Validated SQL fragments identifying a warm fleet's wire history,
deployment scope, and canonical claimant roster. -/
public structure Fleet where
  private mk ::
  /-- Local gate membership and progress, derived alongside the SQL roster. -/
  members : Std.ExtTreeSet UInt64
  /-- Canonical PostgreSQL `ARRAY[...]::numeric[]` literal for the sorted roster. -/
  roster : String
  /-- Validated `pg_catalog.decode(..., 'hex')` literal for the 32-byte wire history. -/
  wireHistory : String
  /-- Validated `pg_catalog.decode(..., 'hex')` literal for the 32-byte deployment scope. -/
  scope : String

/-- Validated SQL fragments binding a warm fleet to its singleton named
reservation pool row. -/
public structure Binding extends Fleet where
  private mk ::
  /-- SQL predicate matching the singleton `hydra_resource_reserved.pool` row. -/
  poolMatch : String
  /-- PL/pgSQL `DO` block locking the matching pool row `FOR UPDATE`. -/
  lock : String

/-- Validate and merge new logical claimants into an existing nonempty distinct
roster, rejecting empty inputs, duplicates, and overlaps. -/
@[expose] public def expandClaimants (existing additions : Array UInt64) :
    Except String (Array UInt64) :=
  match CanonicalRoster.ofArray existing with
  | .error _ =>
    .error (if existing.isEmpty then "existing warm pool roster cannot be empty"
            else "existing warm pool roster contains duplicates")
  | .ok e =>
    match CanonicalRoster.ofArray additions with
    | .error _ =>
      .error (if additions.isEmpty then "claimant additions cannot be empty"
              else "claimant additions contain duplicates")
    | .ok a =>
      match CanonicalRoster.expand e a with
      | .error _ => .error "claimant additions overlap existing roster"
      | .ok merged => .ok merged.claimants

private def checkClaimant (c : Config) (claimant : UInt64)
    (msg : String := "worker outside configured fleet") : IO Unit := do
  unless c.claimants.contains claimant do throw (IO.userError msg)

private def fleet (c : Config) : IO Fleet := do
  let invalid := "invalid PostgreSQL warm pool identity, scope or roster"
  let wireHex ← IO.ofExcept ((PgHex.parse c.wireHistory (some 32)).mapError fun _ => invalid)
  let scopeHex ← IO.ofExcept ((PgHex.parse c.scope (some 32)).mapError fun _ => invalid)
  let members := Std.ExtTreeSet.ofArray c.claimants
  unless !members.isEmpty && members.size == c.claimants.size do throw (IO.userError invalid)
  let items := String.intercalate "," (members.toList.map toString)
  return {
    members
    roster := s!"ARRAY[{items}]::numeric[]"
    wireHistory := wireHex.sqlBytea
    scope := scopeHex.sqlBytea
  }

-- As in grant and release, take the pool lock before the statement
-- reading grants. A statement that waited for the lock can have an old snapshot.
/-- Validate pool history, resource limits, wire history, deployment scope, and
claimant roster, returning reusable SQL fragments for locking and matching. -/
public def bind (c : Config) (mode : Mode := .ordinary) : IO Binding := do
  let histHex ← IO.ofExcept ((PgHex.parse c.history (some 16)).mapError fun _ =>
    "invalid PostgreSQL warm pool history")
  let canonicalLimits ← IO.ofExcept
    (Hydra.Completion.ResourceReservation.Canonical.ofArray c.limits)
  let w : HeldPage.Window :=
    ⟨histHex.raw, c.pool, canonicalLimits.entries, 0, 0, mode⟩
  let bindHex := PgHex.ofBytes w.binding
  let poolMatch := s!"p.singleton AND uuid_send(p.lineage) = {histHex.sqlBytea}
    AND p.binding = {bindHex.sqlBytea}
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

/-- SQL predicate matching `hydra_resource_reserved.warm_fleet` and the
`warm_workers` roster against `b`. -/
public def fleetMatch (b : Fleet) : String :=
  s!"f.wire_history = {b.wireHistory} AND f.scope = {b.scope} AND f.claimants = {b.roster}
    AND f.claimants = ARRAY(SELECT claimant FROM hydra_resource_reserved.warm_workers ORDER BY claimant)"

/-- PL/pgSQL guard locking the named pool row and verifying the fleet row
(and optional epoch) before mutating statements. -/
public def guardFleet (b : Binding) (epoch : Option Nat) : String :=
  let owner := epoch.elim "true" fun n => s!"f.epoch = {n}"
  s!"{b.lock}
    DO $guard$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM hydra_resource_reserved.warm_fleet f
          JOIN hydra_resource_reserved.pool p USING (singleton, lineage, binding)
          WHERE {owner} AND {fleetMatch b.toFleet}) THEN
        RAISE EXCEPTION 'missing, changed or superseded warm fleet';
      END IF;
    END $guard$;"

/-- Read-only PL/pgSQL guard verifying the named pool and fleet row (and
optional epoch) without acquiring a `FOR UPDATE` lock. -/
public def guardFleetRead (b : Binding) (epoch : Option Nat := none) : String :=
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
  unless b.members.contains claimant && submitted == c.route claimant do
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
private def scalerAt (tx : Transaction) (b : Binding) (epoch : Nat)
    (activationGuard : UInt64 → Agent.WorkerInstance → String)
    (onTurn : Option (UInt64 → IO Unit) := none) : IO Scaler := do
  -- Hold the lock through reply validation. A waiting lane must see a
  -- disabled ledger before it can submit another command in this epoch.
  let usable ← Std.Mutex.new true
  let checkMember (who : UInt64) : IO Unit := do
    unless b.members.contains who do throw (IO.userError "worker outside configured fleet")
  let checkEnabled (msg : String) : Std.AtomicT Bool IO Unit := do
    unless ← get do throw (IO.userError msg)
  let run := fun (who : UInt64) (mutating : Bool) (sql : String) => show IO String from usable.atomically do
    checkEnabled "uncertain warm gate write, replace the scaler"
    checkMember who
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
          UPDATE hydra_resource_reserved.warm_workers SET instance = {(PgHex.ofUtf8 worker.text).sqlBytea}
          WHERE claimant = {who}{activationGuard who worker} RETURNING 1)
        SELECT count(*) FROM activated"
      unless result == "1" do throw (IO.userError "unconfirmed warm gate activation")
  }
  let checkUsable : IO Unit := usable.atomically (checkEnabled "uncertain warm gate write, replace the scaler")
  let completed : UInt64 → IO Unit := match onTurn with
    | none => fun _ => pure ()
    | some record => fun who => usable.atomically do
      checkEnabled "disabled warm scaler"
      checkMember who
      set false
      record who
      set true
  return ⟨epoch, ledger, checkUsable, completed⟩

private def enrollWithEpoch (tx : Transaction) (b : Binding)
    (activationGuard : UInt64 → Agent.WorkerInstance → String := fun _ _ => "") : IO Scaler := do
  let prior ← Sql.parseNatIO "missing warm scaler epoch"
    (← tx (guardFleet b none ++ "SELECT epoch FROM hydra_resource_reserved.warm_fleet") false)
  let answer ← tx (guardFleet b (some prior) ++
    "UPDATE hydra_resource_reserved.warm_fleet SET epoch = epoch + 1 RETURNING epoch") false
  unless answer.toNat? == some (prior + 1) do throw (IO.userError "unconfirmed warm scaler epoch")
  scalerAt tx b (prior + 1) activationGuard

/-- Acquire the next epoch without resetting any admitted instance.
An enrollment delayed past another successful acquisition fails. -/
public def openLedger (tx : Transaction) (c : Config) : IO Ledger := do
  return (← enrollWithEpoch tx (← bind c)).ledger

end Hydra.Controller.WarmPool.Postgres
