module

public import HydraElasticityPostgres.WarmPool
public import HydraCompletionPostgres.ResourceReserved.Launch
public import HydraWorkerRecovery.Recovery.Admission
public import HydraWorker.NamedAuthority.ManagedAdmission
import all HydraElasticityPostgres.WarmPool
import HydraCompletionPostgres.ResourceReserved
import HydraCompletionPostgres.Launch
import HydraSqlApi.Batch

/-!
One dedicated managed fleet per fresh named reservation history. Trust
the schema owner and the configured READ COMMITTED transaction on a
single protected durable writer. Do not give workers direct SQL access,
installer privileges, or supervisory retirement and evidence methods.
The caller authenticates the route, worker lifetime and occurrence,
never reuses an occurrence across lifetimes, and checks irreversible
whole-attempt closure for the original instance before recording evidence. Physical
entry must separately arbitrate against drain and replacement.
-/

namespace Hydra.Controller.WarmPool.Postgres.Managed

open Hydra.Completion
open Hydra.Completion.ResourceReservedPostgres
open Hydra.Agent (WorkerInstance)
open Hydra.Agent.Recovery
open Hydra.Agent.RecoveryPostgres
open Hydra.Sql.Postgres (Transaction)

private structure Context where
  tx : Transaction
  config : Config

private abbrev ManagedM := ReaderT Context IO

private def provisionWithM (extra : String) : ManagedM Config := do
  let { tx, config := c } ← read
  unless c.history.isEmpty do throw (IO.userError "expected an unprovisioned warm pool")
  let limits ← ordered c.pool c.limits
  let b ← fleet c
  let ddl := s!"
    DO $$ BEGIN
      IF NOT current_setting('hydra.fresh_pool')::boolean THEN
        RAISE EXCEPTION 'warm launch installation requires an empty namespace';
      END IF;
    END $$;
    {settlementSchema .named}
    ALTER TABLE hydra_resource_reserved.launches ADD COLUMN instance bytea
      CHECK (octet_length(instance) BETWEEN 1 AND 128),
      ADD CHECK ((instance IS NULL) = (state = 'retired-unused'));
    {install b}{extra}"
  let id ← configure tx (bytes (poolBinding c.pool limits .managedWarm)) (some ddl)
  return {c with history := id}

private def provisionWith (tx : Transaction) (c : Config) (extra : String) : IO Config :=
  (provisionWithM extra).run ⟨tx, c⟩

/-- Create the named history and initially closed gates together. Supply
an empty native history and retain the newly returned UUID independently.
Never upgrade or repair an existing namespace by provisioning. -/
public def provision (tx : Transaction) (c : Config) : IO Config :=
  provisionWith tx c ""

-- Compare all retained foreign occurrences, including older instances
-- behind the current gate. The enclosing activation takes the fleet lock.
private def activationGuard (claimant : UInt64) (worker : WorkerInstance) : String :=
  let instanceId := bytes worker.text
  s!" AND (instance = {instanceId} OR NOT EXISTS (
    SELECT 1 FROM hydra_resource_reserved.recoverable_grants g
    JOIN hydra_resource_reserved.launches l USING (request_id, generation, assignment)
    WHERE g.claimant = {claimant} AND l.instance IS NOT NULL AND l.instance <> {instanceId}
      AND (l.state <> 'retired-claimed' OR l.quiet_evidence IS NULL)))"

private def admittedM (claimant : UInt64) : ManagedM (Option Agent.WorkerInstance) := do
  let { tx, config := c } ← read
  unless c.claimants.contains claimant do throw (IO.userError "worker outside managed fleet")
  let b ← bind c .managedWarm
  decodeInstance (← tx s!"{guardFleet b none}
    SELECT {instanceBytes} FROM hydra_resource_reserved.warm_workers w
    WHERE w.claimant = {claimant}" false)

/-- Observe the admitted instance without acquiring a scaler epoch.
An observation cannot authorize Start. The worker must claim under its
own identity in the protected transaction. -/
public def admitted (tx : Transaction) (c : Config) (claimant : UInt64) :
    IO (Option Agent.WorkerInstance) :=
  (admittedM claimant).run ⟨tx, c⟩

-- Both protected host profiles need the intake owner. Recheck after the
-- pool lock on every transaction, including the epoch comparison itself.
private def plain := "to_regclass('hydra_resource_reserved.warm_intake') IS NULL
    AND to_regclass('hydra_resource_reserved.warm_lease') IS NULL"

private def openScalerM : ManagedM Scaler := do
  let { tx, config := c } ← read
  let b ← bind c .managedWarm
  let lock := b.lock ++ s!"
    DO $plain$ BEGIN
      IF NOT ({plain}) THEN RAISE EXCEPTION 'managed scaler requires a plain fleet'; END IF;
    END $plain$;"
  enrollWithEpoch tx c { b with lock } activationGuard

/-- Acquire scaler ownership of a managed fleet without controlled intake.
A gate change waits for exact closure of every foreign retained claim.
Reasserting the current instance proceeds. The hold can remain until
separate settlement. -/
public def openLedger (tx : Transaction) (c : Config) : IO Ledger :=
  (·.ledger) <$> openScalerM.run ⟨tx, c⟩

private def inspectM : ManagedM (Array Observation) := do
  let { tx, config := c } ← read
  let b ← bind c .managedWarm
  let ordered := String.intercalate "," (c.claimants.toList.map toString)
  let result ← tx s!"
    SELECT w.claimant::text || ':' || f.epoch::text || ':' || {demandColumns}
    FROM hydra_resource_reserved.pool p
    JOIN hydra_resource_reserved.warm_fleet f USING (singleton, lineage, binding)
    CROSS JOIN unnest(ARRAY[{ordered}]::numeric[]) WITH ORDINALITY AS requested(claimant, position)
    JOIN hydra_resource_reserved.warm_workers w USING (claimant)
    WHERE {b.poolMatch} AND {fleetMatch b.toFleet} AND {plain}
    ORDER BY requested.position" true
  let invalid := IO.userError "missing or inconsistent plain PostgreSQL warm fleet"
  let rows := result.splitOn "\n"
  unless rows.length == c.claimants.size do throw invalid
  let mut snapshot := #[]
  for row in rows, claimant in c.claimants do
    let who :: epochText :: columns := row.splitOn ":" | throw invalid
    let some epoch := epochText.toNat? | throw invalid
    unless who == toString claimant do throw invalid
    snapshot := snapshot.push (claimant, epoch, ← decode (String.intercalate ":" columns))
  return snapshot

/-- Read one ordered snapshot of the configured plain fleet without
advancing the epoch or taking a writer lock. -/
public def inspect (tx : Transaction) (c : Config) : IO (Array Observation) :=
  inspectM.run ⟨tx, c⟩

/-- The caller supplies the original protected writer and fixed binding
for both read-only inspection and plain-fleet enrollment. -/
public def storage (tx : Transaction) (c : Config) : Storage :=
  ⟨openScalerM.run ⟨tx, c⟩, inspectM.run ⟨tx, c⟩⟩

private abbrev Contract := GrantRecovery.Dispatch UInt64 UInt64 String

/-- Supervisor ports for one fixed, authenticated worker listener.
The store and journal are fleet-wide. Only claimAt can grant a launch. -/
public structure Pool where
  /-- Named reservations with protected settlement and completion evidence. -/
  store : ReservedEvidenceStore UInt64 UInt64 String ByteArray
  /-- Live capacity from this same guarded writer for planning. -/
  capacity : IO (Array ResourceReservation.Load)
  /-- Maintenance, retirement and drain. Both generic claim paths refuse. -/
  journal : Agent.Recovery.Journal UInt64 UInt64 String
  /-- Original instance for this exact retained execution, even after replacement. -/
  readInstance : Key → GrantRecovery.Dispatch UInt64 UInt64 String → ExecutionIdentity →
    IO (Option WorkerInstance)
  /-- Bind permission to one executor and execution occurrence on this route. -/
  claimAt : Agent.NamedAuthority.Route → WorkerInstance → Key → GrantRecovery.Dispatch UInt64 UInt64 String → ExecutionIdentity → IO Claim
  /-- Read the exact still-launchable occurrence for the currently admitted instance. -/
  readLaunchableAt : Agent.NamedAuthority.Route → WorkerInstance → Key →
    GrantRecovery.Dispatch UInt64 UInt64 String → (occurrence : ExecutionIdentity) →
    IO (Option { observed : ExecutionIdentity // observed = occurrence })

/-- Project the protected worker-side operations without exporting maintenance,
historical inventory or a completion writer. -/
public def Pool.admission (pool : Pool) : Agent.NamedAuthority.ManagedAdmission where
  claimAt route worker handle occurrence :=
    pool.claimAt route worker handle.key handle.dispatch occurrence
  readLaunchableAt route worker handle occurrence :=
    pool.readLaunchableAt route worker handle.key handle.dispatch occurrence

private def acquire (execute : Transaction) (actor : WorkerInstance) (key : Key) (d : Contract)
    (id : ExecutionIdentity) : IO Claim := do
  let exact ← exactGrant key d
  let boundary ← encodePart id.boundary
  let occurrence ← encodePart id.occurrence
  let instanceId := bytes actor.text
  -- execute takes the pool lock before the fleet check. Resolution
  -- also needs the generation lock. Recheck all mutable state after
  -- waiting and return the UID from INSERT, never from a replay.
  let result ← execute s!"
    {lockGeneration .named key}
    {lockSlot .named key d}
    WITH fresh AS (
      INSERT INTO hydra_resource_reserved.launches
        (request_id, generation, assignment, state, boundary, occurrence, instance)
      SELECT g.request_id, g.generation, g.assignment, 'claimed', {boundary}, {occurrence}, w.instance
      FROM hydra_resource_reserved.recoverable_grants g {heldSlot .named}
      JOIN hydra_resource_reserved.recoverable_requests r
        ON (r.request_id, r.generation, r.winning_operation) = (g.request_id, g.generation, g.operation)
      JOIN hydra_resource_reserved.warm_workers w ON w.claimant = g.claimant
      WHERE {exact} AND r.state = 'pending' AND w.instance = {instanceId}
      ON CONFLICT (request_id, generation, assignment) DO NOTHING
      RETURNING instance)
    SELECT COALESCE((SELECT encode(instance, 'hex') FROM fresh), ({permission .named exact}))" false
  let answer : Admission ← match result with
    | "claimed" => pure .spent
    | "unknown" | "unrecorded" | "retired-unused" | "retired-claimed" => pure .refused
    | uid => do
      let some inserted ← decodeInstance uid | throw (IO.userError "missing insertion identity")
      pure (.inserted inserted)
  return answer.decideClaim actor

private def requireSupervisor (claimant : UInt64) (actor : WorkerInstance) : String :=
  s!"
    DO $supervisor$ BEGIN
      PERFORM 1 FROM hydra_resource_reserved.warm_workers
        WHERE claimant = {claimant} AND instance = {bytes actor.text} FOR UPDATE;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'managed supervisor instance is not admitted';
      END IF;
    END $supervisor$;"

-- Lock the pool before locking the actor row, the same order as gate changes.
-- A stale snapshot may not authorize a write using the superseded row version.
private def openPoolsM (claimant : UInt64) : ManagedM (Option WorkerInstance → Pool) := do
  let { tx, config := c } ← read
  unless c.claimants.contains claimant do throw (IO.userError "unconfigured worker listener")
  let limits ← ordered c.pool c.limits
  let b ← bind c .managedWarm
  let guard := guardFleet b none
  let execute : Transaction := fun sql _ => tx (guard ++ sql) false
  let lineage : LedgerLineage := ⟨"hydra_resource_reserved", c.history, discard (execute "SELECT 1" true)⟩
  lineage.verify
  let checkRoute := fun (submitted : Agent.NamedAuthority.Route) (d : Contract) => do
    unless submitted == c.route claimant && d.claimant == claimant do
      throw (IO.userError "unexpected managed warm route")
  return fun actor =>
    let fence := actor.elim "" (requireSupervisor claimant)
    let supervised : Transaction := fun sql readOnly =>
      tx (guard ++ (if readOnly then "" else fence) ++ sql) false
    let pool : Launch.Pool := Launch.attachWith limits lineage supervised
    let store := pool.store
    let journal := pool.journal
    let managed := journal.managed.map fun methods =>
      {methods with claim := fun _ _ _ => pure .refused}
    {
      store := {store with grant := fun key op request => do
        unless c.claimants.contains request.claimant do throw (IO.userError "worker outside warm fleet")
        store.grant key op request}
      capacity := pool.capacity
      journal := {journal with managed}
      readInstance := fun key d id => do
        let exact ← exactGrant key d
        let identity ← exactIdentity id
        decodeInstance (← execute s!"SELECT COALESCE((
          SELECT encode(l.instance, 'hex')
          FROM hydra_resource_reserved.recoverable_grants g JOIN hydra_resource_reserved.launches l
            USING (request_id, generation, assignment)
          WHERE {exact} AND {identity}), '-')" true)
      claimAt := fun submitted actor key d id => do
        checkRoute submitted d
        acquire execute actor key d id
      readLaunchableAt := fun submitted actor key d id => do
        checkRoute submitted d
        let occurrence ← exactIdentity id
        let instanceId := bytes actor.text
        let some observed ← readLaunchableIn .named execute key d s!"
          {occurrence} AND l.instance = {instanceId}
          AND EXISTS (
            SELECT 1 FROM hydra_resource_reserved.warm_workers w
            WHERE w.claimant = {claimant} AND w.instance = {instanceId})" | return none
        if exact : observed.identity = id then return some ⟨observed.identity, exact⟩
        throw (IO.userError "managed entry observation changed the execution occurrence")
    }

/-- Reopen the trusted controller ports without provisioning. Every effect
checks the retained native and wire histories, roster, deployment scope,
limits and pool mode. -/
public def reopen (tx : Transaction) (c : Config) (claimant : UInt64) : IO Pool := do
  let pools ← (openPoolsM claimant).run ⟨tx, c⟩
  return pools none

/-- An opened authority whose admission and worker ports use one protected writer. -/
public structure ScopedPool (route : Agent.NamedAuthority.Route) where
  private mk ::
  private pool : Pool
  private supervisorPool : WorkerInstance → Pool

/-- Check the retained native history and retain the configured worker route. -/
public def reopenScoped (tx : Transaction) (c : Config) (claimant : UInt64) :
    IO (ScopedPool (c.route claimant)) := do
  let pools ← (openPoolsM claimant).run ⟨tx, c⟩
  return ⟨pools none, fun actor => pools (some actor)⟩

/-- Project only the admission operations from the checked pool. -/
public def ScopedPool.admission {route : Agent.NamedAuthority.Route} (opened : ScopedPool route) :
    Agent.NamedAuthority.ManagedAdmission.At route where
  claim actor handle occurrence := opened.pool.admission.claimAt route actor handle.val occurrence
  readLaunchable actor handle occurrence :=
    opened.pool.admission.readLaunchableAt route actor handle.val occurrence

/-- Open just the admission port on the same route as the checked writer. -/
public def reopenAdmission (tx : Transaction) (c : Config) (claimant : UInt64) :
    IO (Agent.NamedAuthority.ManagedAdmission.At (c.route claimant)) :=
  ScopedPool.admission <$> reopenScoped tx c claimant

end Hydra.Controller.WarmPool.Postgres.Managed
