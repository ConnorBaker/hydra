module

public import HydraDirectoryPostgres.ExecutorDirectory.Refresh
public import HydraElasticityPostgres.WarmPool
import HydraFoundationIo.Time
public import HydraCompletionPostgres.ResourceReserved
public import HydraWorkerRecovery.Recovery.Admission
public import HydraWorker.NamedAuthority.ManagedAdmission
public import HydraWorker.ExecutionAuthority.Core
import all HydraElasticityPostgres.WarmPool
import HydraCompletionPostgres.Launch
import HydraSqlApi.Batch
import HydraSqlApi.Reply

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

private def provisionWith (tx : Transaction) (c : Config) (extra : String) : IO Config := do
  unless c.history.isEmpty do throw (IO.userError "expected an unprovisioned warm pool")
  let limits ← ordered c.pool c.limits
  let b ← fleet c
  let ddl := s!"DO $$ BEGIN
      IF NOT current_setting('hydra.fresh_pool')::boolean THEN RAISE EXCEPTION 'warm launch installation requires an empty namespace'; END IF;
    END $$;
    {settlementSchema .named}
    ALTER TABLE hydra_resource_reserved.launches ADD COLUMN instance bytea CHECK (octet_length(instance) BETWEEN 1 AND 128),
      ADD CHECK ((instance IS NULL) = (state = 'retired-unused'));
    {install b}{extra}"
  let id ← configure tx (bytes (poolBinding c.pool limits .managedWarm)) (some ddl)
  return {c with history := id}

/-- Check whether this managed warm fleet was provisioned with the complete fenced
worker activation barrier (`hydra_resource_reserved.warm_worker_activations` and
enabled `guard_activation_barrier` trigger on `recoverable_grants`). Throws on
a partial/incomplete barrier schema instead of silently treating it as disabled. -/
public def hasActivationBarrierRo (tx : Hydra.Sql.ReadOnlyTx) : IO Bool := do
  let status ← tx.query "SELECT CASE
      WHEN to_regclass('hydra_resource_reserved.warm_worker_activations') IS NOT NULL
        AND EXISTS (SELECT 1 FROM pg_catalog.pg_trigger t
          WHERE t.tgrelid = to_regclass('hydra_resource_reserved.recoverable_grants')
            AND t.tgname = 'guard_activation_barrier'
            AND NOT t.tgisinternal
            AND t.tgenabled IN ('O', 'A')) THEN 'complete'
      WHEN to_regclass('hydra_resource_reserved.warm_worker_activations') IS NULL
        AND NOT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger t
          WHERE t.tgrelid = to_regclass('hydra_resource_reserved.recoverable_grants')
            AND t.tgname = 'guard_activation_barrier'
            AND NOT t.tgisinternal) THEN 'absent'
      WHEN to_regclass('hydra_resource_reserved.warm_worker_activations') IS NULL THEN 'missing_table'
      WHEN NOT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger t
          WHERE t.tgrelid = to_regclass('hydra_resource_reserved.recoverable_grants')
            AND t.tgname = 'guard_activation_barrier'
            AND NOT t.tgisinternal) THEN 'missing_trigger'
      ELSE 'disabled_trigger'
    END"
  match status with
  | "complete" => return true
  | "absent" => return false
  | "missing_table" =>
    throw (IO.userError "[known_refusal] incomplete workerActivationBarrier schema: missing warm_worker_activations table; provision a fresh fleet")
  | "missing_trigger" =>
    throw (IO.userError "[known_refusal] incomplete workerActivationBarrier schema: missing guard_activation_barrier trigger on recoverable_grants; provision a fresh fleet")
  | _ =>
    throw (IO.userError "[known_refusal] incomplete workerActivationBarrier schema: guard_activation_barrier trigger on recoverable_grants is disabled; provision a fresh fleet")

/-- Check whether this managed warm fleet was provisioned with the fenced
worker activation barrier (`hydra_resource_reserved.warm_worker_activations`). -/
public def hasActivationBarrier (tx : Transaction) : IO Bool :=
  hasActivationBarrierRo tx.toReadOnly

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

/-- Observe the admitted instance without acquiring a scaler epoch.
An observation cannot authorize Start. The worker must claim under its
own identity in the protected transaction. -/
public def admitted (tx : Transaction) (c : Config) (claimant : UInt64) :
    IO (Option Agent.WorkerInstance) := do
  checkClaimant c claimant "worker outside managed fleet"
  readInstance tx (← bind c .managedWarm) claimant

-- Both protected host profiles need the intake owner. Recheck after the
-- pool lock on every transaction, including the epoch comparison itself.
private def plain := "to_regclass('hydra_resource_reserved.warm_intake') IS NULL
    AND to_regclass('hydra_resource_reserved.warm_lease') IS NULL"

private def openScaler (tx : Transaction) (c : Config) : IO Scaler := do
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
  (·.ledger) <$> openScaler tx c

/-- Read one ordered snapshot of the configured plain fleet without
advancing the epoch or taking a writer lock. -/
public def inspect (tx : Transaction) (c : Config) : IO (Array Observation) := do
  let b ← bind c .managedWarm
  let ordered := String.intercalate "," (c.claimants.toList.map toString)
  let result ← tx s!"SELECT w.claimant::text || ':' || f.epoch::text || ':' || {demandColumns}
    FROM hydra_resource_reserved.pool p
    JOIN hydra_resource_reserved.warm_fleet f USING (singleton, lineage, binding)
    CROSS JOIN unnest(ARRAY[{ordered}]::numeric[]) WITH ORDINALITY AS requested(claimant, position)
    JOIN hydra_resource_reserved.warm_workers w USING (claimant)
    WHERE {b.poolMatch} AND {fleetMatch b.toFleet} AND {plain} ORDER BY requested.position" true
  let invalid := IO.userError "missing or inconsistent plain PostgreSQL warm fleet"
  let rows := result.splitOn "\n"
  unless rows.length == c.claimants.size do throw invalid
  let mut snapshot := #[]
  for row in rows, claimant in c.claimants do
    let who :: epochText :: columns := row.splitOn ":" | throw invalid
    let epoch ← Sql.parseNatIO "missing or inconsistent plain PostgreSQL warm fleet" epochText
    unless who == toString claimant do throw invalid
    snapshot := snapshot.push (claimant, epoch, ← decode (String.intercalate ":" columns))
  return snapshot

/-- The caller supplies the original protected writer and fixed binding
for both read-only inspection and plain-fleet enrollment. -/
public def storage (tx : Transaction) (c : Config) : Storage :=
  ⟨openScaler tx c, inspect tx c⟩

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
  let answer ← execute s!"{lockGeneration .named key} {lockSlot .named key d}
    DO $claim_act_fence$
    DECLARE
      act_ok boolean := true;
    BEGIN
      IF to_regclass('hydra_resource_reserved.warm_worker_activations') IS NOT NULL THEN
        EXECUTE 'SELECT EXISTS (
          SELECT 1 FROM hydra_resource_reserved.warm_worker_activations a
          JOIN hydra_resource_reserved.warm_workers w USING (claimant)
          WHERE a.claimant = $1 AND a.activated
            AND w.instance IS NOT NULL AND a.activated_instance = w.instance
            AND w.instance = $2)'
          INTO act_ok USING {d.claimant}::numeric, {instanceId};
      END IF;
      PERFORM set_config('hydra.claim_act_ok', CASE WHEN act_ok THEN '1' ELSE '0' END, true);
    END $claim_act_fence$;
    WITH fresh AS (
      INSERT INTO hydra_resource_reserved.launches (request_id, generation, assignment, state, boundary, occurrence, instance)
      SELECT g.request_id, g.generation, g.assignment, 'claimed', {boundary}, {occurrence}, w.instance
      FROM hydra_resource_reserved.recoverable_grants g {heldSlot .named}
      JOIN hydra_resource_reserved.recoverable_requests r
        ON (r.request_id, r.generation, r.winning_operation) = (g.request_id, g.generation, g.operation)
      JOIN hydra_resource_reserved.warm_workers w ON w.claimant = g.claimant
      WHERE {exact} AND r.state = 'pending' AND w.instance = {instanceId}
        AND current_setting('hydra.claim_act_ok', true) = '1'
      ON CONFLICT (request_id, generation, assignment) DO NOTHING RETURNING instance)
    SELECT COALESCE((SELECT encode(instance, 'hex') FROM fresh), ({permission .named exact}))" false
  let answer : Admission ← match answer with
    | "claimed" => pure .spent
    | "unknown" | "unrecorded" | "retired-unused" | "retired-claimed" => pure .refused
    | uid => pure (.inserted (← (decodeInstance uid).bind fun
        | some i => pure i | none => throw (IO.userError "missing insertion identity")))
  return answer.decideClaim actor

private def requireSupervisor (claimant : UInt64) (actor : WorkerInstance) : String :=
  s!"DO $supervisor$ BEGIN
      PERFORM 1 FROM hydra_resource_reserved.warm_workers WHERE claimant = {claimant} AND instance = {bytes actor.text} FOR UPDATE;
      IF NOT FOUND THEN RAISE EXCEPTION 'managed supervisor instance is not admitted'; END IF;
    END $supervisor$;"

-- Lock the pool before locking the actor row, the same order as gate changes.
-- A stale snapshot may not authorize a write using the superseded row version.
private def openPools (tx : Transaction) (c : Config) (claimant : UInt64) :
    IO (Option WorkerInstance → Pool) := do
  checkClaimant c claimant "unconfigured worker listener"
  let limits ← ordered c.pool c.limits
  let b ← bind c .managedWarm
  let guard := guardFleet b none
  let guardRead := guardFleetRead b none
  let lockedExecute : Transaction := fun sql _ => tx (guard ++ sql) false
  let execute : Transaction := fun sql ro =>
    if ro then tx (guardRead ++ sql) true else tx (guard ++ sql) false
  let lineage : LedgerLineage := ⟨"hydra_resource_reserved", c.history, discard (execute "SELECT 1" true)⟩
  lineage.verify
  let hasBarrier ← hasActivationBarrierRo (Hydra.Sql.ReadOnlyTx.ofReader (execute · true))
  let checkRoute := fun (submitted : Agent.NamedAuthority.Route) (d : Contract) => do
    unless submitted == c.route claimant && d.claimant == claimant do
      throw (IO.userError "unexpected managed warm route")
  return fun actor =>
    let fence := actor.elim "" (requireSupervisor claimant)
    let supervised : Transaction := fun sql readOnly =>
      if readOnly then tx (guardRead ++ sql) true
      else tx (guard ++ fence ++ sql) false
    let pool : Launch.Pool := Launch.attachWith limits lineage supervised
    let store := pool.store
    let journal := pool.journal
    let managed := journal.managed.map fun methods =>
      {methods with claim := fun _ _ _ => pure .refused}
    {
      store := {store with grant := fun key op request => do
        checkClaimant c request.claimant "worker outside warm fleet"
        let extraEligibility :=
          if hasBarrier then
            s!"EXISTS (SELECT 1 FROM hydra_resource_reserved.warm_worker_activations a
              JOIN hydra_resource_reserved.warm_workers w USING (claimant)
              WHERE a.claimant = {request.claimant}::numeric AND a.activated
                AND w.instance IS NOT NULL AND a.activated_instance = w.instance)"
          else "true"
        ResourceReservedPostgres.grant supervised limits key op request extraEligibility}
      capacity := pool.capacity
      journal := {journal with managed}
      readInstance := fun key d id => do
        let exact ← exactGrant key d; let identity ← exactIdentity id
        decodeInstance (← execute s!"SELECT COALESCE((SELECT encode(l.instance, 'hex')
          FROM hydra_resource_reserved.recoverable_grants g JOIN hydra_resource_reserved.launches l
            USING (request_id, generation, assignment) WHERE {exact} AND {identity}), '-')" true)
      claimAt := fun submitted actor key d id => do checkRoute submitted d; acquire execute actor key d id
      readLaunchableAt := fun submitted actor key d id => do
        checkRoute submitted d
        let occurrence ← exactIdentity id; let instanceId := bytes actor.text
        let some observed ← readLaunchableIn .named lockedExecute key d s!"{occurrence} AND l.instance = {instanceId}
          AND EXISTS (SELECT 1 FROM hydra_resource_reserved.warm_workers w WHERE w.claimant = {claimant} AND w.instance = {instanceId})" | return none
        if exact : observed.identity = id then return some ⟨observed.identity, exact⟩
        throw (IO.userError "managed entry observation changed the execution occurrence")
    }

/-- Reopen the trusted controller ports without provisioning. Every effect
checks the retained native and wire histories, roster, deployment scope,
limits and pool mode. -/
public def reopen (tx : Transaction) (c : Config) (claimant : UInt64) : IO Pool :=
  return (← openPools tx c claimant) none

/-- An opened authority whose admission and worker ports use one protected writer. -/
public structure ScopedPool (route : Agent.NamedAuthority.Route) where
  private mk ::
  private pool : Pool
  private supervisorPool : WorkerInstance → Pool

/-- Check the retained native history and retain the configured worker route. -/
public def reopenScoped (tx : Transaction) (c : Config) (claimant : UInt64) :
    IO (ScopedPool (c.route claimant)) := do
  let pools ← openPools tx c claimant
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

/-- Lock the original pool, check its fleet and lock the admitted actor
before comparing the corresponding realization role. -/
public def registrationGuard (c : Config) (claimant : UInt64) (worker : WorkerInstance) : IO String := do
  checkClaimant c claimant "worker outside managed fleet"
  let b ← bind c .managedWarm
  return guardFleet b none ++ requireSupervisor claimant worker

private def refreshWith (mode : String) (tx : Transaction) (c : Config) (claimant : UInt64) (expected : Nat)
    (worker : WorkerInstance) (address : ExecutorDirectory.Address) : IO Bool := do
  let guard ← registrationGuard c claimant worker
  let guarded : Transaction := fun sql _ => tx (guard ++ mode ++ sql) false
  ExecutorDirectory.Postgres.refresh guarded ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
    claimant expected worker address

/-- Enroll or refresh one admitted worker on a fixed Service route. Supply
the protected READ COMMITTED writer, using the current owner's ordered
transaction where an epoch is required. Authenticate the endpoint and worker
independently. This neither opens intake nor grants launch permission. -/
public def refresh (tx : Transaction) (c : Config) (claimant : UInt64) (expected : Nat)
    (worker : WorkerInstance) (address : ExecutorDirectory.Address) : IO Bool :=
    refreshWith "" tx c claimant expected worker address

/-- Refuse independent directory publication on a controlled installation. -/
public def plainGuard : String := "
    DO $plain$ BEGIN
      IF to_regclass('hydra_resource_reserved.warm_intake') IS NOT NULL OR
          to_regclass('hydra_resource_reserved.warm_lease') IS NOT NULL THEN
        RAISE EXCEPTION 'managed refresh requires the intake owner';
      END IF;
    END $plain$;"

/-- Publish from an independent observer only on a fleet installed without
controlled intake. Check the installation under the same fleet lock as the actor
and role comparison. An intake owner must use its own ordered writer instead. -/
public def refreshPlain (tx : Transaction) (c : Config) (claimant : UInt64) (expected : Nat)
    (worker : WorkerInstance) (address : ExecutorDirectory.Address) : IO Bool :=
    refreshWith plainGuard tx c claimant expected worker address

private def needsAdvertisement (snapshot : ExecutorDirectory.Snapshot ExecutorDirectory.Address)
    (role : ExecutorDirectory.Role) (actor : WorkerInstance) (address : ExecutorDirectory.Address) : Bool :=
  snapshot.refreshableAt role address && (snapshot.lookup role).all (·.worker != actor)

/-- One independent observation of a fixed plain-fleet endpoint. Sample
the role before the challenge and recheck both revision and admitted
instance on the protected writer afterwards. Do not retain a failed
comparison or attempt to reactivate a disabled role. -/
public def advertise (tx : Transaction) (c : Config) (claimant : UInt64)
    (address : ExecutorDirectory.Address) (check : WorkerInstance → IO Bool) :
    IO (Option WorkerInstance) := do
  let directory ← ExecutorDirectory.Postgres.openWith tx ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
  let snapshot ← directory.read
  let role := ExecutorDirectory.Role.realization claimant
  let some actor ← admitted tx c claimant | return none
  unless needsAdvertisement snapshot role actor address do return none
  unless ← check actor do throw (IO.userError "unconfirmed managed worker instance")
  unless ← refreshPlain tx c claimant (snapshot.revision role) actor address do
    throw (IO.userError "managed directory comparison failed")
  return some actor

namespace Election

-- A plain scaler, including a binary predating this mode, advances only
-- the epoch. Reject that write instead of letting it preempt the winner.
private def install := "
  CREATE FUNCTION hydra_resource_reserved.require_election() RETURNS trigger LANGUAGE plpgsql AS $guard$
  BEGIN
    IF NEW.epoch <> OLD.epoch + 1 OR NEW.pulse <> OLD.pulse + 1 THEN RAISE EXCEPTION 'expected a managed scaler election'; END IF;
    RETURN NEW;
  END $guard$;
  CREATE TRIGGER elected_epoch BEFORE UPDATE OF epoch ON hydra_resource_reserved.warm_fleet
    FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.require_election();
  CREATE TABLE hydra_resource_reserved.warm_worker_admissions (
    claimant numeric(20,0) PRIMARY KEY);
  CREATE FUNCTION hydra_resource_reserved.record_warm_worker_admission() RETURNS trigger LANGUAGE plpgsql AS $adm$
  BEGIN
    IF NEW.instance IS NOT NULL THEN
      INSERT INTO hydra_resource_reserved.warm_worker_admissions (claimant)
        VALUES (NEW.claimant) ON CONFLICT (claimant) DO NOTHING;
    END IF;
    RETURN NEW;
  END $adm$;
  CREATE TRIGGER track_warm_worker_admission AFTER INSERT OR UPDATE OF instance ON hydra_resource_reserved.warm_workers
    FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.record_warm_worker_admission();
  UPDATE hydra_resource_reserved.warm_fleet SET elected = true;"

/-- DDL installing the fenced worker activation barrier table, initial rows,
and invalidation trigger on a fresh managed warm fleet. -/
public def activationBarrierDdl : String := "
  CREATE TABLE hydra_resource_reserved.warm_worker_activations (
    claimant numeric(20,0) PRIMARY KEY REFERENCES hydra_resource_reserved.warm_workers (claimant),
    opening_seq bigint NOT NULL DEFAULT 0 CHECK (opening_seq >= 0),
    activation_token text,
    activated boolean NOT NULL DEFAULT false,
    activated_instance bytea,
    activated_generation bigint,
    activated_revision bigint,
    activated_host text,
    activated_port integer,
    CHECK (NOT activated OR (activation_token IS NOT NULL AND activated_instance IS NOT NULL)));
  INSERT INTO hydra_resource_reserved.warm_worker_activations (claimant)
    SELECT claimant FROM hydra_resource_reserved.warm_workers;
  CREATE FUNCTION hydra_resource_reserved.track_warm_worker_activation_barrier() RETURNS trigger LANGUAGE plpgsql AS $act$
  BEGIN
    IF NEW.instance IS NULL THEN
      UPDATE hydra_resource_reserved.warm_worker_activations
        SET activation_token = NULL, activated = false, activated_instance = NULL,
            activated_generation = NULL, activated_revision = NULL,
            activated_host = NULL, activated_port = NULL
        WHERE claimant = NEW.claimant;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'missing warm worker activation row for claimant %', NEW.claimant;
      END IF;
    ELSIF OLD.instance IS DISTINCT FROM NEW.instance THEN
      UPDATE hydra_resource_reserved.warm_worker_activations
        SET opening_seq = opening_seq + 1,
            activation_token = 'act-' || NEW.claimant::text || '-' || (opening_seq + 1)::text || '-' ||
              encode(sha256(NEW.instance || ':'::bytea || convert_to((opening_seq + 1)::text, 'UTF8')), 'hex'),
            activated = false, activated_instance = NULL,
            activated_generation = NULL, activated_revision = NULL,
            activated_host = NULL, activated_port = NULL
        WHERE claimant = NEW.claimant;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'missing warm worker activation row for claimant %', NEW.claimant;
      END IF;
    END IF;
    RETURN NEW;
  END $act$;
  CREATE TRIGGER track_warm_worker_activation_barrier BEFORE UPDATE OF instance ON hydra_resource_reserved.warm_workers
    FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.track_warm_worker_activation_barrier();
  CREATE FUNCTION hydra_resource_reserved.seed_warm_worker_activation_barrier() RETURNS trigger LANGUAGE plpgsql AS $act_seed$
  BEGIN
    INSERT INTO hydra_resource_reserved.warm_worker_activations (claimant)
      VALUES (NEW.claimant) ON CONFLICT (claimant) DO NOTHING;
    RETURN NEW;
  END $act_seed$;
  CREATE TRIGGER seed_warm_worker_activation_barrier AFTER INSERT ON hydra_resource_reserved.warm_workers
    FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.seed_warm_worker_activation_barrier();
  CREATE FUNCTION hydra_resource_reserved.guard_activation_barrier() RETURNS trigger LANGUAGE plpgsql AS $act_grant$
  BEGIN
    IF NEW.assignment IS NOT NULL AND NOT EXISTS (
      SELECT 1 FROM hydra_resource_reserved.warm_worker_activations a
      JOIN hydra_resource_reserved.warm_workers w USING (claimant)
      WHERE a.claimant = NEW.claimant AND a.activated
        AND w.instance IS NOT NULL AND a.activated_instance = w.instance) THEN
      " ++ Hydra.Sql.Postgres.raiseAppCode .activationBarrierRefused "hydra_activation_barrier_refused" ++ "
    END IF;
    RETURN NEW;
  END $act_grant$;
  CREATE TRIGGER guard_activation_barrier BEFORE INSERT ON hydra_resource_reserved.recoverable_grants
    FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.guard_activation_barrier();"

/-- Install only on a fresh managed namespace, optionally enabling the fenced
worker activation barrier. -/
public def provisionWith (tx : Transaction) (c : Config) (activationBarrier : Bool := false) : IO Config :=
  Managed.provisionWith tx c (if activationBarrier then install ++ activationBarrierDdl else install)

/-- Install only on a fresh managed namespace. No in-place adoption
of an existing scaler, controlled intake or leased host. -/
public def provision (tx : Transaction) (c : Config) : IO Config :=
  provisionWith tx c false

private def pause (ms : Nat) : IO Unit := do
  let completed ← Hydra.Time.sleepCancelable ms 100
    (onClockRegression := some fun _ _ => throw (IO.userError "scaler election clock regressed"))
  unless completed do
    throw (IO.userError "scaler election cancelled")

private def owner (tx : Transaction) (c : Config) (b : Binding) (epoch pulse : Nat) : IO Scaler := do
  let pending ← IO.mkRef (c.claimants, pulse)
  let guard := guardFleet b (some epoch)
  let completed := fun (who : UInt64) => do
    let (waiting, previous) ← pending.get
    let rest := waiting.erase who
    if !rest.isEmpty then pending.set (rest, previous) else
      let result ← tx s!"{guard} UPDATE hydra_resource_reserved.warm_fleet SET pulse = pulse + 1 WHERE pulse = {previous} AND elected RETURNING pulse" false
      unless result == toString (previous + 1) do throw (IO.userError "unconfirmed scaler progress")
      pending.set (c.claimants, previous + 1)
  let scaler ← scalerAt tx c b epoch activationGuard (some completed)
  return { scaler with checkUsable := do
    scaler.checkUsable
    unless (← tx (guard ++ "SELECT 1 FROM hydra_resource_reserved.warm_fleet WHERE elected") false) == "1" do throw (IO.userError "unconfirmed scaler ownership") }

/-- Observe a fresh pair, wait locally and try to replace just that pair.
A competing election or one completed roster invalidates this attempt.
On any error discard the sample. A lost reply never supplies a handle. -/
public def acquire (tx : Transaction) (c : Config) (quietMs : Nat) : IO (Option Scaler) := do
  unless quietMs > 0 do throw (IO.userError "expected a positive quiet interval")
  let b ← bind c .managedWarm
  let guard := guardFleet b none
  let electedGuard := guard ++ s!"
    DO $elected$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM hydra_resource_reserved.warm_fleet WHERE {plain} AND elected) THEN
        RAISE EXCEPTION 'warm fleet lacks scaler election pulse trigger';
      END IF;
    END $elected$;"
  let sample ← tx s!"{electedGuard} SELECT epoch::text || ':' || pulse::text FROM hydra_resource_reserved.warm_fleet WHERE {plain} AND elected" false
  let [e, p] := sample.splitOn ":" | throw (IO.userError "missing scaler observation")
  let epoch ← Sql.parseNatIO "invalid scaler epoch" e
  let pulse ← Sql.parseNatIO "invalid scaler progress" p
  pause quietMs
  let result ← tx s!"{guard} WITH won AS (
      UPDATE hydra_resource_reserved.warm_fleet SET epoch = epoch + 1, pulse = pulse + 1
        WHERE epoch = {epoch} AND pulse = {pulse} AND {plain} AND elected RETURNING epoch)
    SELECT COALESCE((SELECT epoch::text FROM won), 'changed')" false
  if result == "changed" then return none
  unless result == toString (epoch + 1) do throw (IO.userError "unconfirmed scaler election")
  return some (← owner tx c b (epoch + 1) (pulse + 1))

end Election

section Worker

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority (Route)
open Hydra.Agent.ExecutionAuthority (ManagedExecution openManagedWorkerAt)
open Hydra.Agent.Recovery (ManagedJournal)

private abbrev Decision := Evidenced.Decision ByteArray

/-- The exact worker and its completion read on the same protected route. -/
public structure Supervisor (route : Route) (Output : Type) where
  private mk ::
  /-- The worker's live bindings, actions and physical settlement. -/
  worker : Agent.ExecutionAuthority.Worker UInt64 UInt64 String Output (Evidenced.Decision ByteArray)
  /-- Read the retained completion from the opened writer. Interpret evidence
  only against the original dispatch. -/
  read : Key → IO (Evidenced.Observation ByteArray)
  /-- Recheck the protected PostgreSQL authority behind the wire route. -/
  verify : IO Unit

private def requireClaimant (route : Route) (dispatch : GrantRecovery.Dispatch UInt64 UInt64 String) : IO Unit :=
  unless dispatch.claimant = route.claimant do
    throw (IO.userError "managed supervisor received another claimant")

private def executionFor (route : Route) (pool : Pool) (managed : ManagedJournal UInt64 UInt64 String)
    (handle : DispatchHandle) : Execution UInt64 UInt64 String Decision where
  dispatch key := do
    requireClaimant route handle.dispatch
    unless key = handle.key do throw (IO.userError "unexpected managed dispatch key")
    let live ← pool.store.dispatch key
    return live.filter (· == handle.dispatch)
  resolve key claimant assignment decision := do
    requireClaimant route handle.dispatch
    unless key = handle.key && claimant == route.claimant && assignment == handle.dispatch.assignment do
      throw (IO.userError "unexpected managed completion coordinates")
    unless (← managed.read key handle.dispatch).isSome do
      throw (IO.userError "missing managed claim for completion")
    pool.store.resolve key claimant assignment decision

/-- Bind fresh Start to the admitted instance and use the existing exact
managed worker for completion and retirement. The boundary must execute as
this instance at the opened route and observe whole-attempt closure. -/
public def ScopedPool.openWorker {route : Route} {Output : Type} (opened : ScopedPool route)
    (actor : WorkerInstance) (boundary : ManagedExecution UInt64 UInt64 String Output) :
    IO (Supervisor route Output) := do
  let pool := opened.supervisorPool actor
  let some native := pool.store.lineage | throw (IO.userError "missing managed PostgreSQL history")
  let some original := pool.journal.managed | throw (IO.userError "missing managed launch journal")
  let lineage := { native with identity := route.history }
  let managed : ManagedJournal UInt64 UInt64 String := {
    read := fun key dispatch => do requireClaimant route dispatch; original.read key dispatch
    claim := fun key dispatch occurrence => do
      if assigned : dispatch.claimant = route.claimant then
        opened.admission.claim actor ⟨⟨key, dispatch⟩, assigned⟩ occurrence
      else return .refused
    recordQuiet := fun key dispatch quiet => do requireClaimant route dispatch; original.recordQuiet key dispatch quiet
    unsettled := fun scope scan => do
      let rows ← original.unsettled scope scan
      unless rows.all (·.dispatch.claimant == route.claimant) do throw (IO.userError "execution boundary shared by multiple claimants")
      return rows
    retireUnsettled := fun key dispatch occurrence => do requireClaimant route dispatch; original.retireUnsettled key dispatch occurrence
  }
  let journal : Agent.Recovery.Journal UInt64 UInt64 String := {
    read := fun key dispatch => do requireClaimant route dispatch; pool.journal.read key dispatch
    claim := fun _ _ => pure .refused
    retire := fun key dispatch => do requireClaimant route dispatch; pool.journal.retire key dispatch
    managed := some managed, lineage := some lineage
  }
  let release := fun (handle : DispatchHandle) => do
    match ← journal.read handle.key handle.dispatch with
    | .retiredClaimed | .retiredUnused => pool.store.release handle.key handle.dispatch.assignment
    | _ => throw (IO.userError "managed launch has not retired")
  let worker ← openManagedWorkerAt (some lineage) (executionFor route pool managed) release journal boundary
  return ⟨worker, pool.store.read, native.verify⟩

end Worker

end Hydra.Controller.WarmPool.Postgres.Managed
