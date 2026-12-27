module

public import HydraAdmission.AdmissionLoop
public import HydraAdmission.AdmissionReport
public import HydraCompletionPostgres.Evidence
public import HydraCompletionPostgres.ResourceReserved
public import HydraDirectoryPostgres.ExecutorDirectory
public import HydraElasticity.WarmPool
public import HydraElasticityPostgres.Managed
public import HydraElasticitySchedulerPostgres.GroupFleet.Config
public import HydraFoundation.Distinct
public import HydraFoundation.Hex
public import HydraNixExecution.LaunchScope
public import HydraNixExecution.NativeResult
public import HydraPlacementRpc.Grpc
public import HydraPlacementRpc.Grpc.Upload.Client
public import HydraPlacementRpc.RemotePlanner
public import HydraQueue.Directory.ExecutorDirectory
public import HydraQueueNix.NamedPlacement.Offer
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgres.NamedRealizationConsumer
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraQueuePostgres.RegistrationAdmission
public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
public import HydraSqlPostgres.Service
public import HydraWorkerRpc.Grpc.RouteCheck
public import HydraWorkerRpc.WorkerDispatch.Grpc
public import Std.Data.HashMap.Basic

/-! Runtime passes for PostgreSQL-backed reconciliation, realization dispatch,
warm route advertisement, grouped managed fleets, and unused-grant replanning. -/

@[expose] public section

namespace Hydra.Controller.SchedulerPostgresHost

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Lean (FromJson Json fromJson?)

-- The trusted producer supplies a worker observation and the revision it
-- compared. The listener confirms the wire route only. Keep the supplied
-- instance through the final locked comparison even if the gate changes.
def refreshWarm (psql : System.FilePath) (json : Json) (revision actor : String) : IO Unit := do
  let (c, controlled) ← IO.ofExcept <| Hydra.Config.decodeObj json fun fields =>
    Prod.mk <$>
      Hydra.Config.Validate.ofExcept (fromJson? (α := WarmConfig) json) <*>
      Hydra.Config.fieldD fields "controlledIntake" false
  c.validate
  if c.controllerTerm.isSome || controlled then
    throw (IO.userError "managed refresh requires the intake owner")
  let some expected := revision.toNat? | throw (IO.userError "invalid directory revision")
  unless toString expected == revision do throw (IO.userError "invalid directory revision")
  let worker ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse actor)
  let r := c.route
  let fleet : WarmPool.Postgres.Config :=
    ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩
  let tx := (c.postgres.connection psql).transaction
  unless (← WarmPool.Postgres.Managed.admitted tx fleet r.claimant) == some worker do
    throw (IO.userError "managed worker is not admitted")
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩
  unless ← Hydra.Agent.Grpc.RouteCheck.client endpoint (fleet.route r.claimant) do
    throw (IO.userError "unconfirmed managed worker route")
  unless ← WarmPool.Postgres.Managed.refreshPlain tx fleet r.claimant expected worker ⟨r.host, r.port⟩ do
    throw (IO.userError "managed directory comparison failed")

-- A failed offer does not release the duty to visit existing holds.
-- Returning an error never implies that neither pass made progress.
def runBoth (admit : IO Unit) (visit : Bool → IO Unit) : IO Unit := do
  match ← admit.toBaseIO with
  | .ok () => visit false
  | .error cause =>
    match ← (visit true).toBaseIO with
    | .ok () => throw cause
    | .error other => throw (IO.userError s!"admission: {cause}\nheld visit: {other}")

def runWarm (c : WarmConfig) (psql nixStore : System.FilePath)
    (admission : Option AdmissionConfig) : IO Unit := do
  c.validate
  -- Check the configured route here. The worker checks the derivation system at launch.
  let launch : Hydra.Agent.LaunchScope.Scope :=
    ⟨c.profile, ⟨nixStore, "local"⟩, ⟨nixStore, "local"⟩, "/nix/store", #[]⟩
  let r := c.route
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩
  let fleet : WarmPool.Postgres.Config :=
    ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩
  let tx := (c.postgres.connection psql).transaction
  let managed ← WarmPool.Postgres.Managed.reopen tx fleet r.claimant
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let address : ExecutorDirectory.Address := ⟨r.host, r.port⟩
  -- The gate and directory are independent observations. The worker
  -- decides Start against the protected activation in its own transaction.
  let available : IO (LiveAdmission.Routes UInt64 UInt64 String) := do
    let some actor ← WarmPool.Postgres.Managed.admitted tx fleet r.claimant
      | throw (IO.userError "managed warm gate is closed")
    return (← directory.read).routes id fun role entry =>
      decide (role = .realization r.claimant ∧ entry.route = address ∧ entry.worker = actor)
  let state := do
    let gate ← WarmPool.Postgres.Managed.admitted tx fleet r.claimant
    return routeState id r gate (← directory.read)
  let owner : ManagedWarm.Owner := {
    writer := tx, pool := fleet.pool, limits := fleet.limits, store := managed.store
    claimant := r.claimant, scope := fleet.scope
    supports work := decide (Hydra.Agent.LaunchScope.acceptsRoute launch work)
    verify row := do
      unless (← available) row.call do
        throw (IO.userError "unconfirmed managed warm directory route")
    challenge := Hydra.Agent.Grpc.RouteCheck.client endpoint (fleet.route r.claimant)
    transport := WorkerDispatch.ScopedTransport.viaGrpc (WorkerDispatch.ScopedTransport.endpointCall endpoint)
    accept handle bytes := (Hydra.Agent.NativeResult.read handle bytes .named).isSome
  }
  let some config := admission | do
    let (active, completed) ← ManagedWarm.runOnce owner c.realizationBatch
    IO.println s!"managed warm realization visits: {active} active, {completed} evidenced"
    return
  let some pin := managed.store.lineage | throw (IO.userError "missing managed warm history")
  -- Refuse a missing or crossed held observer before admitting new work.
  discard <| DurableQueue.HeldRound.Postgres.Cursor.openSource tx
    ⟨ManagedWarm.role r.claimant, pin, fleet.pool, fleet.limits, .managedWarm⟩ c.realizationBatch
  let source := (config.registry.connection psql).transaction
  let roster : DurableQueue.PostgresAdmission.Identity.Config :=
    ⟨pin, ⟨config.evaluationOrigin, config.realizationOrigin⟩, fleet.pool, fleet.limits, #[],
      config.eligibility.bind (·.policy), none⟩
  let target : DurableQueue.PostgresAdmission.ManagedWarm.Target := {
    worker := config.worker, claimant := owner.claimant, supports := owner.supports, available
    attach guarded := do
      if let some t := c.controllerTerm then
        return ← WarmPool.Postgres.Managed.Intake.Lease.attach guarded fleet t
      if config.mode == .controlled then
        return ← WarmPool.Postgres.Managed.Intake.attach guarded fleet r.claimant
      let pool ← WarmPool.Postgres.Managed.reopen guarded fleet r.claimant
      return (pool.store, pool.capacity) }
  -- Only admission sees dormant routes. The visitor below always uses
  -- the original live port, including its per-command recheck.
  let offers := if config.mode == .cold then
      {target with available := do
        let enabled := (← state) != .disabled
        return fun call => enabled && ExecutorDirectory.Role.ofCall call == some (.realization r.claimant)}
    else target
  let admit : IO Unit := do
    let .stopped ← DurableQueue.PostgresAdmission.ManagedWarm.runOnce source tx roster offers
        config.admissionBatch "managed-warm" config.planner (fun events => do
          for event in events do
            if let some cause := event.unavailable then throw cause) config.eligibility
      | throw (IO.userError "interrupted managed warm admission")
    pure ()
  runBoth admit fun failed => do
    if config.mode == .cold then
      unless (← state) == .serving do return
    if failed then
      -- Admission might have failed before validating the protected
      -- source or attaching the configured controller. Require both.
      let scope := DurableQueue.PostgresAdmission.Identity.scope source tx roster .managedWarm
      scope.binding.verify
      let ledger := DurableQueue.PostgresAdmission.Identity.ledger tx scope
      discard <| target.attach (DurableQueue.PostgresAdmission.Enrollment.ledger ledger scope)
    -- A later pass can find a grant made by a different scheduler. Recheck
    -- the original placement and current route before opening the client
    -- and again before each command. The standalone visitor has no registry.
    let port := target.port source tx roster config.admissionBatch
    ManagedWarm.runPage {owner with verify := fun row => do
      unless ← port.check row.call do
        throw (IO.userError "unconfirmed managed warm placement or route")} c.realizationBatch

def HostConfig.controls (c : HostConfig) (psql nixStore : System.FilePath)
    (owner : WarmPool.Postgres.Managed.Intake.Owner)
    (directory : ExecutorDirectory.Provider ExecutorDirectory.Address) : WarmPool.Host.Owner :=
  let r := c.route
  let who := r.claimant
  { who, ledger := owner.ledger, read := owner.read who, publish := owner.publish who,
    id := c.directoryId, directory, address := ⟨r.host, r.port⟩
    ready := fun live => WarmPool.Systemd.serving c.actuator live c.ss r.port do
      let check := fun host => Hydra.Agent.Grpc.RouteCheck.client
        ⟨host, r.port.toUInt16, r.timeoutMs.getD 5000⟩ (c.fleet.route who)
      if !(← check "127.0.0.1") then return false
      if r.host == "127.0.0.1" then return true
      check r.host
    visit := runWarm c.toWarmConfig psql nixStore none }

-- Translate only at the actuator and command boundary. The two pending
-- replies and the two stopped replies have distinct manager behavior.
def hostReply : WarmPool.Host.Decision → Option Bool × String
  | .pending => (none, "pending")
  | .start => (some true, "pending")
  | .running => (none, "running")
  | .absent => (none, "stopped")
  | .stop => (some false, "stopped")

open WarmPool.Postgres.Managed.Intake in
def HostConfig.acquire (c : HostConfig) (psql : System.FilePath) :=
  let tx := (c.postgres.connection psql).transaction
  match c.controllerTerm with
  | none => WarmPool.Postgres.Managed.Intake.acquire tx c.fleet
  | some t => Lease.acquire tx c.fleet t

-- Only a separately authorized operator may install the handoff intent
-- and run these commands. Retain it until the exact positive receipt.
open WarmPool.Postgres.Managed.Intake in
def handoff (c : HostConfig) (psql : System.FilePath)
    (expected holder : String) (confirm : Bool) : IO String :=
  WarmPool.Systemd.turn c.actuator expected fun _ => do
    let some t := c.controllerTerm | throw (IO.userError "missing managed holder assignment")
    let intent ← IO.ofExcept (Json.parse (← c.intent))
    let (prior, target) ← IO.ofExcept <| Hydra.Config.decodeObj intent fun fields =>
      Prod.mk <$>
        Hydra.Config.field (α := Lease.Term) fields "fromTerm" <*>
        Hydra.Config.field (α := String) fields "toHolder"
    unless prior == t && target == holder do throw (IO.userError "different managed handoff intent")
    let tx := (c.postgres.connection psql).transaction
    if !confirm then discard <| Lease.transfer tx c.fleet t holder
    unless ← Lease.confirmed tx c.fleet t holder do throw (IO.userError "unconfirmed managed handoff")
    return (none, (Lean.toJson (t.next holder)).compress)

-- Each invocation consumes the preceding host observation. Do not put
-- directory reads or writer enrollment before the protected comparison.
def hostTurn (c : HostConfig) (psql nixStore : System.FilePath) (expected : String) :
    IO String :=
  WarmPool.Systemd.turn c.actuator expected fun observed => do
    let desired ← c.desired
    let owner ← c.acquire psql
    let directory ← ExecutorDirectory.Postgres.openWith owner.ordered c.directoryId
    return hostReply (← WarmPool.Host.decide (c.controls psql nixStore owner directory) desired observed.value.actor)

end Hydra.Controller.SchedulerPostgresHost

namespace Hydra.Controller.SchedulerPostgresHost.GroupFleet

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Hydra.Controller.SchedulerPostgresHost
open Lean (Json)

-- Observation transactions are READ ONLY even on the primary. Check the
-- selected server in the same session, including for an empty source page.
def reconcile (c : ReconcileConfig) (psql : System.FilePath) : IO Unit := do
  let source := (c.registry.connection psql).primaryTransaction
  let writer := (c.ledger.connection psql).primaryTransaction
  let store ← ResourceReservedPostgres.reopen writer c.pool c.resourceLimits c.ledgerHistory
  let some pin := store.authority.lineage | throw (IO.userError "missing named history")
  let roster : DurableQueue.PostgresAdmission.Identity.Config :=
    ⟨pin, ⟨c.evaluationOrigin, c.realizationOrigin⟩, c.pool, c.resourceLimits, c.evaluationScopes, none, none⟩
  let report ← AdmissionReport.Session.open c.ledgerHistory c.pool .inline
  let .stopped ← DurableQueue.PostgresAdmission.Identity.runOnce source writer roster
      c.admissionBatch "ordinary" (fun snapshot => pure snapshot.plan) (fun events => do
        report.finish 0 events
        for event in events do
          if let some cause := event.unavailable then throw cause)
    | throw (IO.userError "interrupted ordinary admission")

def run (c : Config) (psql nix nixStore : System.FilePath) : IO Unit := do
  let endpoint ← IO.ofExcept c.endpoint
  let source := (c.registry.connection psql).transaction
  let writer := (c.ledger.connection psql).transaction
  let ordinary ← ResourceReservedPostgres.reopen writer c.pool c.resourceLimits c.ledgerHistory
  let some pin := ordinary.authority.lineage | throw (IO.userError "missing named history")
  let authority := Hydra.Agent.RecoveryPostgres.LaunchAuthority.fixedService (c.workerLedger.connection psql)
  let pool ← Postgres.Evidence.reopenManagedPool authority c.workerPool c.workerSlots.toUInt64 c.workerHistory
  let round : Round :=
    ⟨source, writer, ⟨pin, ⟨c.evaluationOrigin, c.realizationOrigin⟩, c.pool, c.resourceLimits,
      c.evaluationScopes, none, none⟩, ⟨c.workerHistory, c.token, c.worker, c.route.claimant⟩, pool,
      c.policy nix nixStore, WorkerDispatch.ScopedTransport.viaGrpc
        (WorkerDispatch.ScopedTransport.endpointCall endpoint)⟩
  round.runOnce c.realizationBatch

def advertiseRoute (tx : Hydra.Sql.Postgres.Transaction) (fleet : WarmPool.Postgres.Config) (r : Route) :
    IO (Option Hydra.Agent.WorkerInstance) :=
  WarmPool.Postgres.Managed.advertise tx fleet r.claimant ⟨r.host, r.port⟩
    (Hydra.Agent.Grpc.RouteCheck.clientInstance (routeEndpoint r) (fleet.route r.claimant))

def parseGroupRouteStatusRow (r : Route)
    (fleetOk pinOk gateHex revText workerHex hostHex portText drainText : String)
    (activationAllowed : String := "1") :
    IO (RouteState × Option Hydra.Agent.WorkerInstance) := do
  unless fleetOk == "1" do
    throw (IO.userError "missing, changed or superseded warm fleet")
  unless pinOk == "1" do
    throw (IO.userError "Wrong executor directory history or activation")
  unless activationAllowed == "1" || activationAllowed == "0" do
    throw (IO.userError "invalid warm worker activation status")
  let gate ← if gateHex == "-" then pure none else do
    let text ← decodeHexTextIO "invalid warm worker identity" gateHex
    pure (some (← IO.ofExcept (Hydra.Agent.WorkerInstance.parse text)))
  let some revision := revText.toNat? | throw (IO.userError "invalid executor directory revision")
  let some port := portText.toNat? | throw (IO.userError "invalid executor directory port")
  if workerHex.isEmpty then
    unless port == 0 && hostHex.isEmpty && drainText == "0" do
      throw (IO.userError "invalid executor directory row")
    let state := if activationAllowed != "1" then RouteState.disabled
      else if gate.isNone && revision == 0 then RouteState.dormant else RouteState.disabled
    return (state, gate)
  let worker ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse (← decodeHexTextIO "invalid executor directory worker" workerHex))
  let host ← decodeHexTextIO "invalid executor directory host" hostHex
  unless revision > 0 && !host.trimAscii.isEmpty && 0 < port && port < UInt16.size &&
      (drainText == "1" || drainText == "0") do
    throw (IO.userError "invalid executor directory row")
  if drainText == "1" || host != r.host || port != r.port || activationAllowed != "1" then
    return (.disabled, gate)
  match gate with
  | none => return (.dormant, none)
  | some actor =>
    if worker == actor then return (.serving, some actor)
    else return (.disabled, some actor)

/-- Read the warm-gate and executor-directory status for all supplied routes in
one read-only PostgreSQL query using a capability-typed `ReadOnlyTx`. -/
def queryGroupRouteStatusesRo (tx : Hydra.Sql.ReadOnlyTx) (fleet : WarmPool.Postgres.Config)
    (routes : Array Route) : IO (Std.HashMap UInt64 (RouteState × Option Hydra.Agent.WorkerInstance)) := do
  if routes.isEmpty then return {}
  let b ← WarmPool.Postgres.bind fleet .managedWarm
  let pinPred ← IO.ofExcept
    (ExecutorDirectory.Postgres.pinMatchSql ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩)
  for r in routes do
    unless fleet.claimants.contains r.claimant do
      throw (IO.userError "worker outside managed fleet")
  let wanted := String.intercalate "," (routes.toList.map (fun r => toString r.claimant))
  let hasBarrier ← WarmPool.Postgres.Managed.hasActivationBarrierRo tx
  let actExpr :=
    if hasBarrier then
      "CASE WHEN EXISTS (SELECT 1 FROM hydra_resource_reserved.warm_worker_activations a WHERE a.claimant = w.claimant AND a.activated AND a.activated_instance = w.instance) THEN '1' ELSE '0' END"
    else "'1'"
  let sql := s!"WITH checks AS (
      SELECT
        EXISTS (
          SELECT 1 FROM hydra_resource_reserved.pool p
          JOIN hydra_resource_reserved.warm_fleet f USING (singleton, lineage, binding)
          WHERE {b.poolMatch} AND {WarmPool.Postgres.fleetMatch b.toFleet}
        ) AS fleet_ok,
        EXISTS (
          SELECT 1 FROM hydra_executor_directory.pin
          WHERE {pinPred}
        ) AS pin_ok
    )
    SELECT concat_ws(':',
        w.claimant::text,
        CASE WHEN c.fleet_ok THEN '1' ELSE '0' END,
        CASE WHEN c.pin_ok THEN '1' ELSE '0' END,
        COALESCE(encode(w.instance, 'hex'), '-'),
        COALESCE(d.revision::text, '0'),
        COALESCE(encode(d.worker, 'hex'), ''),
        COALESCE(encode(d.host, 'hex'), ''),
        COALESCE(d.port::text, '0'),
        COALESCE(d.draining::int::text, '0'),
        {actExpr})
    FROM checks c
    CROSS JOIN hydra_resource_reserved.warm_workers w
    LEFT JOIN hydra_executor_directory.roles d
      ON d.claimant = w.claimant AND d.journal = ''::bytea
    WHERE w.claimant = ANY(ARRAY[{wanted}]::numeric[])
    ORDER BY w.claimant"
  let reply ← tx.query sql
  if reply.isEmpty then
    throw (IO.userError "missing or inconsistent managed route status")
  let routeByClaimant : Std.HashMap UInt64 Route :=
    routes.foldl (fun m r => m.insert r.claimant r) {}
  let mut result : Std.HashMap UInt64 (RouteState × Option Hydra.Agent.WorkerInstance) := {}
  for row in reply.splitOn "\n" do
    let [claimantText, fleetOk, pinOk, gateHex, revText, workerHex, hostHex, portText, drainText, actOk] :=
        row.splitOn ":"
      | throw (IO.userError "missing or inconsistent managed route status")
    let some claimantNat := claimantText.toNat?
      | throw (IO.userError "invalid managed route claimant")
    if h : claimantNat < UInt64.size then
      let claimant := UInt64.ofNatLT claimantNat h
      let some r := routeByClaimant[claimant]?
        | throw (IO.userError "unexpected managed route status row")
      let parsed ← parseGroupRouteStatusRow r fleetOk pinOk gateHex revText workerHex hostHex portText drainText actOk
      result := result.insert claimant parsed
    else
      throw (IO.userError "invalid managed route claimant")
  for r in routes do
    unless result.contains r.claimant do
      throw (IO.userError "missing or inconsistent managed route status")
  return result

/-- Read the warm-gate and executor-directory status for all supplied routes in
one read-only PostgreSQL query. -/
def queryGroupRouteStatuses (tx : Hydra.Sql.Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (routes : Array Route) : IO (Std.HashMap UInt64 (RouteState × Option Hydra.Agent.WorkerInstance)) :=
  queryGroupRouteStatusesRo tx.toReadOnly fleet routes

def queryGroupRouteStatus (tx : Hydra.Sql.Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (r : Route) : IO (RouteState × Option Hydra.Agent.WorkerInstance) := do
  let statuses ← queryGroupRouteStatuses tx fleet #[r]
  let some status := statuses[r.claimant]?
    | throw (IO.userError "missing or inconsistent managed route status")
  return status

def groupOwner (tx : Hydra.Sql.Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (sharedPool : WarmPool.Postgres.Managed.Pool)
    (nixStore : System.FilePath) (profile : String) (r : Route) : IO ManagedWarm.Owner := do
  let launch : Hydra.Agent.LaunchScope.Scope :=
    ⟨profile, ⟨nixStore, "local"⟩, ⟨nixStore, "local"⟩, "/nix/store", #[]⟩
  let endpoint := routeEndpoint r
  let route := fleet.route r.claimant
  let claimantPool ← WarmPool.Postgres.Managed.reopen tx fleet r.claimant
  let serving : IO (Option Hydra.Agent.WorkerInstance) := do
    let (state, gate) ← queryGroupRouteStatus tx fleet r
    return if state == .serving then gate else none
  let live : IO (Option Hydra.Agent.WorkerInstance) := OptionT.run do
    let actor ← OptionT.mk serving
    guard (← OptionT.lift <| Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint route actor)
    guard ((← OptionT.lift serving) == some actor)
    return actor
  return {
    writer := tx, pool := fleet.pool, limits := fleet.limits, store := sharedPool.store
    claimant := r.claimant, scope := fleet.scope
    supports work := decide (Hydra.Agent.LaunchScope.acceptsRoute launch work)
    challenge := return (← live).isSome
    verify row := do
      let some actor ← live | throw (IO.userError "unconfirmed managed group actor")
      let h := ManagedObservation.dispatch row.call row.assignment
      match ← sharedPool.journal.read h.key h.dispatch with
      | .unrecorded => pure ()
      | .claimed =>
        let some j := sharedPool.journal.managed | throw (IO.userError "missing managed journal")
        let some claim ← j.read h.key h.dispatch | throw (IO.userError "missing managed claim")
        unless (← claimantPool.readLaunchableAt route actor h.key h.dispatch claim.identity).isSome do
          throw (IO.userError "changed managed execution")
      | _ => throw (IO.userError "retired managed execution")
    transport := WorkerDispatch.ScopedTransport.viaGrpc (WorkerDispatch.ScopedTransport.endpointCall endpoint)
    accept handle bytes := (Hydra.Agent.NativeResult.read handle bytes .named).isSome }

structure GroupEnv where
  config : GroupConfig
  psql : System.FilePath

def checkActivationBarrierCompat (tx : Hydra.Sql.Postgres.Transaction)
    (configured : Option Bool) : IO Unit := do
  if let some expected := configured then
    let actual ← WarmPool.Postgres.Managed.hasActivationBarrier tx
    unless actual == expected do
      throw (IO.userError s!"[known_refusal] workerActivationBarrier mismatch: config expects {expected}, database has {actual}")

def openGroupContext (env : GroupEnv) (guarded : Bool) :
    IO (NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink × WarmPool.Postgres.Config) := do
  let c := env.config
  ManagedWarm.validateInventoryBatch c.realizationBatch
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let e ← q.evaluator.open env.psql #[scope] .ordinary
  let d ← q.destination.open env.psql #[] .managedWarm
  let tx : Hydra.Sql.Postgres.Transaction :=
    if guarded then
      let writer := (q.destination.ledger.connection env.psql).primaryTransaction
      fun sql ro => writer (WarmPool.Postgres.Managed.plainGuard ++ sql) ro
    else (q.destination.ledger.connection env.psql).transaction
  checkActivationBarrierCompat tx c.workerActivationBarrier
  let roWrap (read : String → IO String) : Hydra.Sql.Postgres.Transaction :=
    if guarded then fun sql _ => read sql
    else Hydra.Sql.Postgres.readOnlyTx "write during claimed-loss replanning observation" read
  let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
    ⟨⟨roWrap e.source, roWrap e.ledger, e.config⟩, ⟨tx, tx, d.config⟩,
      ⟨q.wireHistory, q.scope⟩, q.rule⟩
  let fleet : WarmPool.Postgres.Config :=
    ⟨d.config.pin.identity, q.wireHistory, d.config.pool, d.config.limits, q.scope,
      c.routes.map (·.claimant)⟩
  return (link, fleet)

-- Compare the complete installation before any publication. Read the directory
-- and fleet observations once, probe only routes needing advertisement in
-- parallel, and refresh each confirmed role independently.
def advertiseGroupM (once : Bool) : ReaderT GroupEnv IO Unit := fun env => do
  let (link, fleet) ← openGroupContext env true
  NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
  let tx := link.destination.writer
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let snapshot ← directory.read
  let observations ← WarmPool.Postgres.Managed.inspect tx fleet
  let mut candidates : Array (Route × Hydra.Agent.WorkerInstance × Nat × ExecutorDirectory.Address) := #[]
  let mut failures := #[]
  for r in env.config.routes do
    let some (_, _, demand) := observations.find? (fun obs => obs.1 == r.claimant)
      | failures := failures.push s!"claimant {r.claimant}: missing warm pool observation"
        continue
    let some actor := demand.admitted | continue
    let role := ExecutorDirectory.Role.realization r.claimant
    let address : ExecutorDirectory.Address := ⟨r.host, r.port⟩
    let revision := snapshot.revision role
    let needsAdv := snapshot.refreshableAt role address && (snapshot.lookup role).all (·.worker != actor)
    if needsAdv then
      candidates := candidates.push (r, actor, revision, address)
  let probeTasks ← candidates.mapM fun (r, actor, _, _) =>
    IO.asTask (prio := .dedicated) <|
      Hydra.Agent.Grpc.RouteCheck.clientInstance (routeEndpoint r) (fleet.route r.claimant) actor
  let probeResults ← probeTasks.mapM (fun t => (IO.wait t : IO (Except IO.Error Bool)))
  let mut outcomes : Array (UInt64 × Except String Bool) := #[]
  for ((r, actor, revision, address), probeResult) in candidates.zip probeResults do
    match probeResult with
    | .error err => outcomes := outcomes.push (r.claimant, .error s!"{err}")
    | .ok false => outcomes := outcomes.push (r.claimant, .error "unconfirmed managed worker instance")
    | .ok true =>
      match ← (WarmPool.Postgres.Managed.refreshPlain tx fleet r.claimant revision actor address).toBaseIO with
      | .ok true => outcomes := outcomes.push (r.claimant, .ok true)
      | .ok false => outcomes := outcomes.push (r.claimant, .error "managed directory comparison failed")
      | .error err => outcomes := outcomes.push (r.claimant, .error s!"{err}")
  for r in env.config.routes do
    if let some (_, outcome) := outcomes.find? (fun pair => pair.1 == r.claimant) then
      match outcome with
      | .ok true => IO.println s!"claimant {r.claimant}: advertised"
      | .ok false => if once then IO.println s!"claimant {r.claimant}: unchanged"
      | .error err => failures := failures.push s!"claimant {r.claimant}: {err}"
    else if once && !failures.any (·.startsWith s!"claimant {r.claimant}: ") then
      IO.println s!"claimant {r.claimant}: unchanged"
  unless failures.isEmpty do throw (IO.userError (String.intercalate "\n" failures.toList))

def groupRouteState (tx : Hydra.Sql.Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (r : Route) : IO RouteState :=
  (·.1) <$> queryGroupRouteStatus tx fleet r

def coldRoutePred (tx : Hydra.Sql.Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (routes : Array Route) (target : RouteState) : UInt64 → IO Bool := fun claimant => do
  return (← groupRouteState tx fleet (← findRoute routes claimant)) == target

def groupColdHooks (tx : Hydra.Sql.Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (routes : Array Route) (firstClaimant : UInt64) (cold : Bool) :=
  let attach := fun guarded => do
    let pool ← WarmPool.Postgres.Managed.reopen guarded fleet firstClaimant
    return (pool.store, pool.capacity)
  let readState : UInt64 → IO RouteState := fun claimant => do
    let statuses ← queryGroupRouteStatuses tx fleet routes
    let some (state, _) := statuses[claimant]?
      | throw (IO.userError "unconfigured managed group route")
    return state
  let admissible := if cold then some fun (claimant : UInt64) => do
    return (← readState claimant) != RouteState.disabled
    else none
  let deferCold := if cold then some fun (claimant : UInt64) => do
    return (← readState claimant) == RouteState.dormant
    else none
  (attach, admissible, deferCold)

def runGroupFleet (psql nixStore : System.FilePath)
    (lanes : Array SharedLaneConfig) (routes : Array Route) (cold : Bool)
    (admissionBatch realizationBatch : Nat) (remotePlanner : Option Hydra.Scheduler.RemotePlanner)
    (workerActivationBarrier : Option Bool := none) : IO Unit := do
  ManagedWarm.validateInventoryBatch realizationBatch
  let some firstLane := lanes[0]? | throw (IO.userError "missing group lane")
  let fq := firstLane.managedWarmQueue
  let dHist ← fq.destination.open psql #[] .managedWarm
  let writer := (fq.destination.ledger.connection psql).primaryTransaction
  let tx : Hydra.Sql.Postgres.Transaction := fun sql ro => writer (WarmPool.Postgres.Managed.plainGuard ++ sql) ro
  checkActivationBarrierCompat tx workerActivationBarrier
  let claimants := routes.map (·.claimant)
  let fleet : WarmPool.Postgres.Config :=
    ⟨dHist.config.pin.identity, fq.wireHistory, dHist.config.pool, dHist.config.limits, fq.scope, claimants⟩
  let some firstClaimant := claimants[0]? | throw (IO.userError "missing group claimant")
  let sharedPool ← WarmPool.Postgres.Managed.reopen tx fleet firstClaimant
  let owners ← (routes.zip fq.rule.placements).mapM fun (r, p) => groupOwner tx fleet sharedPool nixStore p.profile r
  let mut builtLanes : Array DurableQueue.PostgresAdmission.ManagedWarm.Lane := #[]
  let mut laneMeta : Array (ByteArray × (String → IO String)) := #[]
  for l in lanes do
    let q := l.managedWarmQueue
    let scope := (Lean.toJson (l.project, l.jobset)).compress
    let e ← q.evaluator.open psql #[scope] .ordinary
    let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
      ⟨⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩, ⟨tx, tx, dHist.config⟩,
        ⟨q.wireHistory, q.scope⟩, q.rule⟩
    let polBytes := NamedEvaluationMaterialization.Postgres.ScheduledObservation.groupPolicyBytes link
    builtLanes := builtLanes.push ({
      rule := q.rule
      policyBytes := if lanes.size > 1 then some polBytes else none
      verifyPolicy := NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
      authenticate := fun item key =>
        DurableQueue.PostgresAdmission.ManagedWarm.Group.authenticateTransfer
          link (NamedPlacement.encodeOffer dHist.config.limits) scope q.evaluationPlacement
          item key (some NamedPlacement.encodeOffer)
    } : DurableQueue.PostgresAdmission.ManagedWarm.Lane)
    laneMeta := laneMeta.push (polBytes, e.ledger)
  let (attach, admissible, deferCold) := groupColdHooks tx fleet routes firstClaimant cold
  let g : DurableQueue.PostgresAdmission.ManagedWarm.Group := {
    writer := tx, config := dHist.config, history := fq.wireHistory, scope := fq.scope
    claimants, owners, lanes := builtLanes, attach, admissible, deferCold }
  g.verify realizationBatch
  runBoth (do
    let adviser ← remotePlanner.mapM Hydra.Scheduler.Grpc.Upload.configuredPlanner
    g.admit admissionBatch (fun snapshot => do
      if let some request := adviser then
        if !snapshot.requests.isEmpty then request snapshot else return snapshot.plan
      else return snapshot.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause) (some laneMeta))
    fun _ => g.visitPage realizationBatch (some laneMeta)

def replanSetup (link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink)
    (fleet : WarmPool.Postgres.Config) (tx : Hydra.Sql.Postgres.Transaction)
    (c : GroupConfig) (triggerId : String) :
    IO (RealizationHandoff.SelectedIntent × Hydra.Completion.Key × (UInt64 → IO Bool)) := do
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse q.rule.authority)
  let some (_, some (item, key)) ← NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectAnyGroup
      link (NamedPlacement.encodeOffer link.destination.config.limits) scope triggerId.toUTF8
      q.evaluationPlacement id (some NamedPlacement.encodeOffer)
    | throw (IO.userError "missing grouped realization for trigger")
  let cold := c.reserveWhileCold.getD false
  let admissible : UInt64 → IO Bool := fun claimant => do
    let state ← groupRouteState tx fleet (← findRoute c.routes claimant)
    return if cold then state != .disabled else state == .serving
  return (item, key, admissible)

def printReplanned (who op : UInt64) (assign : Hydra.Completion.Authorized.Assignment) : IO Unit :=
  IO.println (Json.mkObj [("action", "replanned"), ("claimant", Lean.toJson (toString who)),
    ("operation", Lean.toJson (toString op)), ("assignment", Lean.toJson assign)]).compress

def runGroupReplan (env : GroupEnv) (guarded : Bool) (triggerId : String)
    (act : Hydra.Sql.Postgres.Transaction → DurableQueue.PostgresAdmission.Identity.Config →
      NamedEvaluationMaterialization.Rule → String → String →
      RealizationHandoff.SelectedIntent → Hydra.Completion.Key → (UInt64 → IO Bool) →
      WarmPool.Postgres.Config → IO Unit) : IO Unit := do
  let c := env.config
  let (link, fleet) ← openGroupContext env guarded
  let tx := link.destination.writer
  let q := c.managedWarmQueue
  let (item, key, admissible) ← replanSetup link fleet tx c triggerId
  let (effRule, _, _) ← NamedEvaluationMaterialization.Postgres.GroupExpansion.resolveRuleForItem
    (link.evaluator.readTx · true) (tx · true)
    (Hydra.Sql.encodeBlob (NamedEvaluationMaterialization.Postgres.ScheduledObservation.groupPolicyBytes link))
    q.rule link.destination.config.limits item
  act tx link.destination.config effRule q.wireHistory q.scope item key admissible fleet

def replanUnusedGroupConditionalM (triggerId : String) (targetClaimant : UInt64)
    (fallback : Option UInt64) (requireReplacement : Bool) :
    ReaderT GroupEnv IO Unit := fun env =>
  runGroupReplan env true triggerId fun tx cfg rule hist scope item key admissible fleet => do
    let openPool (claimant : UInt64) := do
      let pool ← WarmPool.Postgres.Managed.reopen tx fleet claimant
      return (pool.journal, pool.store)
    match ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.retireAndReplanConditional
        tx cfg hist scope rule item key targetClaimant fallback admissible openPool
        requireReplacement (some fleet.claimants) with
    | .claimed => IO.println "claimed"
    | .retiredUnused => IO.println "retired-unused"
    | .fallbackUnavailable => IO.println "fallback-unavailable"
    | .fallbackOccupied => IO.println "fallback-occupied"
    | .replanned who op assign => printReplanned who op assign

def replanQuiescedGroupM (triggerId : String) (targetClaimant fallbackClaimant : UInt64) :
    ReaderT GroupEnv IO Unit := fun env =>
  runGroupReplan env true triggerId fun tx cfg rule hist scope item key admissible fleet => do
    let openPool (claimant : UInt64) := do
      let pool ← WarmPool.Postgres.Managed.reopen tx fleet claimant
      return (pool.journal, pool.store)
    match ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.replanQuiesced
        tx cfg hist scope rule item key targetClaimant fallbackClaimant admissible openPool
        (some fleet.claimants) with
    | .fallbackUnavailable => IO.println "fallback-unavailable"
    | .fallbackOccupied => IO.println "fallback-occupied"
    | .replanned who op assign => printReplanned who op assign
    | .claimed => IO.println "claimed"
    | .retiredUnused => IO.println "retired-unused"

/-- Read-only bracketed inspection of a grouped trigger's realization
assignments, hold state, launch fence state, actor identity, and quiescence
evidence. Performs zero database mutations. -/
def inspectAssignmentGroupM (triggerId : String) : ReaderT GroupEnv IO Unit := fun env => do
  let c := env.config
  let (link, _) ← openGroupContext env false
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse q.rule.authority)
  let readSource := fun () =>
    NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectAnyGroup
      link (NamedPlacement.encodeOffer link.destination.config.limits) scope triggerId.toUTF8
      q.evaluationPlacement id (some NamedPlacement.encodeOffer)
  let some (_, some (itemBefore, keyBefore)) ← readSource ()
    | throw (IO.userError "missing grouped realization for trigger")
  let table := Hydra.Completion.ResourceReservedPostgres.table
  let sql := s!"SELECT COALESCE((SELECT json_build_object(
      'project', {DurableQueue.PostgresSql.sqlUtf8Text c.project},
      'jobset', {DurableQueue.PostgresSql.sqlUtf8Text c.jobset},
      'trigger', {DurableQueue.PostgresSql.sqlUtf8Text triggerId},
      'invocation', '{itemBefore.origin.attempt.invocation}',
      'request', r.request_id::text,
      'generation', r.generation::text,
      'state', r.state,
      'winning', r.winning_operation::text,
      'occupied', COALESCE(ARRAY(
        SELECT g.claimant::text FROM {table}.slot_grants s
        LEFT JOIN {table}.recoverable_grants g USING (request_id, generation, operation)
        WHERE s.held ORDER BY g.claimant), ARRAY[]::text[]),
      'assignments', COALESCE(ARRAY(
        SELECT json_build_object(
          'assignment', g.assignment,
          'operation', g.operation::text,
          'claimant', g.claimant::text,
          'held', s.held,
          'launch', l.state,
          'actor', convert_from(l.instance, 'UTF8'),
          'quiet', convert_from(l.quiet_evidence, 'UTF8'))
        FROM {table}.recoverable_grants g
        FULL JOIN {table}.slot_grants s USING (request_id, generation, operation)
        LEFT JOIN {table}.launches l USING (request_id, generation, assignment)
        WHERE COALESCE(g.request_id, s.request_id) = r.request_id
          AND COALESCE(g.generation, s.generation) = r.generation
        ORDER BY g.assignment, g.operation), ARRAY[]::json[]))::text
    FROM {table}.recoverable_requests r
    WHERE r.request_id = {keyBefore.request} AND r.generation = {keyBefore.generation}), 'absent')"
  let raw ← link.destination.writer sql true
  if raw == "absent" then
    throw (IO.userError "missing recoverable request for trigger")
  let some (_, some (itemAfter, keyAfter)) ← readSource ()
    | throw (IO.userError "registration disappeared during assignment inspection")
  unless itemBefore == itemAfter && keyBefore == keyAfter do
    throw (IO.userError "registration changed during assignment inspection")
  let parsed ← IO.ofExcept (Json.parse raw)
  IO.println parsed.compress

end Hydra.Controller.SchedulerPostgresHost.GroupFleet
