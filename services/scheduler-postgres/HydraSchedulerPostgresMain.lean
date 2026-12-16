import HydraAdmission.AdmissionLoop
import HydraAdmission.AdmissionReport
import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionPostgres.Evidence
import HydraCompletionPostgres.ResourceReserved
import HydraDirectoryNamed.ExecutorDirectory
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityKubernetes.WarmPool
import HydraElasticityPostgres.Managed
import HydraElasticityPostgres.Managed.Intake
import HydraElasticityScheduler.WarmPool.Command
import HydraNixExecution.LaunchScope
import HydraNixExecution.NativeResult
import HydraPlacement.Snapshot
import HydraPlacementRpc.Grpc
import HydraPlacementRpcConfig.RemotePlanner
import HydraQueue.NamedRealizationConsumer.Route
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgres.NamedRealizationConsumer.Round
import HydraQueuePostgres.RegistrationAdmission.Identity
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.WorkerDispatch.Grpc
import Std.Async.Signal
import Std.Async.Timer

/-! Visit existing holds or schedule work on preconfigured authorities. Configuration
selects the owner and its services, never an individual job or grant. -/

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Lean (FromJson Json fromJson? toJson)

-- The ordinary issuer is independent of worker activation, dispatch and
-- delivery. Installation and retention of each original offer are separate.
private structure ReconcileConfig where
  registry : Hydra.Sql.Postgres.ServiceTarget
  evaluationOrigin : String
  realizationOrigin : String
  evaluationScopes : Array String
  ledger : Hydra.Sql.Postgres.ServiceTarget
  ledgerHistory : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  admissionBatch : Nat
  deriving FromJson

private def ReconcileConfig.read (json : Json) : IO ReconcileConfig := do
  let allowed := ["registry", "evaluationOrigin", "realizationOrigin", "evaluationScopes",
    "ledger", "ledgerHistory", "pool", "resourceLimits", "admissionBatch"]
  for (key, _) in (← IO.ofExcept json.getObj?).toList do
    unless allowed.contains key do throw (IO.userError s!"unsupported reconcile field: {key}")
  let c : ReconcileConfig ← IO.ofExcept (fromJson? json)
  unless 0 < c.admissionBatch && c.admissionBatch ≤ 256 do
    throw (IO.userError "expected admissionBatch in 1 through 256")
  return c

-- Observation transactions are READ ONLY even on the primary. Check the
-- selected server in the same session, including for an empty source page.
private def fixedWriter (service : Hydra.Sql.Postgres.Service) : Postgres.Transaction :=
  fun sql ro => service.transaction ("DO $writer$ BEGIN
    IF pg_is_in_recovery() OR current_setting('default_transaction_read_only') <> 'off' THEN
      RAISE EXCEPTION 'expected a writable primary';
    END IF;
  END $writer$;
  " ++ sql) ro

private structure ScaleFields where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  history : String
  wireHistory : String
  scope : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  deriving FromJson

private def scaleConfig (file : System.FilePath) : IO (ScaleFields × WarmPool.Settings) := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let allowed := ["postgres", "history", "wireHistory", "scope", "pool", "resourceLimits",
    "parallelism", "intervalMs", "graceMs", "kubernetes", "workers", "pressure"]
  for (key, _) in ← IO.ofExcept json.getObj? do
    unless allowed.contains key do throw (IO.userError s!"unsupported PostgreSQL warm pool field: {key}")
  for (key, _) in ← IO.ofExcept (json.getObjVal? "postgres" >>= Json.getObj?) do
    unless key == "service" || key == "serviceFile" do
      throw (IO.userError s!"unsupported PostgreSQL service field: {key}")
  let fields : ScaleFields ← IO.ofExcept (fromJson? json)
  let settings ← IO.ofExcept (WarmPool.parseSettings json)
  return (fields, settings)

private def ScaleFields.fleet (fields : ScaleFields) (settings : WarmPool.Settings) :
    WarmPool.Postgres.Config :=
  ⟨fields.history, fields.wireHistory, fields.pool,
    fields.resourceLimits, fields.scope, settings.workers.map (·.claimant)⟩

private def provisionWarmPool (psql file : System.FilePath) (resume : Bool) : IO UInt32 := do
  let (fields, settings) ← scaleConfig file
  let intended := fields.fleet settings
  let tx := fixedWriter (fields.postgres.connection psql)
  let fleet ← if resume then do
      let existing ← WarmPool.Postgres.Managed.recoverProvisioned tx { intended with history := "" }
      unless intended.history.isEmpty || intended.history == existing.history do
        throw (IO.userError "changed native history during warm pool bootstrap")
      pure existing
    else WarmPool.Postgres.Managed.provision tx intended
  let identity : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  ExecutorDirectory.Postgres.provision tx identity
  IO.println fleet.history
  return 0

private def scale (psql file : System.FilePath) (once inspect : Bool) : IO UInt32 := do
  let (fields, settings) ← scaleConfig file
  let fleet := fields.fleet settings
  let storage := WarmPool.Postgres.Managed.storage (fixedWriter (fields.postgres.connection psql)) fleet
  if inspect then return ← WarmPool.inspectPrepared storage settings fleet.wireHistory fleet.scope
  WarmPool.runPrepared storage settings fleet.wireHistory fleet.scope once

-- The role may first be enrolled only after the scaler admits the serving
-- Pod. Subsequent refreshes preserve the enrollment and its trusted route.
private def refreshWarmWorker (psql file : System.FilePath) (owner host servicePort : String) :
    IO UInt32 := do
  let some claimant := owner.toNat? | throw (IO.userError "expected a decimal claimant")
  let some port := servicePort.toNat? | throw (IO.userError "expected a decimal service port")
  unless claimant < UInt64.size && 0 < port && port < UInt16.size &&
      (Hydra.Transport.Grpc.ipv4Address? host).isSome do
    throw (IO.userError "expected a uint64 claimant and numeric IPv4 Service endpoint")
  let (fields, settings) ← scaleConfig file
  let fleet := fields.fleet settings
  let claimant := claimant.toUInt64
  let some target := settings.workers.find? (·.claimant == claimant)
    | throw (IO.userError "worker outside the configured warm roster")
  let tx := fixedWriter (fields.postgres.connection psql)
  let admitted ← WarmPool.Postgres.Managed.admitted tx fleet claimant
  let identity : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx identity
  let role := ExecutorDirectory.Role.realization claimant
  let address : ExecutorDirectory.Address := ⟨host, port⟩
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨host, port.toUInt16, 5000⟩
  let initial ← directory.read
  let previous := initial.lookup role
  let revision := initial.revision role
  if let some entry := previous then
    unless entry.route == address do throw (IO.userError "changed worker Service endpoint")
  let status (value : String) := Json.mkObj [("status", toJson value)]
  let observe : IO Json := do
    if previous.any (·.draining) || (previous.isNone && revision != 0) then
      return status "disabled"
    let provider ← WarmPool.Kubernetes.provider settings.kubernetes fleet.wireHistory fleet.scope target
    let some worker := (← provider.observe claimant).serving | return status "unavailable"
    unless admitted == some worker do return status "unavailable"
    unless ← Hydra.Agent.Grpc.RouteCheck.client endpoint (fleet.route claimant) do
      return status "unavailable"
    unless (← WarmPool.Postgres.Managed.admitted tx fleet claimant) == some worker do
      return status "unavailable"
    let confirmed ← if previous.map (·.worker) == some worker then do
        let latest ← directory.read
        pure (latest.identity == identity && latest.revision role == revision)
      else directory.update identity role revision (.register worker address)
    unless confirmed do throw (IO.userError "executor directory changed during the observation")
    unless (← WarmPool.Postgres.Managed.admitted tx fleet claimant) == some worker do
      return status "unavailable"
    return Json.mkObj [("status", toJson "ready"), ("instance", toJson worker.text),
      ("host", toJson address.host), ("port", toJson address.port)]
  let answer ← observe
  IO.println answer.compress
  return 0

private def reconcile (c : ReconcileConfig) (psql : System.FilePath) : IO Unit := do
  let source := fixedWriter (c.registry.connection psql)
  let writer := fixedWriter (c.ledger.connection psql)
  let store ← ResourceReservedPostgres.reopen writer c.pool c.resourceLimits c.ledgerHistory
  let some pin := store.authority.lineage | throw (IO.userError "missing named history")
  let roster : DurableQueue.PostgresAdmission.Identity.Config :=
    ⟨pin, ⟨c.evaluationOrigin, c.realizationOrigin⟩, c.pool, c.resourceLimits, c.evaluationScopes⟩
  let report ← AdmissionReport.Session.open c.ledgerHistory c.pool .inline
  let .stopped ← DurableQueue.PostgresAdmission.Identity.runOnce source writer roster
      c.admissionBatch "ordinary" (fun snapshot => pure snapshot.plan) (fun events => do
        report.finish 0 events
        for event in events do
          if let some cause := event.unavailable then throw cause)
    | throw (IO.userError "interrupted ordinary admission")

private structure Config where
  registry : Hydra.Sql.Postgres.ServiceTarget
  evaluationOrigin : String
  realizationOrigin : String
  evaluationScopes : Array String
  ledger : Hydra.Sql.Postgres.ServiceTarget
  ledgerHistory : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  workerLedger : Hydra.Sql.Postgres.ServiceTarget
  workerHistory : String
  workerPool : String
  workerSlots : Nat
  worker : String
  token : String
  route : Route
  profile : String
  systems : Array String
  realizationBatch : Nat
  deriving FromJson

private def Config.endpoint (c : Config) : Except String Hydra.Transport.Grpc.Endpoint := do
  let r := c.route
  unless r.valid && (Hydra.Transport.Grpc.ipv4Address? r.host).isSome do
    throw "expected an IPv4 worker endpoint with a valid port and positive deadline"
  unless !c.worker.trimAscii.isEmpty && !c.workerPool.trimAscii.isEmpty &&
      0 < c.workerSlots && c.workerSlots < UInt64.size &&
      !c.profile.trimAscii.isEmpty && !c.systems.isEmpty && c.systems.all (!·.trimAscii.isEmpty) do
    throw "expected a dedicated worker, managed pool, profile and eligible systems"
  unless 0 < c.realizationBatch && c.realizationBatch ≤ 1024 do
    throw "expected realizationBatch in 1 through 1024"
  return ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩

private def Config.policy (c : Config) (nix nixStore : System.FilePath) : Execution.Policy where
  prepare handle := do
    let scope : Hydra.Agent.LaunchScope.Scope :=
      ⟨c.profile, ⟨nixStore, "local"⟩, ⟨nixStore, "local"⟩, "/nix/store", c.systems⟩
    let ⟨_, launch⟩ ← IO.ofExcept (Hydra.Agent.LaunchScope.resolve scope handle.dispatch.descriptor)
    discard <| launch.prepare nix
  accepts handle bytes := (Hydra.Agent.NativeResult.read handle bytes).isSome

private def run (c : Config) (psql nix nixStore : System.FilePath) : IO Unit := do
  let endpoint ← IO.ofExcept c.endpoint
  let source := (c.registry.connection psql).transaction
  let writer := (c.ledger.connection psql).transaction
  let ordinary ← ResourceReservedPostgres.reopen writer c.pool c.resourceLimits c.ledgerHistory
  let some pin := ordinary.authority.lineage | throw (IO.userError "missing named history")
  let authority := Hydra.Agent.RecoveryPostgres.LaunchAuthority.fixed (c.workerLedger.connection psql).client
  let pool ← Postgres.Evidence.reopenManagedPool authority c.workerPool c.workerSlots.toUInt64 c.workerHistory
  let round : Round :=
    ⟨source, writer, ⟨pin, ⟨c.evaluationOrigin, c.realizationOrigin⟩, c.pool, c.resourceLimits,
      c.evaluationScopes⟩, ⟨c.workerHistory, c.token, c.worker, c.route.claimant⟩, pool,
      c.policy nix nixStore, WorkerDispatch.ScopedTransport.viaGrpc
        (WorkerDispatch.ScopedTransport.endpointCall endpoint)⟩
  round.runOnce c.realizationBatch

-- A managed warm fleet has one named ledger, with independently pinned native
-- and wire histories. Never translate a claim into an ordinary slot here.
private structure WarmConfig where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  history : String
  wireHistory : String
  scope : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  claimants : Array UInt64
  route : Route
  profile : String
  realizationBatch : Nat
  deriving FromJson

private structure AdmissionSource where
  registry : Hydra.Sql.Postgres.ServiceTarget
  evaluationOrigin : String
  realizationOrigin : String
  worker : String
  admissionBatch : Nat

private structure AdmissionFields extends AdmissionSource where
  controlledIntake : Option Bool := none
  remotePlanner : Option Hydra.Scheduler.RemotePlanner := none
  reserveWhileCold : Bool := false
  deriving FromJson

private inductive IntakeMode
  | live
  | cold
  | controlled
  deriving BEq

private structure AdmissionConfig extends AdmissionSource where
  mode : IntakeMode
  planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan)

-- The cursor advances over the whole considered page. Send every offer
-- to the configured adviser or fail before that advancement.
private def AdmissionConfig.read (json : Json) : IO AdmissionConfig := do
  let configured := if (json.getObjVal? "reserveWhileCold").isOk then json
    else json.setObjVal! "reserveWhileCold" (toJson false)
  let fields : AdmissionFields ← IO.ofExcept (fromJson? configured)
  let mode : IntakeMode ← match fields.controlledIntake.getD false, fields.reserveWhileCold with
    | false, false => pure .live
    | false, true => pure .cold
    | true, false => pure .controlled
    | true, true =>
      throw (IO.userError "controlledIntake requires an admitted worker and conflicts with reserveWhileCold")
  let adviser ← fields.remotePlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
  return { fields.toAdmissionSource with
    mode
    planner := fun snapshot => do
      if let some request := adviser then
        unless snapshot.requests.isEmpty do return ← request snapshot
      return snapshot.plan }

private def WarmConfig.validate (c : WarmConfig) : IO Unit := do
  unless Hydra.Agent.LaunchDescriptor.validProfile c.profile do throw (IO.userError "invalid warm profile")
  let r := c.route
  unless r.valid && (Hydra.Transport.Grpc.ipv4Address? r.host).isSome do
    throw (IO.userError "expected a managed warm IPv4 endpoint")

private def WarmConfig.fleet (c : WarmConfig) : WarmPool.Postgres.Config :=
  ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩

private def installManagedWarmHeld (psql file : System.FilePath) : IO UInt32 := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let c : WarmConfig ← IO.ofExcept (fromJson? json)
  c.validate
  unless c.claimants.contains c.route.claimant do
    throw (IO.userError "unconfigured worker listener")
  let registry ← IO.ofExcept (json.getObjValAs? Hydra.Sql.Postgres.ServiceTarget "registry")
  let evaluationOrigin ← IO.ofExcept (json.getObjValAs? String "evaluationOrigin")
  let realizationOrigin ← IO.ofExcept (json.getObjValAs? String "realizationOrigin")
  let fleet := c.fleet
  let (writer, pin) ← WarmPool.Postgres.Managed.bindWriter (fixedWriter (c.postgres.connection psql)) fleet
  let source := (registry.connection psql).transaction
  let identity : DurableQueue.PostgresAdmission.Identity.Config :=
    ⟨pin, ⟨evaluationOrigin, realizationOrigin⟩, fleet.pool, fleet.limits, #[]⟩
  unless (← DurableQueue.PostgresAdmission.Identity.read source identity "SELECT 'verified'") == "verified" do
    throw (IO.userError "unconfirmed registration history")
  let scope := DurableQueue.PostgresAdmission.Identity.scope source writer identity .managedWarm
  let bound := DurableQueue.PostgresAdmission.Identity.ledger writer scope
  DurableQueue.HeldRound.Postgres.Cursor.ensureProvisioned bound pin fleet.pool fleet.limits
    (fleet.claimants.map ManagedWarm.role) .managedWarm
  IO.println "managed warm held roster installed"
  return 0

private def runWarm (c : WarmConfig) (psql nixStore : System.FilePath)
    (admission : Option AdmissionConfig) : IO Unit := do
  c.validate
  -- Check the configured route here. The worker checks the derivation system at launch.
  let launch : Hydra.Agent.LaunchScope.Scope :=
    ⟨c.profile, ⟨nixStore, "local"⟩, ⟨nixStore, "local"⟩, "/nix/store", #[]⟩
  let r := c.route
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩
  let fleet := c.fleet
  let tx := (c.postgres.connection psql).transaction
  let managed ← WarmPool.Postgres.Managed.reopen tx fleet r.claimant
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let address : ExecutorDirectory.Address := ⟨r.host, r.port⟩
  let role := ExecutorDirectory.Role.realization r.claimant
  -- The gate and directory are independent observations. The worker
  -- decides Start against the protected activation in its own transaction.
  let live : IO Bool := do
    let some actor ← WarmPool.Postgres.Managed.admitted tx fleet r.claimant
      | return false
    let snapshot ← directory.read
    unless snapshot.identity == id do throw (IO.userError "changed executor directory identity")
    let some entry := snapshot.lookup role | return false
    return !entry.draining && entry.route == address && entry.worker == actor
  let available : IO (LiveAdmission.Routes UInt64 UInt64 String) := do
    let some actor ← WarmPool.Postgres.Managed.admitted tx fleet r.claimant
      | throw (IO.userError "managed warm gate is closed")
    return (← directory.read).routes id fun candidate entry =>
      decide (candidate = role ∧ entry.route = address ∧ entry.worker = actor)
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
    ⟨pin, ⟨config.evaluationOrigin, config.realizationOrigin⟩, fleet.pool, fleet.limits, #[]⟩
  let target : DurableQueue.PostgresAdmission.ManagedWarm.Target := {
    worker := config.worker, claimant := owner.claimant, supports := owner.supports
    available := if config.mode == .cold then do
      -- A reservation wakes the worker but confers no launch permission.
      -- An unregistered role can wake up for the first time. A snapshot
      -- of a withdrawal, drain or distinct Service withholds the offer.
      let snapshot ← directory.read
      let enabled := match snapshot.lookup role with
        | none => snapshot.revision role == 0
        | some entry => !entry.draining && entry.route == address
      return fun call => enabled && ExecutorDirectory.Role.ofCall call == some role
    else available
    attach guarded := do
      if config.mode == .controlled then
        return ← WarmPool.Postgres.Managed.Intake.attach guarded fleet r.claimant
      let pool ← WarmPool.Postgres.Managed.reopen guarded fleet r.claimant
      return (pool.store, pool.capacity) }
  let .stopped ← DurableQueue.PostgresAdmission.ManagedWarm.runOnce source tx roster target
      config.admissionBatch "managed-warm" config.planner (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause)
    | throw (IO.userError "interrupted managed warm admission")
  if config.mode == .cold && !(← live) then return
  -- A cold pass can find a grant made by a different scheduler. Recheck
  -- the original placement and current route before opening the client
  -- and again before each command. The standalone visitor has no registry.
  let port := target.port source tx roster config.admissionBatch
  ManagedWarm.runPage {owner with verify := fun row => do
    unless ← port.check row.call do
      throw (IO.userError "unconfirmed managed warm placement or route")
    if config.mode == .cold then owner.verify row} c.realizationBatch

-- One serial driver per independently supervised history. Reopen on
-- every pass. Neither a slow pass nor its failures enqueue timer ticks.
open Std.Async in
private def pollWarm (c : WarmConfig) (config : AdmissionConfig) (psql nixStore : System.FilePath)
    (interval : Nat) : IO Unit := do
  c.validate
  unless 0 < interval && interval < UInt32.size && 0 < c.realizationBatch &&
      c.realizationBatch ≤ 1024 && 0 < config.admissionBatch && config.admissionBatch ≤ 256 &&
      !config.worker.trimAscii.isEmpty do
    throw (IO.userError "invalid managed warm worker, page bounds or positive uint32 poll interval")
  (c.postgres.connection psql).validate
  (config.registry.connection psql).validate
  let terminate ← Signal.Waiter.mk .sigterm false
  let interrupt ← Signal.Waiter.mk .sigint false
  let stop : Array (Selectable Bool) := #[
    .case terminate.selector fun () => pure true,
    .case interrupt.selector fun () => pure true]
  try
    discard terminate.wait
    discard interrupt.wait
    repeat
      if (← IO.checkCanceled) || (← (Selectable.tryOne stop).block).isSome then return
      try runWarm c psql nixStore (some config)
      catch cause => IO.eprintln s!"hydra-scheduler-postgres: managed warm pass: {cause}"
      let delay ← (Selector.sleep (.ofNat interval)).block
      if ← (Selectable.one (stop.push (.case delay fun () => pure false))).block then return
  finally
    terminate.stop
    interrupt.stop

private def usage :=
  "usage: hydra-scheduler-postgres (reconcile | execute-realizations | visit-managed-warm) CONFIG --once | schedule-managed-warm CONFIG [--once] | install-managed-warm-held CONFIG | provision-warm-pool CONFIG [--resume] | warm-pool CONFIG [--once | --inspect] | refresh-warm-worker CONFIG CLAIMANT HOST PORT"

def main : List String → IO UInt32
  | [_, _, _, "--help"] | [_, _, _, "-h"] => IO.println usage *> pure 0
  | [psql, _, _, "provision-warm-pool", file] => provisionWarmPool psql file false
  | [psql, _, _, "provision-warm-pool", file, "--resume"] => provisionWarmPool psql file true
  | [psql, _, _, "warm-pool", file] => scale psql file false false
  | [psql, _, _, "warm-pool", file, "--once"] => scale psql file true false
  | [psql, _, _, "warm-pool", file, "--inspect"] => scale psql file true true
  | [psql, _, _, "refresh-warm-worker", file, claimant, host, port] =>
    refreshWarmWorker psql file claimant host port
  | [psql, _, _, "install-managed-warm-held", file] => installManagedWarmHeld psql file
  | [psql, _, _, "reconcile", file, "--once"] => do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    reconcile (← ReconcileConfig.read json) psql
    return 0
  | [psql, _, nixStore, "visit-managed-warm", file, "--once"] => do
    let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
    runWarm config psql nixStore none
    return 0
  | [psql, _, nixStore, "schedule-managed-warm", file] => do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let fields ← IO.ofExcept json.getObj?
    let interval : Option Nat ← IO.ofExcept ((fields.get? "interval").mapM fromJson?)
    pollWarm (← IO.ofExcept (fromJson? json)) (← AdmissionConfig.read json)
      psql nixStore (interval.getD 1000)
    return 0
  | [psql, _, nixStore, "schedule-managed-warm", file, "--once"] => do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    runWarm (← IO.ofExcept (fromJson? json)) psql nixStore (some (← AdmissionConfig.read json))
    IO.println "managed warm admission and held visit finished"
    return 0
  | [psql, nix, nixStore, "execute-realizations", file, "--once"] => do
    let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
    run config psql nix nixStore
    return 0
  | _ => throw (IO.userError usage)
