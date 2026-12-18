import HydraAdmission.AdmissionLoop
import HydraAdmission.AdmissionReport
import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionPostgres.Evidence
import HydraCompletionPostgres.ResourceReserved
import HydraDirectoryNamed.ExecutorDirectory
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticity.WarmPool
import HydraElasticity.WarmPool.Host
import HydraElasticitySystemd.WarmPool
import HydraElasticityPostgres.Managed
import HydraElasticityPostgres.Managed.Intake.Lease
import HydraElasticityPostgres.Managed.Registration
import HydraNixExecution.LaunchScope
import HydraNixExecution.NativeResult
import HydraPlacement.Snapshot
import HydraPlacementRpc.Grpc
import HydraPlacementRpcConfig.RemotePlanner
import HydraQueue.NamedRealizationConsumer.Route
import HydraQueueNix.DurableQueue.RealizationEligibility
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgres.NamedRealizationConsumer.Round
import HydraQueuePostgres.RegistrationAdmission.Identity
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Shared
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Replan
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
open Lean (FromJson Json fromJson?)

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

private def reconcile (c : ReconcileConfig) (psql : System.FilePath) : IO Unit := do
  let source := fixedWriter (c.registry.connection psql)
  let writer := fixedWriter (c.ledger.connection psql)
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
  unless r.valid && Hydra.Transport.Grpc.validClientHost r.host do
    throw "expected an IPv4 or DNS worker endpoint with a valid port and positive deadline"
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
      c.evaluationScopes, none, none⟩, ⟨c.workerHistory, c.token, c.worker, c.route.claimant⟩, pool,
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
  controllerTerm : Option WarmPool.Postgres.Managed.Intake.Lease.Term := none
  deriving FromJson

private structure AdmissionSource where
  registry : Hydra.Sql.Postgres.ServiceTarget
  evaluationOrigin : String
  realizationOrigin : String
  worker : String
  admissionBatch : Nat

private structure AdmissionFields extends AdmissionSource where
  controlledIntake : Option Bool := none
  reserveWhileCold : Option Bool := none
  remotePlanner : Option Hydra.Scheduler.RemotePlanner := none
  deriving FromJson

private inductive IntakeMode where
  | live
  | cold
  | controlled
  deriving BEq

private structure AdmissionConfig extends AdmissionSource where
  mode : IntakeMode
  eligibility : Option DurableQueue.RegistrationAdmission.Eligibility
  planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan)

-- The cursor advances over the whole considered page. Send every offer
-- to the configured adviser or fail before that advancement.
private def AdmissionConfig.read (c : WarmConfig) (json : Json) (nix nixStore : System.FilePath) :
    IO AdmissionConfig := do
  let fields : AdmissionFields ← IO.ofExcept (fromJson? json)
  let policy ← IO.ofExcept (DurableQueue.RealizationEligibility.readManagedWarm
    json c.route fields.worker c.profile nix nixStore)
  unless 0 < fields.admissionBatch && fields.admissionBatch ≤ 256 &&
      !fields.worker.trimAscii.isEmpty do
    throw (IO.userError "invalid managed warm admission scope")
  let mode : IntakeMode ← match fields.controlledIntake.getD false, fields.reserveWhileCold.getD false with
    | false, false => pure .live
    | false, true => pure .cold
    | true, false => pure .controlled
    | true, true => throw (IO.userError "controlledIntake conflicts with reserveWhileCold")
  if c.controllerTerm.isSome && mode != .controlled then
    throw (IO.userError "expected controlled intake for a managed holder")
  let adviser ← fields.remotePlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
  return { fields.toAdmissionSource with
    mode
    eligibility := policy.map (·.eligibility)
    planner := fun snapshot => do
      if let some request := adviser then
        unless snapshot.requests.isEmpty do return ← request snapshot
      return snapshot.plan }

private def WarmConfig.validate (c : WarmConfig) : IO Unit := do
  unless Hydra.Agent.LaunchDescriptor.validProfile c.profile do throw (IO.userError "invalid warm profile")
  let r := c.route
  if let some t := c.controllerTerm then
    unless c.claimants == #[t.claimant] && t.claimant == r.claimant && t.history == c.history do
      throw (IO.userError "crossed managed holder assignment")
  unless r.valid && Hydra.Transport.Grpc.validClientHost r.host do
    throw (IO.userError "expected a managed warm IPv4 or DNS endpoint")

-- The trusted producer supplies a worker observation and the revision it
-- compared. The listener confirms the wire route only. Keep the supplied
-- instance through the final locked comparison even if the gate changes.
private def refreshWarm (psql : System.FilePath) (json : Json) (revision actor : String) : IO Unit := do
  let c : WarmConfig ← IO.ofExcept (fromJson? json)
  c.validate
  let fields ← IO.ofExcept json.getObj?
  let controlled : Option Bool ← IO.ofExcept ((fields.get? "controlledIntake").mapM fromJson?)
  if c.controllerTerm.isSome || controlled.getD false then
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

-- A configured reservation can wake a worker. A closed gate conveys
-- no dispatch permission. Contraction retains the Service, withdrawal
-- leaves a nonzero revision. The admission port also checks the pinned
-- registration, worker enrollment, claimant and launch policy.
private inductive RouteState where
  | disabled
  | dormant
  | serving
  deriving BEq

private def routeState (id : ExecutorDirectory.Identity) (r : Route)
    (gate : Option Hydra.Agent.WorkerInstance)
    (snapshot : ExecutorDirectory.Snapshot ExecutorDirectory.Address) : RouteState := Id.run do
  if snapshot.identity != id then return .disabled
  let role := ExecutorDirectory.Role.realization r.claimant
  match snapshot.lookup role with
  | none =>
    return if gate.isNone && snapshot.revision role == 0 then .dormant else .disabled
  | some entry =>
    if entry.draining || entry.route != ⟨r.host, r.port⟩ then return .disabled
    let some actor := gate | return .dormant
    return if entry.worker == actor then .serving else .disabled

private theorem withdrawn_disabled {id r gate snapshot}
    (gone : snapshot.lookup (.realization r.claimant) = none)
    (changed : snapshot.revision (.realization r.claimant) ≠ 0) :
    routeState id r gate snapshot = .disabled := by
  simp [routeState, gone, changed]

private theorem draining_disabled {id r gate snapshot entry}
    (present : snapshot.lookup (.realization r.claimant) = some entry)
    (draining : entry.draining = true) :
    routeState id r gate snapshot = .disabled := by
  unfold routeState
  split_ifs <;> simp_all

private theorem serving_iff {id r gate snapshot} :
    routeState id r gate snapshot = .serving ↔
      snapshot.identity = id ∧ ∃ entry, snapshot.lookup (.realization r.claimant) = some entry ∧
        entry.draining = false ∧ entry.route = ⟨r.host, r.port⟩ ∧ gate = some entry.worker := by
  cases h : snapshot.lookup (.realization r.claimant) <;> cases gate <;>
    simp [routeState, h] <;> split_ifs <;> simp_all <;> grind

-- A failed offer does not release the duty to visit existing holds.
-- Returning an error never implies that neither pass made progress.
private def runBoth (admit : IO Unit) (visit : Bool → IO Unit) : IO Unit := do
  match ← admit.toBaseIO with
  | .ok () => visit false
  | .error cause =>
    match ← (visit true).toBaseIO with
    | .ok () => throw cause
    | .error other => throw (IO.userError s!"admission: {cause}\nheld visit: {other}")

private theorem runBoth_admission_error {admit : IO Unit} {visit : Bool → IO Unit}
    {s u t cause} (failed : admit s = .error cause u) (visited : visit true u = .ok () t) :
    runBoth admit visit s = .error cause t := by
  have outcome (x : IO Unit) (k : Except IO.Error Unit → IO Unit) (w : ST.Internal.Void IO.RealWorld) :
      (liftM x.toBaseIO >>= k) w = (match x w with
        | .ok a v => k (.ok a) v
        | .error e v => k (.error e) v) := by
    change (match (x.toBaseIO.toEIO : IO _) w with
      | .ok result v => k result v
      | .error cause v => EST.Out.error cause v) = _
    unfold BaseIO.toEIO EIO.toBaseIO
    cases x w <;> rfl
  simp only [runBoth, outcome, failed, visited]
  rfl

private def runWarm (c : WarmConfig) (psql nixStore : System.FilePath)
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

-- One fixed unit owns the entire one-claimant fleet and its directory.
-- Keep operator intent separate from the immutable installation. Change
-- the protected intent file only while every reconciler is fenced.
private structure HostConfig extends WarmConfig where
  actuator : WarmPool.Systemd.Config
  ss : System.FilePath
  deriving FromJson

private def HostConfig.read (path : System.FilePath) : IO HostConfig := do
  let c : HostConfig ← IO.ofExcept ((Json.parse (← IO.FS.readFile path)).bind fromJson?)
  c.validate
  ManagedWarm.validateInventoryBatch c.realizationBatch
  unless c.claimants == #[c.route.claimant] && c.actuator.claimant == c.route.claimant &&
      c.controllerTerm.all (fun t => t.installation == c.actuator.installation) &&
      !c.actuator.installation.isEmpty && c.ss.isAbsolute do
    throw (IO.userError "expected one fixed managed host and claimant")
  let identity := (Lean.toJson [c.actuator.installation, c.history, c.wireHistory,
    c.scope, c.pool, c.route.host, toString c.route.port, c.profile]).compress
  return {c with actuator.installation := identity}

private def HostConfig.intent (c : HostConfig) : IO String := do
  let path := System.FilePath.mk (c.actuator.journal.toString ++ ".desired")
  unless (← path.symlinkMetadata).type == .file do throw (IO.userError "expected protected host intent")
  return (← IO.FS.readFile path).trimAscii.toString

private def HostConfig.desired (c : HostConfig) : IO Bool := do
  match ← c.intent with
  | "running" => return true
  | "stopped" => return false
  | _ => throw (IO.userError "expected running or stopped")

private def HostConfig.fleet (c : HostConfig) : WarmPool.Postgres.Config :=
  ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩

private def HostConfig.directoryId (c : HostConfig) : ExecutorDirectory.Identity :=
  ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩

private def HostConfig.controls (c : HostConfig) (psql nixStore : System.FilePath)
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
private def hostReply : WarmPool.Host.Decision → Option Bool × String
  | .pending => (none, "pending")
  | .start => (some true, "pending")
  | .running => (none, "running")
  | .absent => (none, "stopped")
  | .stop => (some false, "stopped")

private theorem hostReply_stopped {o desired actor s t decision effect}
    (run : WarmPool.Host.decide o desired actor s = .ok decision t)
    (reply : hostReply decision = (effect, "stopped")) :
    desired = false ∧ WarmPool.Host.Stopped o actor s t ∧
    effect = if actor.isSome then some false else none := by
  cases decision <;> simp [hostReply] at reply
  · obtain ⟨rfl, rfl, stopped⟩ := WarmPool.Host.absent run
    exact ⟨rfl, stopped, reply.symm⟩
  · obtain ⟨rfl, _, rfl, stopped⟩ := WarmPool.Host.stop run
    exact ⟨rfl, stopped, reply.symm⟩

open WarmPool.Postgres.Managed.Intake in
private def HostConfig.acquire (c : HostConfig) (psql : System.FilePath) :=
  let tx := (c.postgres.connection psql).transaction
  match c.controllerTerm with
  | none => WarmPool.Postgres.Managed.Intake.acquire tx c.fleet
  | some t => Lease.acquire tx c.fleet t

-- Only a separately authorized operator may install the handoff intent
-- and run these commands. Retain it until the exact positive receipt.
open WarmPool.Postgres.Managed.Intake in
private def handoff (c : HostConfig) (psql : System.FilePath)
    (expected holder : String) (confirm : Bool) : IO String :=
  WarmPool.Systemd.turn c.actuator expected fun _ => do
    let some t := c.controllerTerm | throw (IO.userError "missing managed holder assignment")
    let intent ← IO.ofExcept (Json.parse (← c.intent))
    let prior : Lease.Term ← IO.ofExcept (intent.getObjValAs? Lease.Term "fromTerm")
    let target ← IO.ofExcept (intent.getObjValAs? String "toHolder")
    unless prior == t && target == holder do throw (IO.userError "different managed handoff intent")
    let tx := (c.postgres.connection psql).transaction
    if !confirm then discard <| Lease.transfer tx c.fleet t holder
    unless ← Lease.confirmed tx c.fleet t holder do throw (IO.userError "unconfirmed managed handoff")
    return (none, (Lean.toJson (t.next holder)).compress)

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem parsed {x : Except String α} {s t : Token} {value : α}
    (ok : IO.ofExcept x s = .ok value t) : x = .ok value ∧ s = t := by
  cases x <;> cases ok
  exact ⟨rfl, rfl⟩

open WarmPool.Postgres.Managed.Intake.Lease in
private theorem sameTerm {a b : Term} (ok : (a == b) = true) : a = b := by
  cases a; cases b
  simpa [BEq.beq, instBEqTerm.beq] using ok

-- Invert the exact result returned for stdout. The operator owns the
-- mounted files. Neither interrupted command nor negative readback
-- grants permission to restore an ordinary host intent.
open WarmPool WarmPool.Postgres.Managed.Intake in
private theorem handoff_ok {c : HostConfig} {psql expected holder confirm s t result}
    (installed : c.actuator.claimant = c.route.claimant)
    (ok : handoff c psql expected holder confirm s = .ok result t) :
    let tx := (c.postgres.connection psql).transaction
    ∃ h a b d v u prior text p intent q w e,
      Systemd.LockChecked c.actuator s a ∧
      IO.FS.Handle.mk (System.FilePath.mk (c.actuator.journal.toString ++ ".lock")) .append a =
        .ok h b ∧ h.tryLock true b = .ok true d ∧
      Systemd.Comparison c.actuator expected v d u ∧ Systemd.encode v = expected ∧
      v.claimant = c.route.claimant ∧
      c.controllerTerm = some prior ∧ c.intent u = .ok text p ∧
      Json.parse text = .ok intent ∧
      intent.getObjValAs? Lease.Term "fromTerm" = .ok prior ∧
      intent.getObjValAs? String "toHolder" = .ok holder ∧
      (if confirm then p = q else Lease.Handoff tx c.fleet prior holder false p q) ∧
      Lease.Handoff tx c.fleet prior holder true q w ∧
      result = (Lean.toJson (prior.next holder)).compress ∧
      prior.number < (prior.next holder).number ∧
      Systemd.Applied c.actuator {v with owner := v.owner + 1} none w e ∧
      h.unlock e = .ok () t := by
  unfold handoff at ok
  obtain ⟨h, a, b, d, v, u, effect, w, e, checkedFile, file, lock, comparison, callback, applied, unlock⟩ :=
    Systemd.turn_ok ok
  cases mounted : c.controllerTerm with
  | none => rw [mounted] at callback; cases callback
  | some prior =>
    rw [mounted] at callback
    obtain ⟨text, p, read, rest⟩ := Hydra.EST.bind_ok.mp callback
    obtain ⟨intent, i, json, rest⟩ := Hydra.EST.bind_ok.mp rest
    obtain ⟨fromTerm, j, fromValue, rest⟩ := Hydra.EST.bind_ok.mp rest
    obtain ⟨target, k, toValue, rest⟩ := Hydra.EST.bind_ok.mp rest
    obtain ⟨decoded, rfl⟩ := parsed json
    obtain ⟨predecessor, rfl⟩ := parsed fromValue
    obtain ⟨successor, rfl⟩ := parsed toValue
    split at rest
    · rename_i valid
      obtain ⟨same, target_eq⟩ := Bool.and_eq_true_iff.mp valid
      obtain rfl := sameTerm same
      obtain rfl := LawfulBEq.eq_of_beq target_eq
      let tx := (c.postgres.connection psql).transaction
      let check : IO (Option Bool × String) := do
        unless ← Lease.confirmed tx c.fleet fromTerm target do
          throw (IO.userError "unconfirmed managed handoff")
        return (none, (Lean.toJson (fromTerm.next target)).compress)
      have ordered : ∃ q, (if confirm then p = q else Lease.Handoff tx c.fleet fromTerm target false p q) ∧
          check q = .ok (effect, result) w := by
        cases confirm
        · obtain ⟨_, q, issued, confirmed⟩ := Hydra.EST.bind_ok.mp rest
          obtain ⟨_, j, sent, unit⟩ := Hydra.EST.bind_ok.mp issued
          cases unit
          exact ⟨q, (Lease.transferred.mp sent).1, confirmed⟩
        · exact ⟨p, rfl, rest⟩
      obtain ⟨q, issued, confirmed⟩ := ordered
      unfold check at confirmed
      obtain ⟨yes, r, positive, reply⟩ := Hydra.EST.bind_ok.mp confirmed
      cases yes
      · cases reply
      cases reply
      exact ⟨h, a, b, d, v, u, fromTerm, text, p, intent, q, w, e, checkedFile, file, lock,
        comparison, comparison.version.1, comparison.version.2.2.trans installed,
        rfl, read, decoded, predecessor, successor, issued, Lease.positive.mp positive, rfl,
        Nat.lt_succ_self _, applied, unlock⟩
    · cases rest

-- Each invocation consumes the preceding host observation. Do not put
-- directory reads or writer enrollment before the protected comparison.
private def hostTurn (c : HostConfig) (psql nixStore : System.FilePath) (expected : String) :
    IO String :=
  WarmPool.Systemd.turn c.actuator expected fun observed => do
    let desired ← c.desired
    let owner ← c.acquire psql
    let directory ← ExecutorDirectory.Postgres.openWith owner.ordered c.directoryId
    return hostReply (← WarmPool.Host.decide (c.controls psql nixStore owner directory) desired observed.actor)

-- The executable composes both provider laws. The ledger's retirement
-- trigger and exclusive custody of this installation remain separate premises.
open WarmPool in
private theorem hostTurn_stopped {c : HostConfig} {psql nixStore expected s t}
    (installed : c.actuator.claimant = c.route.claimant)
    (ok : hostTurn c psql nixStore expected s = .ok "stopped" t) :
    ∃ h a b d v u p owner q directory r effect w e,
      Systemd.LockChecked c.actuator s a ∧
      IO.FS.Handle.mk (System.FilePath.mk (c.actuator.journal.toString ++ ".lock")) .append a =
        .ok h b ∧ h.tryLock true b = .ok true d ∧
      Systemd.Comparison c.actuator expected v d u ∧ Systemd.encode v = expected ∧
      v.claimant = c.route.claimant ∧
      c.desired u = .ok false p ∧
      (match c.controllerTerm with
       | none => Postgres.Managed.Intake.acquire (c.postgres.connection psql).transaction c.fleet p =
          .ok owner q
       | some term => Postgres.Managed.Intake.Lease.Enrollment
          (c.postgres.connection psql).transaction c.fleet term owner p q) ∧
      ExecutorDirectory.Postgres.openWith owner.ordered c.directoryId q = .ok directory r ∧
      Host.Stopped (c.controls psql nixStore owner directory) v.actor r w ∧
      (match v.actor with
        | none => effect = none ∧
            Systemd.Applied c.actuator {v with owner := v.owner + 1} none w e
        | some _ => effect = some false ∧
            Systemd.Stopped c.actuator {v with owner := v.owner + 1} w e) ∧
      h.unlock e = .ok () t := by
  unfold hostTurn at ok
  obtain ⟨h, a, b, d, v, u, effect, w, e, checkedFile, file, lock, comparison, callback, applied, unlock⟩ :=
    Systemd.turn_ok ok
  obtain ⟨desired, p, intent, acquired⟩ := Hydra.EST.bind_ok.mp callback
  obtain ⟨owner, q, epoch, registered⟩ := Hydra.EST.bind_ok.mp acquired
  obtain ⟨directory, r, opened, decision⟩ := Hydra.EST.bind_ok.mp registered
  obtain ⟨outcome, token, run, reply⟩ := Hydra.EST.bind_ok.mp decision
  change EST.Out.ok (hostReply outcome) _ = _ at reply
  injection reply with label same
  subst token
  obtain ⟨rfl, stopped, branch⟩ := hostReply_stopped run label
  refine ⟨h, a, b, d, v, u, p, owner, q, directory, r, effect, w, e, checkedFile, file, lock, comparison,
    comparison.version.1, comparison.version.2.2.trans installed, intent, ?_, opened, stopped, ?_, unlock⟩
  · unfold HostConfig.acquire at epoch
    cases assigned : c.controllerTerm <;> rw [assigned] at epoch
    · exact epoch
    · exact Postgres.Managed.Intake.Lease.acquired epoch
  cases live : v.actor with
  | none =>
    have no : effect = none := by simpa [live] using branch
    rw [no, live] at applied
    exact ⟨no, applied⟩
  | some actor =>
    have stop : effect = some false := by simpa [live] using branch
    rw [stop, live] at applied
    exact ⟨stop, applied.stopped (live := actor) rfl⟩

-- Serial passes never accumulate timer ticks. Stop during the pause or
-- after the in-flight pass has finished.
open Std.Async in
private def poll (label : String) (interval : Nat) (pass : IO Unit) : IO Unit := do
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
      try pass
      catch cause => IO.eprintln s!"hydra-scheduler-postgres: {label}: {cause}"
      let delay ← (Selector.sleep (.ofNat interval)).block
      if ← (Selectable.one (stop.push (.case delay fun () => pure false))).block then return
  finally
    terminate.stop
    interrupt.stop

-- One serial driver per independently supervised history. Reopen on
-- every pass. Neither a slow pass nor its failures enqueue timer ticks.
private def pollWarm (c : WarmConfig) (config : AdmissionConfig) (psql nixStore : System.FilePath)
    (interval : Nat) : IO Unit := do
  c.validate
  unless 0 < interval && interval < UInt32.size && 0 < c.realizationBatch &&
      c.realizationBatch ≤ 1024 && 0 < config.admissionBatch && config.admissionBatch ≤ 256 &&
      !config.worker.trimAscii.isEmpty do
    throw (IO.userError "invalid managed warm worker, page bounds or positive uint32 poll interval")
  (c.postgres.connection psql).validate
  (config.registry.connection psql).validate
  poll "managed warm pass" interval (runWarm c psql nixStore (some config))

private def advertiseRoute (tx : Postgres.Transaction) (fleet : WarmPool.Postgres.Config) (r : Route) :
    IO (Option Hydra.Agent.WorkerInstance) :=
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩
  WarmPool.Postgres.Managed.advertise tx fleet r.claimant ⟨r.host, r.port⟩
    (Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint (fleet.route r.claimant))

-- The instance comes from the protected gate. The serving listener must
-- confirm that particular instance before the directory can change.
private def advertiseWarm (psql file : System.FilePath) (once : Bool) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let c : WarmConfig ← IO.ofExcept (fromJson? json)
  c.validate
  let fields ← IO.ofExcept json.getObj?
  let controlled : Option Bool ← IO.ofExcept ((fields.get? "controlledIntake").mapM fromJson?)
  if c.controllerTerm.isSome || controlled.getD false then
    throw (IO.userError "managed refresh requires the intake owner")
  let interval : Nat ← IO.ofExcept (fromJson? (fields.getD "interval" (Lean.toJson 1000)))
  unless 0 < interval && interval < UInt32.size do throw (IO.userError "invalid advertisement interval")
  let r := c.route
  let fleet : WarmPool.Postgres.Config :=
    ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩
  let service := c.postgres.connection psql
  service.validate
  let pass : IO Unit := do
    let changed ← advertiseRoute service.transaction fleet r
    if changed.isSome then IO.println "advertised"
    else if once then IO.println "unchanged"
  if once then pass else poll "managed warm advertisement" interval pass

private structure GroupConfig where
  groupedManaged : Bool
  reserveWhileCold : Option Bool := none
  project : String
  jobset : String
  managedWarmQueue : NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config
  routes : Array Route
  admissionBatch : Nat
  realizationBatch : Nat
  interval : Option Nat := none
  remotePlanner : Option Hydra.Scheduler.RemotePlanner := none
  deriving FromJson

private def GroupConfig.read (raw : Json) : Except String GroupConfig := do
  let c : GroupConfig ← fromJson? raw
  let check (j : Json) (fields : List String) : Except String Unit := do
    for (k, v) in (← j.getObj?).toList do
      unless fields.contains k && v != .null do throw s!"unsupported managed group field: {k}"
  check raw ["groupedManaged", "reserveWhileCold", "project", "jobset", "host", "port",
    "scalerElection", "managedWarmQueue", "routes", "admissionBatch", "realizationBatch",
    "interval", "remotePlanner"]
  let queue ← raw.getObjVal? "managedWarmQueue"
  check queue ["evaluator", "destination", "wireHistory", "scope", "evaluationPlacement", "rule"]
  check (← queue.getObjVal? "evaluator") ["registry", "ledger", "evaluationOrigin", "realizationOrigin",
    "ledgerHistory", "pool", "resourceLimits", "invocationRange"]
  check (← queue.getObjVal? "destination") ["registry", "ledger", "evaluationOrigin", "realizationOrigin",
    "ledgerHistory", "pool", "resourceLimits"]
  for route in (← (← raw.getObjVal? "routes").getArr?) do
    check route ["claimant", "host", "port", "timeoutMs"]
  let q := c.managedWarmQueue
  let d := q.destination
  unless c.groupedManaged && !c.project.isEmpty && !c.jobset.isEmpty &&
      0 < c.interval.getD 1000 && c.interval.getD 1000 < UInt32.size &&
      0 < c.admissionBatch && c.admissionBatch ≤ 256 &&
      d.registry.service == d.ledger.service && d.registry.serviceFile == d.ledger.serviceFile do
    throw "invalid grouped managed configuration"
  unless c.routes.size > 1 && c.routes.map (·.claimant) == q.rule.placements.map (·.claimant) &&
      c.routes.all (fun r => r.valid && Hydra.Transport.Grpc.validClientHost r.host) &&
      q.rule.storeDir == "/nix/store" && q.rule.originStore == "local" &&
      q.rule.placements.all (fun p => p.targetStore == "local" &&
        Hydra.Agent.LaunchDescriptor.validProfile p.profile) do
    throw "expected ordered live managed worker routes"
  discard <| NamedEvaluationMaterialization.PlacementSet.validate q.rule
  NamedPlacement.validate d.resourceLimits q.rule.storeDir q.rule.originStore
    q.rule.output q.rule.placements
  return c

private def groupOwner (tx : Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (nixStore : System.FilePath) (profile : String) (r : Route) : IO ManagedWarm.Owner := do
  let managed ← WarmPool.Postgres.Managed.reopen tx fleet r.claimant
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let launch : Hydra.Agent.LaunchScope.Scope :=
    ⟨profile, ⟨nixStore, "local"⟩, ⟨nixStore, "local"⟩, "/nix/store", #[]⟩
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨r.host, r.port.toUInt16, r.timeoutMs.getD 5000⟩
  let route := fleet.route r.claimant
  let serving := do
    let gate ← WarmPool.Postgres.Managed.admitted tx fleet r.claimant
    return if routeState id r gate (← directory.read) == .serving then gate else none
  let live : IO (Option Hydra.Agent.WorkerInstance) := do
    let some actor ← serving | return none
    unless ← Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint route actor do return none
    return if (← serving) == some actor then some actor else none
  return {
    writer := tx, pool := fleet.pool, limits := fleet.limits, store := managed.store
    claimant := r.claimant, scope := fleet.scope
    supports work := decide (Hydra.Agent.LaunchScope.acceptsRoute launch work)
    challenge := return (← live).isSome
    verify row := do
      let some actor ← live | throw (IO.userError "unconfirmed managed group actor")
      let h := ManagedObservation.dispatch row.call row.assignment
      match ← managed.journal.read h.key h.dispatch with
      | .unrecorded => pure ()
      | .claimed =>
        let some j := managed.journal.managed | throw (IO.userError "missing managed journal")
        let some claim ← j.read h.key h.dispatch | throw (IO.userError "missing managed claim")
        unless (← managed.readLaunchableAt route actor h.key h.dispatch claim.identity).isSome do
          throw (IO.userError "changed managed execution")
      | _ => throw (IO.userError "retired managed execution")
    transport := WorkerDispatch.ScopedTransport.viaGrpc (WorkerDispatch.ScopedTransport.endpointCall endpoint)
    accept handle bytes := (Hydra.Agent.NativeResult.read handle bytes .named).isSome }

private def GroupConfig.openLink (c : GroupConfig) (psql : System.FilePath) :
    IO (NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink × WarmPool.Postgres.Config) := do
  ManagedWarm.validateInventoryBatch c.realizationBatch
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let e ← q.evaluator.open psql #[scope] .ordinary
  let d ← q.destination.open psql #[] .managedWarm
  let writer := fixedWriter (q.destination.ledger.connection psql)
  let tx : Postgres.Transaction := fun sql ro => writer (WarmPool.Postgres.Managed.plainGuard ++ sql) ro
  let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
    ⟨⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩, ⟨tx, tx, d.config⟩,
      ⟨q.wireHistory, q.scope⟩, q.rule⟩
  let fleet : WarmPool.Postgres.Config :=
    ⟨d.config.pin.identity, q.wireHistory, d.config.pool, d.config.limits, q.scope,
      c.routes.map (·.claimant)⟩
  return (link, fleet)

-- Compare the complete installation before any publication. An unavailable
-- listener cannot suppress a later role. Each successful comparison stands
-- independently, even if another observer wins a concurrent directory write.
private def advertiseGroup (c : GroupConfig) (psql : System.FilePath) (once : Bool) : IO Unit := do
  let (link, fleet) ← c.openLink psql
  NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
  let mut failures := #[]
  for r in c.routes do
    match ← (advertiseRoute link.destination.writer fleet r).toBaseIO with
    | .ok changed =>
      if once || changed.isSome then
        IO.println s!"claimant {r.claimant}: {if changed.isSome then "advertised" else "unchanged"}"
    | .error err => failures := failures.push s!"claimant {r.claimant}: {err}"
  unless failures.isEmpty do throw (IO.userError (String.intercalate "\n" failures.toList))

private def groupRouteState (tx : Postgres.Transaction) (fleet : WarmPool.Postgres.Config)
    (r : Route) : IO RouteState := do
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let gate ← WarmPool.Postgres.Managed.admitted tx fleet r.claimant
  return routeState id r gate (← directory.read)

private def runGroup (c : GroupConfig) (psql nixStore : System.FilePath) : IO Unit := do
  let (link, fleet) ← c.openLink psql
  let d := link.destination
  let tx := d.writer
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let some first := c.routes[0]? | throw (IO.userError "missing managed group")
  let owners ← (c.routes.zip q.rule.placements).mapM fun (r, p) => groupOwner tx fleet nixStore p.profile r
  let routeOf (claimant : UInt64) : IO Route := do
    let some r := c.routes.find? (·.claimant == claimant)
      | throw (IO.userError "unconfigured managed group route")
    return r
  let cold := c.reserveWhileCold.getD false
  let g : DurableQueue.PostgresAdmission.ManagedWarm.Group := {
    writer := tx, config := d.config, history := q.wireHistory, scope := q.scope, rule := q.rule, owners
    verifyPolicy := NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
    authenticate := DurableQueue.PostgresAdmission.ManagedWarm.Group.authenticateTransfer
      link (NamedPlacement.encodeOffer d.config.limits) scope q.evaluationPlacement
    attach guarded := do
      let pool ← WarmPool.Postgres.Managed.reopen guarded fleet first.claimant
      return (pool.store, pool.capacity)
    admissible := if cold then some fun claimant => do
      return (← groupRouteState tx fleet (← routeOf claimant)) != .disabled
      else none
    deferCold := if cold then some fun claimant => do
      return (← groupRouteState tx fleet (← routeOf claimant)) == .dormant
      else none }
  g.verify c.realizationBatch
  runBoth (do
    let adviser ← c.remotePlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
    g.admit c.admissionBatch (fun snapshot => do
      if let some request := adviser then
        unless snapshot.requests.isEmpty do return ← request snapshot
      return snapshot.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause))
    fun _ => g.visitPage c.realizationBatch

private structure SharedLaneConfig where
  project : String
  jobset : String
  managedWarmQueue : NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config
  deriving FromJson

private structure SharedGroupConfig where
  groupedManaged : Bool
  reserveWhileCold : Option Bool := none
  lanes : Array SharedLaneConfig
  routes : Array Route
  admissionBatch : Nat
  realizationBatch : Nat
  interval : Option Nat := none
  remotePlanner : Option Hydra.Scheduler.RemotePlanner := none
  deriving FromJson

private def SharedGroupConfig.read (raw : Json) : Except String SharedGroupConfig := do
  let c : SharedGroupConfig ← fromJson? raw
  let check (j : Json) (fields : List String) : Except String Unit := do
    for (k, v) in (← j.getObj?).toList do
      unless fields.contains k && v != .null do throw s!"unsupported shared managed group field: {k}"
  check raw ["groupedManaged", "reserveWhileCold", "lanes", "routes", "admissionBatch",
    "realizationBatch", "interval", "remotePlanner"]
  unless c.groupedManaged && c.lanes.size ≥ 2 &&
      0 < c.interval.getD 1000 && c.interval.getD 1000 < UInt32.size &&
      0 < c.admissionBatch && c.admissionBatch ≤ 256 &&
      c.routes.size > 1 && c.routes.all (fun r => r.valid && Hydra.Transport.Grpc.validClientHost r.host) do
    throw "invalid shared grouped managed configuration"
  let claimants := c.routes.map (·.claimant)
  let some first := c.lanes[0]? | throw "missing shared group lane"
  let fq := first.managedWarmQueue
  let fd := fq.destination
  unless fd.registry.service == fd.ledger.service && fd.registry.serviceFile == fd.ledger.serviceFile do
    throw "shared grouped destination requires co-located registry and ledger"
  let scopes := c.lanes.map fun l => (l.project, l.jobset)
  unless scopes.toList.eraseDups.length == scopes.size do
    throw "shared grouped lanes require distinct jobsets"
  let evalIds := c.lanes.map (·.managedWarmQueue.evaluator.ledgerHistory)
  unless evalIds.toList.eraseDups.length == evalIds.size do
    throw "shared grouped lanes require distinct evaluator ledgers"
  for lane in c.lanes do
    let q := lane.managedWarmQueue
    let d := q.destination
    unless !lane.project.isEmpty && !lane.jobset.isEmpty &&
        d.ledgerHistory == fd.ledgerHistory && d.evaluationOrigin == fd.evaluationOrigin &&
        d.realizationOrigin == fd.realizationOrigin && d.pool == fd.pool &&
        d.resourceLimits == fd.resourceLimits && d.registry.service == fd.registry.service &&
        d.registry.serviceFile == fd.registry.serviceFile && d.ledger.service == fd.ledger.service &&
        d.ledger.serviceFile == fd.ledger.serviceFile &&
        q.wireHistory == fq.wireHistory && q.scope == fq.scope &&
        q.rule.placements.map (·.claimant) == claimants &&
        q.rule.storeDir == "/nix/store" && q.rule.originStore == "local" &&
        q.rule.placements.all (fun p => p.targetStore == "local" &&
          Hydra.Agent.LaunchDescriptor.validProfile p.profile) do
      throw "shared grouped lanes must bind to the exact same destination fleet and route order"
    discard <| NamedEvaluationMaterialization.PlacementSet.validate q.rule
    NamedPlacement.validate d.resourceLimits q.rule.storeDir q.rule.originStore
      q.rule.output q.rule.placements
  return c

private def runSharedGroup (c : SharedGroupConfig) (psql nixStore : System.FilePath) : IO Unit := do
  ManagedWarm.validateInventoryBatch c.realizationBatch
  let some firstLane := c.lanes[0]? | throw (IO.userError "missing shared group lane")
  let fq := firstLane.managedWarmQueue
  let dHist ← fq.destination.open psql #[] .managedWarm
  let writer := fixedWriter (fq.destination.ledger.connection psql)
  let tx : Postgres.Transaction := fun sql ro => writer (WarmPool.Postgres.Managed.plainGuard ++ sql) ro
  let claimants := c.routes.map (·.claimant)
  let fleet : WarmPool.Postgres.Config :=
    ⟨dHist.config.pin.identity, fq.wireHistory, dHist.config.pool, dHist.config.limits, fq.scope, claimants⟩
  let some firstClaimant := claimants[0]? | throw (IO.userError "missing shared group claimant")
  let owners ← (c.routes.zip fq.rule.placements).mapM fun (r, p) => groupOwner tx fleet nixStore p.profile r
  let routeOf (claimant : UInt64) : IO Route := do
    let some r := c.routes.find? (·.claimant == claimant)
      | throw (IO.userError "unconfigured managed group route")
    return r
  let lanes ← c.lanes.mapM fun lane => do
    let q := lane.managedWarmQueue
    let scope := (Lean.toJson (lane.project, lane.jobset)).compress
    let e ← q.evaluator.open psql #[scope] .ordinary
    let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
      ⟨⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩, ⟨tx, tx, dHist.config⟩,
        ⟨q.wireHistory, q.scope⟩, q.rule⟩
    return ({
      rule := q.rule
      policyBytes := NamedEvaluationMaterialization.Postgres.ScheduledObservation.groupPolicyBytes link
      verifyPolicy := NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
      authenticate := DurableQueue.PostgresAdmission.ManagedWarm.Group.authenticateTransfer
        link (NamedPlacement.encodeOffer dHist.config.limits) scope q.evaluationPlacement
    } : DurableQueue.PostgresAdmission.ManagedWarm.SharedLane)
  let cold := c.reserveWhileCold.getD false
  let shared : DurableQueue.PostgresAdmission.ManagedWarm.Shared := {
    writer := tx, config := dHist.config, history := fq.wireHistory, scope := fq.scope
    claimants, owners, lanes
    attach guarded := do
      let pool ← WarmPool.Postgres.Managed.reopen guarded fleet firstClaimant
      return (pool.store, pool.capacity)
    admissible := if cold then some fun claimant => do
      return (← groupRouteState tx fleet (← routeOf claimant)) != .disabled
      else none
    deferCold := if cold then some fun claimant => do
      return (← groupRouteState tx fleet (← routeOf claimant)) == .dormant
      else none }
  shared.verify c.realizationBatch
  runBoth (do
    let adviser ← c.remotePlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
    shared.admit c.admissionBatch (fun snapshot => do
      if let some request := adviser then
        unless snapshot.requests.isEmpty do return ← request snapshot
      return snapshot.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause))
    fun _ => shared.visitPage c.realizationBatch

private def replanUnusedGroup (c : GroupConfig) (psql : System.FilePath)
    (triggerId : String) (targetClaimant : UInt64) (fallback : Option UInt64) : IO Unit := do
  let (link, fleet) ← c.openLink psql
  let d := link.destination
  let tx := d.writer
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse q.rule.authority)
  let some (_, some (item, key)) ← NamedEvaluationMaterialization.Postgres.ScheduledObservation.inspectGroup
      link (NamedPlacement.encodeOffer d.config.limits) scope triggerId.toUTF8 q.evaluationPlacement id
    | throw (IO.userError "missing grouped realization for trigger")
  let routeOf (claimant : UInt64) : IO Route := do
    let some r := c.routes.find? (·.claimant == claimant)
      | throw (IO.userError "unconfigured managed group route")
    return r
  let cold := c.reserveWhileCold.getD false
  let admissible : UInt64 → IO Bool := fun claimant => do
    let state ← groupRouteState tx fleet (← routeOf claimant)
    return if cold then state != .disabled else state == .serving
  let openPool (claimant : UInt64) := do
    let pool ← WarmPool.Postgres.Managed.reopen tx fleet claimant
    return (pool.journal, pool.store)
  let outcome ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.retireAndReplan
    tx d.config q.wireHistory q.scope q.rule item key targetClaimant fallback admissible openPool
  match outcome with
  | .claimed => IO.println "claimed"
  | .retiredUnused => IO.println "retired-unused"
  | .replanned who op assign =>
    IO.println (Json.mkObj [("action", "replanned"), ("claimant", Lean.toJson (toString who)),
      ("operation", Lean.toJson (toString op)), ("assignment", Lean.toJson assign)]).compress


private def replanLostGroup (c : GroupConfig) (psql : System.FilePath) (triggerId : String)
    (targetClaimant : UInt64) (vanishedText : String) (fallback : Option UInt64) : IO Unit := do
  let vanishedActor ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse vanishedText)
  let evidence := s!"pod-terminated:{vanishedActor.text}"
  let q := c.managedWarmQueue
  let scope := (Lean.toJson (c.project, c.jobset)).compress
  let e ← q.evaluator.open psql #[scope] .ordinary
  let d ← q.destination.open psql #[] .managedWarm
  let tx := (q.destination.ledger.connection psql).transaction
  let claimants := q.rule.placements.map (·.claimant)
  let fleet : WarmPool.Postgres.Config :=
    ⟨q.destination.ledgerHistory, q.wireHistory, q.destination.pool,
      q.destination.resourceLimits, q.scope, claimants⟩
  let readOnly := fun (read : String → IO String) (sql : String) (ro : Bool) => do
    unless ro do throw (IO.userError "write during claimed-loss replanning observation")
    read sql
  let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
    ⟨⟨readOnly e.source, readOnly e.ledger, e.config⟩, ⟨tx, tx, d.config⟩, ⟨q.wireHistory, q.scope⟩, q.rule⟩
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse q.rule.authority)
  let some (_, some (item, key)) ← NamedEvaluationMaterialization.Postgres.ScheduledObservation.inspectGroup
      link (NamedPlacement.encodeOffer d.config.limits) scope triggerId.toUTF8 q.evaluationPlacement id
    | throw (IO.userError "missing grouped realization for trigger")
  let routeOf (claimant : UInt64) : IO Route := do
    let some r := c.routes.find? (·.claimant == claimant)
      | throw (IO.userError "unconfigured managed group route")
    return r
  let cold := c.reserveWhileCold.getD false
  let admissible : UInt64 → IO Bool := fun claimant => do
    let state ← groupRouteState tx fleet (← routeOf claimant)
    return if cold then state != .disabled else state == .serving
  let openPool (claimant : UInt64) := do
    let pool ← WarmPool.Postgres.Managed.reopen tx fleet claimant
    return (pool.journal, pool.store, pool.readInstance)
  let outcome ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.retireClaimedAndReplan
    tx d.config q.wireHistory q.scope q.rule item key targetClaimant vanishedActor evidence
    fallback admissible openPool
  match outcome with
  | .unrecorded => IO.println "unrecorded"
  | .wrongActor => throw (IO.userError "recorded launch belongs to a different worker instance")
  | .retiredClaimed => IO.println "retired-claimed"
  | .replanned who op assign =>
    IO.println (Json.mkObj [("action", "replanned"), ("claimant", Lean.toJson (toString who)),
      ("operation", Lean.toJson (toString op)), ("assignment", Lean.toJson assign)]).compress

private def usage :=
  "usage: hydra-scheduler-postgres (reconcile | execute-realizations | visit-managed-warm) CONFIG --once | schedule-managed-warm-group CONFIG [--once] | schedule-managed-warm-shared-group CONFIG [--once] | replan-unused-managed-warm-group CONFIG TRIGGER_ID CLAIMANT [FALLBACK_CLAIMANT] | replan-lost-managed-warm-group CONFIG TRIGGER_ID CLAIMANT VANISHED_ACTOR [FALLBACK_CLAIMANT] | schedule-managed-warm CONFIG [--once] | " ++
  "refresh-managed-warm CONFIG REVISION INSTANCE | advertise-managed-warm CONFIG [--once] | " ++
  "advertise-managed-warm-group CONFIG [--once] | " ++
  "(install-managed-host | inspect-managed-host) CONFIG | reconcile-managed-host CONFIG VERSION --once | " ++
  "(transfer-managed-host | confirm-managed-host) CONFIG VERSION NEXT_HOLDER"

def main : List String → IO UInt32
  | [_, _, _, "--help"] | [_, _, _, "-h"] => IO.println usage *> pure 0
  | [_, _, _, "install-managed-host", file] => do
    WarmPool.Systemd.install (← HostConfig.read file).actuator
    return 0
  | [_, _, _, "inspect-managed-host", file] => do
    IO.println (← WarmPool.Systemd.inspect (← HostConfig.read file).actuator)
    return 0
  | [psql, _, _, "transfer-managed-host", file, expected, holder] => do
    IO.println (← handoff (← HostConfig.read file) psql expected holder false)
    return 0
  | [psql, _, _, "confirm-managed-host", file, expected, holder] => do
    IO.println (← handoff (← HostConfig.read file) psql expected holder true)
    return 0
  | [psql, _, nixStore, "reconcile-managed-host", file, expected, "--once"] => do
    IO.println (← hostTurn (← HostConfig.read file) psql nixStore expected)
    return 0
  | [psql, _, _, "advertise-managed-warm", file] => advertiseWarm psql file false *> pure 0
  | [psql, _, _, "advertise-managed-warm", file, "--once"] => advertiseWarm psql file true *> pure 0
  | [psql, _, _, "refresh-managed-warm", file, revision, actor] => do
    refreshWarm psql (← IO.ofExcept (Json.parse (← IO.FS.readFile file))) revision actor
    IO.println "confirmed"
    return 0
  | [psql, _, _, "reconcile", file, "--once"] => do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    reconcile (← ReconcileConfig.read json) psql
    return 0
  | [psql, _, nixStore, "visit-managed-warm", file, "--once"] => do
    let config : WarmConfig ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
    ManagedWarm.validateInventoryBatch config.realizationBatch
    runWarm config psql nixStore none
    return 0
  | [psql, _, _, "advertise-managed-warm-group", file] => do
    let c ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= GroupConfig.read)
    poll "managed group advertisement" (c.interval.getD 1000) (advertiseGroup c psql false)
    return 0
  | [psql, _, _, "advertise-managed-warm-group", file, "--once"] => do
    let c ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= GroupConfig.read)
    advertiseGroup c psql true
    return 0
  | [psql, _, nixStore, "schedule-managed-warm-group", file] => do
    let c ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= GroupConfig.read)
    poll "managed group" (c.interval.getD 1000) (runGroup c psql nixStore)
    return 0
  | [psql, _, nixStore, "schedule-managed-warm-group", file, "--once"] => do
    let c ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= GroupConfig.read)
    runGroup c psql nixStore
    return 0
  | [psql, _, nixStore, "schedule-managed-warm-shared-group", file] => do
    let c ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= SharedGroupConfig.read)
    poll "managed shared group" (c.interval.getD 1000) (runSharedGroup c psql nixStore)
    return 0
  | [psql, _, nixStore, "schedule-managed-warm-shared-group", file, "--once"] => do
    let c ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= SharedGroupConfig.read)
    runSharedGroup c psql nixStore
    return 0
  | [psql, nix, nixStore, "schedule-managed-warm", file] => do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let fields ← IO.ofExcept json.getObj?
    let interval : Option Nat ← IO.ofExcept ((fields.get? "interval").mapM fromJson?)
    let c ← IO.ofExcept (fromJson? json)
    pollWarm c (← AdmissionConfig.read c json nix nixStore)
      psql nixStore (interval.getD 1000)
    return 0
  | [psql, nix, nixStore, "schedule-managed-warm", file, "--once"] => do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let c ← IO.ofExcept (fromJson? json)
    let config ← AdmissionConfig.read c json nix nixStore
    runWarm c psql nixStore (some config)
    if config.mode == .cold then IO.println "managed warm admission pass finished"
    else IO.println "managed warm admission and held visit finished"
    return 0
  | [psql, nix, nixStore, "execute-realizations", file, "--once"] => do
    let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
    run config psql nix nixStore
    return 0
  | [psql, _, _, "replan-unused-managed-warm-group", file, triggerId, claimant] => do
    let c ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= GroupConfig.read)
    let some who := claimant.toNat? | throw (IO.userError "invalid target claimant")
    replanUnusedGroup c psql triggerId who.toUInt64 none
    return 0
  | [psql, _, _, "replan-unused-managed-warm-group", file, triggerId, claimant, fallback] => do
    let c ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= GroupConfig.read)
    let some who := claimant.toNat? | throw (IO.userError "invalid target claimant")
    let some fb := fallback.toNat? | throw (IO.userError "invalid fallback claimant")
    replanUnusedGroup c psql triggerId who.toUInt64 (some fb.toUInt64)
    return 0
  | [psql, _, _, "replan-lost-managed-warm-group", file, triggerId, claimant, actor] => do
    let c ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= GroupConfig.read)
    let some who := claimant.toNat? | throw (IO.userError "invalid target claimant")
    replanLostGroup c psql triggerId who.toUInt64 actor none
    return 0
  | [psql, _, _, "replan-lost-managed-warm-group", file, triggerId, claimant, actor, fallback] => do
    let c ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= GroupConfig.read)
    let some who := claimant.toNat? | throw (IO.userError "invalid target claimant")
    let some fb := fallback.toNat? | throw (IO.userError "invalid fallback claimant")
    replanLostGroup c psql triggerId who.toUInt64 actor (some fb.toUInt64)
    return 0
  | _ => throw (IO.userError usage)
