module

public import HydraAdmission.AdmissionLoop
public import HydraCompletionApi.ResourceReservation.Json
public import HydraCompletionPostgres.ResourceReserved
public import HydraQueue.Directory.ExecutorDirectory
public import HydraDirectoryPostgres.ExecutorDirectory
public import HydraElasticity.WarmPool.Host
public import HydraElasticitySystemd.WarmPool
public import HydraElasticityPostgres.Managed.Intake.Lease
public import HydraElasticityPostgres.Managed.Registration
public import HydraNixExecution.LaunchScope
public import HydraNixExecution.NativeResult
public import HydraPlacement.Snapshot
public import HydraPlacementRpc.RemotePlanner
public import HydraQueue.NamedRealizationConsumer.Route
public import HydraQueueNix.DurableQueue.RealizationEligibility
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
public import HydraSqlPostgres.Service
public import HydraTransport.Grpc
public import HydraWorkerRpc.Grpc.RouteCheck
public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraPlacementRpc.Grpc
public import HydraWorker.Control
import HydraFoundation.Config

@[expose] public section

namespace Hydra.Controller.SchedulerPostgresHost

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Lean (FromJson Json fromJson?)

-- A managed warm fleet has one named ledger, with independently pinned native
-- and wire histories. Never translate a claim into an ordinary slot here.
structure WarmConfig where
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

structure AdmissionSource where
  registry : Hydra.Sql.Postgres.ServiceTarget
  evaluationOrigin : String
  realizationOrigin : String
  worker : String
  admissionBatch : Nat

structure AdmissionFields extends AdmissionSource where
  controlledIntake : Option Bool := none
  reserveWhileCold : Option Bool := none
  remotePlanner : Option Hydra.Scheduler.RemotePlanner := none
  deriving FromJson

inductive IntakeMode where
  | live
  | cold
  | controlled
  deriving BEq

structure AdmissionConfig extends AdmissionSource where
  mode : IntakeMode
  eligibility : Option DurableQueue.RegistrationAdmission.Eligibility
  planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan)

-- The cursor advances over the whole considered page. Send every offer
-- to the configured adviser or fail before that advancement.
def AdmissionConfig.read (c : WarmConfig) (json : Json) (nix nixStore : System.FilePath) :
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

def WarmConfig.validate (c : WarmConfig) : IO Unit := do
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

-- A configured reservation can wake a worker. A closed gate conveys
-- no dispatch permission. Contraction retains the Service, withdrawal
-- leaves a nonzero revision. The admission port also checks the pinned
-- registration, worker enrollment, claimant and launch policy.
inductive RouteState where
  | disabled
  | dormant
  | serving
  deriving BEq

def routeState (id : ExecutorDirectory.Identity) (r : Route)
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

-- One fixed unit owns the entire one-claimant fleet and its directory.
-- Keep operator intent separate from the immutable installation. Change
-- the protected intent file only while every reconciler is fenced.
structure HostConfig extends WarmConfig where
  actuator : WarmPool.Systemd.Config
  ss : System.FilePath
  deriving FromJson

def HostConfig.read (path : System.FilePath) : IO HostConfig := do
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

def HostConfig.intent (c : HostConfig) : IO String := do
  let path := System.FilePath.mk (c.actuator.journal.toString ++ ".desired")
  unless (← path.symlinkMetadata).type == .file do throw (IO.userError "expected protected host intent")
  return (← IO.FS.readFile path).trimAscii.toString

def HostConfig.desired (c : HostConfig) : IO Bool := do
  match ← c.intent with
  | "running" => return true
  | "stopped" => return false
  | _ => throw (IO.userError "expected running or stopped")

def HostConfig.fleet (c : HostConfig) : WarmPool.Postgres.Config :=
  ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩

def HostConfig.directoryId (c : HostConfig) : ExecutorDirectory.Identity :=
  ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩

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
