module

public import HydraElasticityPostgres.Managed.Intake
public import HydraElasticitySchedulerPostgres.GroupFleet.Config
public import HydraElasticitySchedulerPostgres.GroupFleet.Runtime
public import HydraElasticitySchedulerPostgres.WarmPool.PostgresHost
public import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public import HydraElasticitySystemd.WarmPool
public import HydraFoundation.Cli
public import HydraFoundation.Config
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraSqlApi.Contention
public import HydraSqlPostgres.Service
public import HydraWorkerRecovery.TerminationEvidence

/-! Command dispatch, polling loops, and warm-route lifecycle runners for
`hydra-scheduler-postgres`. -/

@[expose] public section

namespace Hydra.Controller.SchedulerPostgresHost.GroupFleet

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Hydra.Controller.SchedulerPostgresHost
open Lean (FromJson Json fromJson?)

def isContentionError (cause : IO.Error) : Bool :=
  if DurableQueue.RegistrationAdmission.isOptimisticContention cause ||
      Hydra.Sql.isSerializationOrDeadlock cause.toString then
    true
  else
    let msg := cause.toString
    msg.contains "managed directory comparison failed" ||
    msg.contains "directory revision"

def poll (label : String) (interval : Nat) (pass : IO Unit) : IO Unit :=
  Hydra.Cli.pollUnitWithSignals interval pass fun cause =>
    if isContentionError cause then
      IO.eprintln s!"hydra-scheduler-postgres: {label}: optimistic contention (retrying next pass): {cause}"
    else
      IO.eprintln s!"hydra-scheduler-postgres: {label}: {cause}"

def runMode (label : String) (interval : Option Nat) (once : Bool) (pass : IO Unit) : IO Unit :=
  if once then pass else poll label (interval.getD 1000) pass

def pollWarm (c : WarmConfig) (config : AdmissionConfig) (psql nixStore : System.FilePath)
    (interval : Nat) : IO Unit := do
  c.validate
  unless 0 < interval && interval < UInt32.size && 0 < c.realizationBatch &&
      c.realizationBatch ≤ 1024 && 0 < config.admissionBatch && config.admissionBatch ≤ 256 &&
      !config.worker.trimAscii.isEmpty do
    throw (IO.userError "invalid managed warm worker, page bounds or positive uint32 poll interval")
  (c.postgres.connection psql).validate
  (config.registry.connection psql).validate
  poll "managed warm pass" interval (runWarm c psql nixStore (some config))

def advertiseWarm (psql file : System.FilePath) (once : Bool) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile file
  let (c, controlled, interval) ← IO.ofExcept <| Hydra.Config.decodeObj json fun fields =>
    (fun c controlled interval => (c, controlled, interval)) <$>
      Hydra.Config.Validate.ofExcept (fromJson? (α := WarmConfig) json) <*>
      Hydra.Config.fieldD fields "controlledIntake" false <*>
      Hydra.Config.fieldD fields "interval" 1000
  c.validate
  if c.controllerTerm.isSome || controlled then
    throw (IO.userError "managed refresh requires the intake owner")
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

inductive LostEvidenceSpec where
  | podDefault
  | host (provider instanceId proof : String)
  | raw (evidence : String)

def replanLostGroupM (triggerId : String) (targetClaimant : UInt64)
    (vanishedText : String) (spec : LostEvidenceSpec) (fallback : Option UInt64) :
    ReaderT GroupEnv IO Unit := fun env => do
  let vanishedActor ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse vanishedText)
  let ev ← IO.ofExcept <| match spec with
    | .podDefault => .ok (Hydra.Agent.TerminationEvidence.podTerminated vanishedActor)
    | .host provider inst proof =>
      Hydra.Agent.TerminationEvidence.parseFor vanishedActor
        s!"host-terminated:{provider}:{inst}:{vanishedActor.text}:{proof}"
    | .raw rawEvidence =>
      Hydra.Agent.TerminationEvidence.parseFor vanishedActor rawEvidence
  runGroupReplan env false triggerId fun tx cfg rule hist scope item key admissible fleet => do
    let openPool (claimant : UInt64) := do
      let pool ← WarmPool.Postgres.Managed.reopen tx fleet claimant
      return (pool.journal, pool.store, pool.readInstance)
    match ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.retireClaimedAndReplan
        tx cfg hist scope rule item key targetClaimant vanishedActor ev.render
        fallback admissible openPool (some fleet.claimants) with
    | .unrecorded => IO.println "unrecorded"
    | .wrongActor => throw (IO.userError "recorded launch belongs to a different worker instance")
    | .retiredClaimed => IO.println "retired-claimed"
    | .replanned who op assign => printReplanned who op assign

inductive SchedulerPostgresCommand where
  | installHost (file : System.FilePath)
  | inspectHost (file : System.FilePath)
  | inspectHostGroup (psql : String) (file : System.FilePath)
  | reconcileHostGroup (psql : String) (file : System.FilePath)
  | registerHostGroup (psql : String) (file : System.FilePath) (claimant : UInt64)
      (actor : String) (advertiseDirectory : Bool)
  | activateHostGroupFile (psql : String) (file bindingFile : System.FilePath)
  | activateHostGroupInline (psql : String) (file : System.FilePath) (claimant : UInt64)
      (actor host : String) (port generation directoryRevision : Nat) (activationToken : String)
  | drainHostGroup (psql : String) (file : System.FilePath) (claimant : UInt64)
  | recoverPrejoinHost (psql : String) (file : System.FilePath) (claimant : UInt64)
      (mode evidence : String) (neverAdmitted : Bool) (fallback : Option UInt64)
  | transferHost (psql file expected holder : String) (confirm : Bool)
  | reconcileHost (psql nixStore file expected : String)
  | advertiseWarm (psql file : System.FilePath) (once : Bool)
  | refreshWarm (psql file revision actor : String)
  | reconcile (psql file : System.FilePath)
  | visitWarm (psql nixStore file : System.FilePath)
  | advertiseGroup (psql file : System.FilePath) (once : Bool)
  | scheduleGroup (psql nixStore file : System.FilePath) (once : Bool)
  | scheduleSharedGroup (psql nixStore file : System.FilePath) (once : Bool)
  | scheduleWarm (psql nix nixStore file : System.FilePath) (once : Bool)
  | executeRealizations (psql nix nixStore file : System.FilePath)
  | inspectAssignment (psql file triggerId : String)
  | replanUnused (psql file triggerId : String) (claimant : UInt64) (fallback : Option UInt64)
      (requireReplacement : Bool)
  | replanQuiesced (psql file triggerId : String) (claimant fallback : UInt64)
  | replanLost (psql file triggerId : String) (claimant : UInt64) (actor : String)
      (spec : LostEvidenceSpec) (fallback : Option UInt64)

def executeCommand : SchedulerPostgresCommand → IO Unit
  | .installHost file => do WarmPool.Systemd.install (← HostConfig.read file).actuator
  | .inspectHost file => do IO.println (← WarmPool.Systemd.inspect (← HostConfig.read file).actuator)
  | .inspectHostGroup psql file => do
    IO.println (← SchedulerPostgresHost.Group.inspectGroup psql (← Hydra.Cli.readJsonFile file))
  | .reconcileHostGroup psql file => do
    IO.println (← SchedulerPostgresHost.Group.runGroupElection psql (← Hydra.Cli.readJsonFile file))
  | .registerHostGroup psql file claimant actor advertiseDirectory => do
    let parsed ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse actor)
    IO.println (← SchedulerPostgresHost.Group.registerGroupMember psql
      (← Hydra.Cli.readJsonFile file) claimant parsed advertiseDirectory)
  | .activateHostGroupFile psql file bindingFile => do
    let cfg : SchedulerPostgresHost.Group.GroupHostConfig ← Hydra.Cli.readJsonFile file
    let binding : SchedulerPostgresHost.Group.ActivationBinding ← Hydra.Cli.readJsonFile bindingFile
    IO.println (← SchedulerPostgresHost.Group.activateGroupMember psql cfg binding)
  | .activateHostGroupInline psql file claimant actor host port generation directoryRevision activationToken => do
    let parsed ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse actor)
    let cfg : SchedulerPostgresHost.Group.GroupHostConfig ← Hydra.Cli.readJsonFile file
    let binding : SchedulerPostgresHost.Group.ActivationBinding := {
      pool := cfg.pool, history := cfg.history, wireHistory := cfg.wireHistory, scope := cfg.scope
      claimant, actor := parsed, host, port, generation, directoryRevision, activationToken }
    IO.println (← SchedulerPostgresHost.Group.activateGroupMember psql cfg binding)
  | .drainHostGroup psql file claimant => do
    IO.println (← SchedulerPostgresHost.Group.drainGroupMember psql (← Hydra.Cli.readJsonFile file) claimant)
  | .recoverPrejoinHost psql file claimant mode evidence neverAdmitted fallback => do
    IO.println (← SchedulerPostgresHost.Group.recoverPrejoinHost psql
      (← Hydra.Cli.readJsonFile file) claimant mode evidence neverAdmitted fallback)
  | .transferHost psql file expected holder confirm => do
    IO.println (← handoff (← HostConfig.read file) psql expected holder confirm)
  | .reconcileHost psql nixStore file expected => do
    IO.println (← hostTurn (← HostConfig.read file) psql nixStore expected)
  | .advertiseWarm psql file once => advertiseWarm psql file once
  | .refreshWarm psql file revision actor => do
    refreshWarm psql (← Hydra.Cli.parseJsonFile file) revision actor
    IO.println "confirmed"
  | .reconcile psql file => do
    reconcile (← ReconcileConfig.read (← Hydra.Cli.parseJsonFile file)) psql
  | .visitWarm psql nixStore file => do
    let config : WarmConfig ← Hydra.Cli.readJsonFile file
    Postgres.ManagedWarm.validateInventoryBatch config.realizationBatch
    runWarm config psql nixStore none
  | .advertiseGroup psql file once => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    let env : GroupEnv := ⟨c, psql⟩
    if once then (advertiseGroupM true).run env
    else runMode "managed group advertisement" c.interval false ((advertiseGroupM false).run env)
  | .scheduleGroup psql nixStore file once => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    runMode "managed group" c.interval once <|
      runGroupFleet psql nixStore #[⟨c.project, c.jobset, c.managedWarmQueue⟩]
        c.routes (c.reserveWhileCold.getD false) c.admissionBatch c.realizationBatch c.remotePlanner
        c.workerActivationBarrier
  | .scheduleSharedGroup psql nixStore file once => do
    let c ← Hydra.Cli.readJsonWith file SharedGroupConfig.read
    runMode "managed shared group" c.interval once <|
      runGroupFleet psql nixStore c.lanes c.routes
        (c.reserveWhileCold.getD false) c.admissionBatch c.realizationBatch c.remotePlanner
        c.workerActivationBarrier
  | .scheduleWarm psql nix nixStore file once => do
    let json ← Hydra.Cli.parseJsonFile file
    let c : WarmConfig ← IO.ofExcept (fromJson? json)
    let config ← AdmissionConfig.read c json nix nixStore
    if once then
      runWarm c psql nixStore (some config)
      if config.mode == .cold then IO.println "managed warm admission pass finished"
      else IO.println "managed warm admission and held visit finished"
    else
      let interval ← IO.ofExcept <| Hydra.Config.decodeObj json (Hydra.Config.fieldD · "interval" 1000)
      pollWarm c config psql nixStore interval
  | .executeRealizations psql nix nixStore file => do
    run (← Hydra.Cli.readJsonFile file) psql nix nixStore
  | .inspectAssignment psql file triggerId => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    (inspectAssignmentGroupM triggerId).run ⟨c, psql⟩
  | .replanUnused psql file triggerId who fb reqRepl => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    (replanUnusedGroupConditionalM triggerId who fb reqRepl).run ⟨c, psql⟩
  | .replanQuiesced psql file triggerId who fb => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    (replanQuiescedGroupM triggerId who fb).run ⟨c, psql⟩
  | .replanLost psql file triggerId who actor spec fb => do
    let c ← Hydra.Cli.readJsonWith file GroupConfig.read
    (replanLostGroupM triggerId who actor spec fb).run ⟨c, psql⟩

def runMainWith (usage : String) (parseArgs : List String → Except String SchedulerPostgresCommand)
    (args : List String) : IO UInt32 :=
  Hydra.Cli.dispatchWrappedAt 3 usage parseArgs (fun cmd =>
    try
      executeCommand cmd
      pure 0
    catch cause =>
      if isContentionError cause then
        IO.eprintln s!"hydra-scheduler-postgres: optimistic contention: {cause}"
        pure 1
      else
        throw cause
    finally
      Hydra.Sql.Postgres.closePool) args

end Hydra.Controller.SchedulerPostgresHost.GroupFleet
