module

public import HydraElasticitySchedulerPostgres.GroupFleet.Runtime
public import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public import HydraFoundation.Cli
public import HydraWorkerRecovery.TerminationEvidence

/-! Command dispatch, polling loops, and warm-route lifecycle runners for
`hydra-scheduler-postgres`. -/

@[expose] public section

namespace Hydra.Controller.SchedulerPostgresHost.GroupFleet

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Hydra.Controller.SchedulerPostgresHost
open Lean (FromJson Json fromJson?)

def isContentionError (cause : IO.Error) : Bool :=
  let msg := cause.toString
  DurableQueue.RegistrationAdmission.isOptimisticContention cause ||
    Hydra.Sql.isSerializationOrDeadlock msg || msg.contains "managed directory comparison failed" ||
    msg.contains "directory revision"

def poll (label : String) (interval : Nat) (pass : IO Unit) : IO Unit :=
  Hydra.Cli.pollUnitWithSignals interval pass fun cause =>
    let retry := if isContentionError cause then "optimistic contention (retrying next pass): " else ""
    IO.eprintln s!"hydra-scheduler-postgres: {label}: {retry}{cause}"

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
  let service := c.postgres.connection psql
  service.validate
  let pass : IO Unit := do
    let changed ← advertiseRoute service.transaction c.fleet c.route
    if changed.isSome then IO.println "advertised"
    else if once then IO.println "unchanged"
  runMode "managed warm advertisement" (some interval) once pass

def replanLostGroupM (triggerId : String) (targetClaimant : UInt64)
    (vanishedText : String) (spec : Option Hydra.Agent.TerminationEvidence.Spec)
    (fallback : Option UInt64) : ReaderT GroupEnv IO Unit := fun env => do
  let vanishedActor ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse vanishedText)
  let ev ← IO.ofExcept <| match spec with
    | none => .ok (Hydra.Agent.TerminationEvidence.podTerminated vanishedActor)
    | some s => s.resolveFor vanishedActor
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

def withGroup (psql file : System.FilePath) (act : ReaderT GroupEnv IO Unit) : IO Unit := do
  act.run ⟨← Hydra.Cli.readJsonWith file GroupConfig.read, psql⟩

def scheduleFleet (label : String) (psql nixStore : System.FilePath) (once : Bool) (c : SharedGroupConfig) : IO Unit :=
  runMode label c.interval once <| runGroupFleet psql nixStore c.lanes c.routes
    (c.reserveWhileCold.getD false) c.admissionBatch c.realizationBatch c.remotePlanner c.workerActivationBarrier

def installHost (file : System.FilePath) : IO Unit := do
  WarmPool.Systemd.install (← HostConfig.read file).actuator

def inspectHost (file : System.FilePath) : IO Unit := do
  IO.println (← WarmPool.Systemd.inspect (← HostConfig.read file).actuator)

def handoffFile (psql file : System.FilePath) (expected holder : String) (confirm : Bool) : IO Unit := do
  IO.println (← handoff (← HostConfig.read file) psql expected holder confirm)

def reconcileHost (psql nixStore file : System.FilePath) (expected : String) : IO Unit := do
  IO.println (← hostTurn (← HostConfig.read file) psql nixStore expected)

def readHostGroup (file : System.FilePath) : IO Group.GroupHostConfig :=
  Hydra.Cli.readJsonFile file

-- Specialize the action without duplicating the host-group decoder at each call.
@[inline] def reportHostGroup (file : System.FilePath) (act : Group.GroupHostConfig → IO Json) : IO Unit := do
  IO.println (← act (← readHostGroup file))

def registerHostGroup (psql file : System.FilePath) (claimant : UInt64) (actor : String)
    (advertiseDirectory : Bool) : IO Unit := do
  let parsed ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse actor)
  reportHostGroup file (Group.registerGroupMember psql · claimant parsed advertiseDirectory)

def activateHostGroupFile (psql file bindingFile : System.FilePath) : IO Unit := do
  let cfg ← readHostGroup file
  let binding ← Hydra.Cli.readJsonFile bindingFile
  IO.println (← Group.activateGroupMember psql cfg binding)

def activateHostGroupInline (psql file : System.FilePath) (claimant : UInt64) (actor host : String)
    (port generation directoryRevision : Nat) (activationToken : String) : IO Unit := do
  let parsed ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse actor)
  reportHostGroup file fun cfg => Group.activateGroupMember psql cfg {
    pool := cfg.pool, history := cfg.history, wireHistory := cfg.wireHistory, scope := cfg.scope
    claimant, actor := parsed, host, port, generation, directoryRevision, activationToken }

def refreshWarmFile (psql file : System.FilePath) (revision actor : String) : IO Unit := do
  refreshWarm psql (← Hydra.Cli.parseJsonFile file) revision actor
  IO.println "confirmed"

def reconcileFile (psql file : System.FilePath) : IO Unit := do
  reconcile (← ReconcileConfig.read (← Hydra.Cli.parseJsonFile file)) psql

def visitWarm (psql nixStore file : System.FilePath) : IO Unit := do
  let config : WarmConfig ← Hydra.Cli.readJsonFile file
  Postgres.ManagedWarm.validateInventoryBatch config.realizationBatch
  runWarm config psql nixStore none

def advertiseGroup (psql file : System.FilePath) (once : Bool) : IO Unit :=
  withGroup psql file fun env =>
    runMode "managed group advertisement" env.config.interval once ((advertiseGroupM once).run env)

def scheduleGroup (psql nixStore file : System.FilePath) (once : Bool) : IO Unit := do
  let c ← Hydra.Cli.readJsonWith file GroupConfig.read
  scheduleFleet "managed group" psql nixStore once (.ofSingle c)

def scheduleSharedGroup (psql nixStore file : System.FilePath) (once : Bool) : IO Unit := do
  scheduleFleet "managed shared group" psql nixStore once (← Hydra.Cli.readJsonWith file SharedGroupConfig.read)

def scheduleWarm (psql nix nixStore file : System.FilePath) (once : Bool) : IO Unit := do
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

def executeRealizations (psql nix nixStore file : System.FilePath) : IO Unit := do
  run (← Hydra.Cli.readJsonFile file) psql nix nixStore

def runCommand (action : IO Unit) : IO UInt32 :=
  try
    action
    pure 0
  catch cause =>
    unless isContentionError cause do throw cause
    Hydra.Cli.exitError s!"hydra-scheduler-postgres: optimistic contention: {cause}"
  finally
    Hydra.Sql.Postgres.closePool

end Hydra.Controller.SchedulerPostgresHost.GroupFleet
