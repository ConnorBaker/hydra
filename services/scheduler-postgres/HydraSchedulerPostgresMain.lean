module

import HydraElasticityPostgres.Managed.Intake
import HydraElasticitySchedulerPostgres.GroupFleet.Config
import HydraElasticitySchedulerPostgres.GroupFleet.Runtime
import HydraElasticitySchedulerPostgres.WarmPool.PostgresHost
import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
import HydraElasticitySystemd.WarmPool
import HydraFoundation.Cli
import HydraFoundation.Config
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraSqlApi.Contention
import HydraSqlPostgres.Service
import HydraWorkerRecovery.TerminationEvidence

/-! Visit existing holds or schedule work on preconfigured authorities. Configuration
selects the owner and its services, never an individual job or grant. -/

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Hydra.Controller.SchedulerPostgresHost
open Hydra.Controller.SchedulerPostgresHost.GroupFleet
open Lean (FromJson Json fromJson?)

private def isContentionError (cause : IO.Error) : Bool :=
  if DurableQueue.RegistrationAdmission.isOptimisticContention cause ||
      Hydra.Sql.isSerializationOrDeadlock cause.toString then
    true
  else
    let msg := cause.toString
    msg.contains "managed directory comparison failed" ||
    msg.contains "directory revision"

-- Serial passes never accumulate timer ticks. Stop during the pause or
-- after the in-flight pass has finished.
private def poll (label : String) (interval : Nat) (pass : IO Unit) : IO Unit :=
  Hydra.Cli.pollUnitWithSignals interval pass fun cause =>
    if isContentionError cause then
      IO.eprintln s!"hydra-scheduler-postgres: {label}: optimistic contention (retrying next pass): {cause}"
    else
      IO.eprintln s!"hydra-scheduler-postgres: {label}: {cause}"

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

-- The instance comes from the protected gate. The serving listener must
-- confirm that particular instance before the directory can change.
private def advertiseWarm (psql file : System.FilePath) (once : Bool) : IO Unit := do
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

private inductive LostEvidenceSpec where
  | podDefault
  | host (provider instanceId proof : String)
  | raw (evidence : String)

private def replanLostGroupM (triggerId : String) (targetClaimant : UInt64)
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
  let evidence := ev.render
  runGroupReplan env false triggerId fun tx cfg rule hist scope item key admissible fleet => do
    let openPool (claimant : UInt64) := do
      let pool ← WarmPool.Postgres.Managed.reopen tx fleet claimant
      return (pool.journal, pool.store, pool.readInstance)
    match ← DurableQueue.PostgresAdmission.ManagedWarm.Replan.retireClaimedAndReplan
        tx cfg hist scope rule item key targetClaimant vanishedActor evidence
        fallback admissible openPool (some fleet.claimants) with
    | .unrecorded => IO.println "unrecorded"
    | .wrongActor => throw (IO.userError "recorded launch belongs to a different worker instance")
    | .retiredClaimed => IO.println "retired-claimed"
    | .replanned who op assign => printReplanned who op assign

private def usage :=
  "usage: hydra-scheduler-postgres (reconcile | execute-realizations | visit-managed-warm) CONFIG --once | schedule-managed-warm-group CONFIG [--once] | schedule-managed-warm-shared-group CONFIG [--once] | inspect-assignment-managed-warm-group CONFIG TRIGGER_ID | replan-unused-managed-warm-group CONFIG TRIGGER_ID CLAIMANT [FALLBACK_CLAIMANT] [--require-replacement] | replan-quiesced-managed-warm-group CONFIG TRIGGER_ID CLAIMANT FALLBACK_CLAIMANT | replan-lost-managed-warm-group CONFIG TRIGGER_ID CLAIMANT VANISHED_ACTOR [FALLBACK_CLAIMANT] [--host-termination PROVIDER INSTANCE PROOF | --termination-evidence RAW] | schedule-managed-warm CONFIG [--once] | " ++
  "refresh-managed-warm CONFIG REVISION INSTANCE | advertise-managed-warm CONFIG [--once] | " ++
  "advertise-managed-warm-group CONFIG [--once] | " ++
  "(install-managed-host | inspect-managed-host | inspect-managed-host-group) CONFIG | (reconcile-managed-host-group CONFIG --once) | (register-managed-host-group CONFIG CLAIMANT INVOCATION [--no-advertise] [--once]) | (activate-managed-host-group CONFIG (--binding BINDING_FILE | CLAIMANT INVOCATION HOST PORT GENERATION DIRECTORY_REVISION ACTIVATION_TOKEN) [--once]) | (drain-managed-host-group CONFIG CLAIMANT [--once]) | (recover-prejoin-managed-host CONFIG CLAIMANT (--host-termination PROVIDER INSTANCE PROOF | --never-admitted) [FALLBACK_CLAIMANT]) | reconcile-managed-host CONFIG VERSION --once | " ++
  "(transfer-managed-host | confirm-managed-host) CONFIG VERSION NEXT_HOLDER"

private inductive SchedulerPostgresCommand where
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

private def parseClaimant (label text : String) : Except String UInt64 :=
  match text.toNat? with
  | some n =>
    if h : n < UInt64.size ∧ toString n == text then .ok (UInt64.ofNatLT n h.1)
    else .error s!"invalid {label} claimant"
  | none => .error s!"invalid {label} claimant"

private def parseStrictNat (label text : String) : Except String Nat :=
  match text.toNat? with
  | some n =>
    if toString n == text then .ok n else .error s!"invalid {label}"
  | none => .error s!"invalid {label}"

private def parseLostTail : List String → Except String (LostEvidenceSpec × Option UInt64)
  | [] => .ok (.podDefault, none)
  | ["--host-termination", provider, inst, proof] => .ok (.host provider inst proof, none)
  | ["--host-termination", provider, inst, proof, fb] =>
    (.host provider inst proof, ·) <$> (some <$> parseClaimant "fallback" fb)
  | [fb, "--host-termination", provider, inst, proof] =>
    (.host provider inst proof, ·) <$> (some <$> parseClaimant "fallback" fb)
  | ["--termination-evidence", raw] => .ok (.raw raw, none)
  | ["--termination-evidence", raw, fb] =>
    (.raw raw, ·) <$> (some <$> parseClaimant "fallback" fb)
  | [fb, "--termination-evidence", raw] =>
    (.raw raw, ·) <$> (some <$> parseClaimant "fallback" fb)
  | [fb] => (.podDefault, ·) <$> (some <$> parseClaimant "fallback" fb)
  | _ => Hydra.Cli.failUsage usage

private def parseArgs : List String → Except String SchedulerPostgresCommand
  | psql :: nix :: nixStore :: cmd :: rest =>
    let optOnce (tail : List String) := Hydra.Cli.parseOptionalFlag usage "--once" tail
    match cmd, rest with
    | "install-managed-host", [file] => .ok (.installHost file)
    | "inspect-managed-host", [file] => .ok (.inspectHost file)
    | "inspect-managed-host-group", [file] => .ok (.inspectHostGroup psql file)
    | "reconcile-managed-host-group", [file, "--once"] => .ok (.reconcileHostGroup psql file)
    | "register-managed-host-group", [file, claimant, actor] =>
      (.registerHostGroup psql file · actor true) <$> parseClaimant "member" claimant
    | "register-managed-host-group", [file, claimant, actor, "--once"] =>
      (.registerHostGroup psql file · actor true) <$> parseClaimant "member" claimant
    | "register-managed-host-group", [file, claimant, actor, "--no-advertise"] =>
      (.registerHostGroup psql file · actor false) <$> parseClaimant "member" claimant
    | "register-managed-host-group", [file, claimant, actor, "--no-advertise", "--once"] =>
      (.registerHostGroup psql file · actor false) <$> parseClaimant "member" claimant
    | "activate-managed-host-group", [file, "--binding", bindingFile] =>
      .ok (.activateHostGroupFile psql file bindingFile)
    | "activate-managed-host-group", [file, "--binding", bindingFile, "--once"] =>
      .ok (.activateHostGroupFile psql file bindingFile)
    | "activate-managed-host-group", file :: claimant :: actor :: host :: port :: gen :: rev :: tok :: tail =>
      match tail with
      | [] | ["--once"] => do
        let c ← parseClaimant "member" claimant
        let p ← parseStrictNat "port" port
        let g ← parseStrictNat "generation" gen
        let r ← parseStrictNat "directoryRevision" rev
        return .activateHostGroupInline psql file c actor host p g r tok
      | _ => Hydra.Cli.failUsage usage
    | "drain-managed-host-group", [file, claimant] =>
      (.drainHostGroup psql file ·) <$> parseClaimant "member" claimant
    | "drain-managed-host-group", [file, claimant, "--once"] =>
      (.drainHostGroup psql file ·) <$> parseClaimant "member" claimant
    | "recover-prejoin-managed-host", [file, claimant, "--never-admitted"] =>
      (fun c => .recoverPrejoinHost psql file c "never-admitted" "never-admitted" true none) <$>
        parseClaimant "member" claimant
    | "recover-prejoin-managed-host", [file, claimant, "--never-admitted", fb] => do
      let c ← parseClaimant "member" claimant
      let f ← parseClaimant "fallback" fb
      return .recoverPrejoinHost psql file c "never-admitted" "never-admitted" true (some f)
    | "recover-prejoin-managed-host", [file, claimant, "--host-termination", provider, inst, proof] => do
      let c ← parseClaimant "member" claimant
      unless Hydra.Agent.validProvider provider && Hydra.Agent.validInstanceId inst &&
          Hydra.Agent.validProof proof do
        throw "invalid or non-termination host termination evidence"
      let ev := s!"host-terminated:{provider}:{inst}:claimant-{c}:{proof}"
      return .recoverPrejoinHost psql file c "host-termination" ev false none
    | "recover-prejoin-managed-host", [file, claimant, "--host-termination", provider, inst, proof, fb] => do
      let c ← parseClaimant "member" claimant
      let f ← parseClaimant "fallback" fb
      unless Hydra.Agent.validProvider provider && Hydra.Agent.validInstanceId inst &&
          Hydra.Agent.validProof proof do
        throw "invalid or non-termination host termination evidence"
      let ev := s!"host-terminated:{provider}:{inst}:claimant-{c}:{proof}"
      return .recoverPrejoinHost psql file c "host-termination" ev false (some f)
    | "transfer-managed-host", [file, expected, holder] =>
      .ok (.transferHost psql file expected holder false)
    | "confirm-managed-host", [file, expected, holder] =>
      .ok (.transferHost psql file expected holder true)
    | "reconcile-managed-host", [file, expected, "--once"] =>
      .ok (.reconcileHost psql nixStore file expected)
    | "advertise-managed-warm", file :: tail => (.advertiseWarm psql file ·) <$> optOnce tail
    | "refresh-managed-warm", [file, revision, actor] => .ok (.refreshWarm psql file revision actor)
    | "reconcile", [file, "--once"] => .ok (.reconcile psql file)
    | "visit-managed-warm", [file, "--once"] => .ok (.visitWarm psql nixStore file)
    | "advertise-managed-warm-group", file :: tail => (.advertiseGroup psql file ·) <$> optOnce tail
    | "schedule-managed-warm-group", file :: tail =>
      (.scheduleGroup psql nixStore file ·) <$> optOnce tail
    | "schedule-managed-warm-shared-group", file :: tail =>
      (.scheduleSharedGroup psql nixStore file ·) <$> optOnce tail
    | "schedule-managed-warm", file :: tail =>
      (.scheduleWarm psql nix nixStore file ·) <$> optOnce tail
    | "execute-realizations", [file, "--once"] => .ok (.executeRealizations psql nix nixStore file)
    | "inspect-assignment-managed-warm-group", [file, t] =>
      .ok (.inspectAssignment psql file t)
    | "replan-unused-managed-warm-group", file :: t :: c :: tail =>
      let parseUnusedTail : List String → Except String (Option UInt64 × Bool)
        | [] => .ok (none, false)
        | [fb] => do
          if fb.startsWith "--" then Hydra.Cli.failUsage usage
          return (some (← parseClaimant "fallback" fb), false)
        | [fb, "--require-replacement"] => do
          if fb.startsWith "--" then Hydra.Cli.failUsage usage
          return (some (← parseClaimant "fallback" fb), true)
        | _ => Hydra.Cli.failUsage usage
      do
        let target ← parseClaimant "target" c
        let (fb, reqRepl) ← parseUnusedTail tail
        return .replanUnused psql file t target fb reqRepl
    | "replan-quiesced-managed-warm-group", [file, t, c, fb] =>
      .replanQuiesced psql file t <$> parseClaimant "target" c <*> parseClaimant "fallback" fb
    | "replan-lost-managed-warm-group", file :: t :: c :: a :: tail =>
      let parsed := do
        let claimant ← parseClaimant "target" c
        let (spec, fb) ← parseLostTail tail
        return .replanLost psql file t claimant a spec fb
      parsed
    | _, _ => Hydra.Cli.failUsage usage
  | _ => Hydra.Cli.failUsage usage

private def runMode (label : String) (interval : Option Nat) (once : Bool) (pass : IO Unit) : IO Unit :=
  if once then pass else poll label (interval.getD 1000) pass

private def execute : SchedulerPostgresCommand → IO Unit
  | .installHost file => do WarmPool.Systemd.install (← HostConfig.read file).actuator
  | .inspectHost file => do IO.println (← WarmPool.Systemd.inspect (← HostConfig.read file).actuator)
  | .inspectHostGroup psql file => do
    IO.println (← SchedulerPostgresHost.Group.inspectGroup psql (← Hydra.Cli.readJsonFile file))
  | .reconcileHostGroup psql file => do
    IO.println (← SchedulerPostgresHost.Group.runGroupElection psql (← Hydra.Cli.readJsonFile file))
  | .registerHostGroup psql file claimant actor advertiseDirectory => do
    let parsed ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse actor)
    let cfg ← Hydra.Cli.readJsonFile file
    IO.println (← SchedulerPostgresHost.Group.registerGroupMember psql cfg claimant parsed advertiseDirectory)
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
    let cfg ← Hydra.Cli.readJsonFile file
    IO.println (← SchedulerPostgresHost.Group.drainGroupMember psql cfg claimant)
  | .recoverPrejoinHost psql file claimant mode evidence neverAdmitted fallback => do
    let cfg ← Hydra.Cli.readJsonFile file
    IO.println (← SchedulerPostgresHost.Group.recoverPrejoinHost psql cfg claimant mode evidence neverAdmitted fallback)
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

public def main : List String → IO UInt32 :=
  Hydra.Cli.dispatchWrappedAt 3 usage parseArgs fun cmd =>
    try
      execute cmd
      pure 0
    catch cause =>
      if isContentionError cause then
        IO.eprintln s!"hydra-scheduler-postgres: optimistic contention: {cause}"
        pure 1
      else
        throw cause
    finally
      Hydra.Sql.Postgres.closePool
