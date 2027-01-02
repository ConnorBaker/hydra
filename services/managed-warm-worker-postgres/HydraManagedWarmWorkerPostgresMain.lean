module

import Grpc.Health
import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityPostgres.Managed
import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli
import HydraNixExecution.ManagedWarm.Config
import HydraSqlPostgres.Service
import HydraStore.DurablePublication
import HydraTransport.Grpc
import HydraWorkerRecovery.WorkerInstance
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraWorkerServer.Grpc

/-! Thin CLI entrypoint for `hydra-managed-warm-worker-postgres`. -/

open Lean (FromJson Json)
open Hydra Hydra.Agent Hydra.Agent.ExecutionAuthority Hydra.Agent.ManagedWarmWorker
open Hydra.Agent.LaunchScope.Preparation
open Hydra.Completion.ResourceReservation (Limit)

private structure Config where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  history : String
  wireHistory : String
  scope : String
  pool : String
  resourceLimits : Array Limit
  claimants : Array UInt64
  claimant : UInt64
  host : String
  port : Nat
  directory : System.FilePath
  launchScopes : Array LocalScope
  advertisedDerivationCaches : Json
  importAdvertisedSignatures : Bool := false
  publicationCache : Option Json := none
  deriving FromJson

private def Config.fleet (c : Config) : Controller.WarmPool.Postgres.Config :=
  ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩

private def Config.read (path : System.FilePath) : IO Config :=
  let allowed := #["postgres", "history", "wireHistory", "scope", "pool", "resourceLimits",
    "claimants", "claimant", "host", "port", "directory", "launchScopes", "advertisedDerivationCaches",
    "importAdvertisedSignatures", "publicationCache"]
  Hydra.Cli.readJsonWith path fun json =>
    Hydra.Config.decodeStrictObj json allowed (fun fields =>
      let scopesCheck := Hydra.Config.fieldWith fields "launchScopes" fun arr =>
        Hydra.Config.decodeArray arr
          (Hydra.Config.onlyFieldsJson · #["key", "systems"] (s!"unexpected managed warm launch scope field {·}"))
      let pubCheck := Hydra.Config.Validate.guard (fields.get? "publicationCache" != some .null)
        "publicationCache cannot be null; omit it to disable durable cache publication"
      let sigCheck := match fields.get? "importAdvertisedSignatures" with
        | none | some (.bool _) => .ok () | some _ => .fail "importAdvertisedSignatures must be a boolean"
      let configured := (fields.insertIfNew "advertisedDerivationCaches" (.mkObj [])).insertIfNew
        "importAdvertisedSignatures" false
      (scopesCheck *> pubCheck *> sigCheck *> Hydra.Config.Validate.ofExcept (Lean.fromJson? (α := Config) (.obj configured))).andThen fun c =>
        if c.importAdvertisedSignatures then
          match c.advertisedDerivationCaches.getObj? with
          | .ok caches => Hydra.Config.Validate.ensure (!caches.isEmpty)
              "importAdvertisedSignatures requires at least one advertisedDerivationCaches entry" c
          | .error err => .fail err
        else .ok c) (s!"unexpected managed warm worker field {·}")

private def openedRoute {route : NamedAuthority.Route}
    (_ : Controller.WarmPool.Postgres.Managed.ScopedPool route) : NamedAuthority.Route := route

private def instanceFromEnv : IO WorkerInstance := do
  let some stated ← IO.getEnv "HYDRA_WORKER_INSTANCE" | throw (IO.userError "managed warm worker requires HYDRA_WORKER_INSTANCE")
  IO.ofExcept (WorkerInstance.parse stated)

private structure Retirement extends handle : Control.DispatchHandle where
  history : String
  wireHistory : String
  scope : String
  workerInstance : String
  boundary : String
  occurrence : String
  deriving FromJson, Lean.ToJson

-- Never open a new Pod volume, provision a missing ledger binding, issue
-- work, or start the listener when recovering a supervisor's lost reply.
private def retire (tools : Tools) (file request : System.FilePath) : IO Unit := do
  let config ← Config.read file
  let actor ← instanceFromEnv
  let json ← Cli.parseJsonFile request
  let r : Retirement ← IO.ofExcept (Lean.fromJson? json)
  unless Lean.toJson r == json && r.history == config.history && r.wireHistory == config.wireHistory &&
      r.scope == config.scope && r.claimant == config.claimant && r.workerInstance == actor.text do
    throw (IO.userError "unmatched managed retirement request")
  let scopes ← loadScopes config.launchScopes config.advertisedDerivationCaches tools.nixStore
  let (work, _) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret r.descriptor)
  let some profile := scopeFor scopes work | throw (IO.userError "unmatched retirement selection")
  discard <| IO.ofExcept (LaunchScope.resolve profile.launch work)
  let physical ← ExecutionBoundary.Boundary.reopen config.directory
  unless physical.identity r.handle = ⟨r.boundary, r.occurrence⟩ do
    throw (IO.userError "unmatched execution boundary or occurrence")
  withSupervisorLock config.directory do
    let origin := some ("hydra_resource_reserved", r.wireHistory)
    physical.requireLedger origin
    let tx := (config.postgres.connection tools.psql).primaryTransaction
    let journal ← Controller.WarmPool.Postgres.Managed.retireUnentered tx config.fleet actor r.handle physical.preventEntry
    -- Cleanup can fail independently of physical settlement. Never withdraw
    -- a root before the original journal has confirmed permanent prevention.
    let cleanup := InputRetention.retry config.directory tools.nix profile (config.fleet.route r.claimant)
      r.history journal ⟨r.key, r.assignment⟩
    unless (← cleanup.toBaseIO).toOption == some .released do
      IO.eprintln "input release unconfirmed; check --retry-inputs"
    IO.println "entry prevented; release confirmed"

private def serve (tools : Tools) (file : System.FilePath) : IO Unit := do
  let config ← Config.read file
  unless [tools.psql, tools.nix, tools.nixStore, tools.manager, tools.executor, config.directory].all System.FilePath.isAbsolute do
    throw (IO.userError "managed warm worker requires absolute execution and tool paths")
  let (port, detachedHost) ← validateBind config.host config.port Hydra.Transport.Grpc.bindAddress? fun
    | .v4 a => if a.addr.toString == "0.0.0.0" then "127.0.0.1" else config.host
    | .v6 a => if a.addr.toString == "::" then "::1" else config.host
  let actor ← instanceFromEnv
  if let .scoped := tools.profile.manager then checkScopedManager tools.manager
  let publicationTarget ← config.publicationCache.mapM fun pubJson => do
    let target ← IO.ofExcept (Store.DurablePublication.Target.fromJsonStrict pubJson)
    discard <| target.publicKey tools.nix; return target
  let scopes ← loadScopes config.launchScopes config.advertisedDerivationCaches tools.nixStore
  let select := selectWork {} scopes (fun d => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret d)
  let resolve := fun d => do
    let some sel := select d | throw (IO.userError "managed warm worker scope or exact selection did not match")
    pure sel
  let reopenPool := Controller.WarmPool.Postgres.Managed.reopenScoped (config.postgres.connection tools.psql).transaction config.fleet config.claimant
  let (directory, reopenPool) ← if tools.profile = .pod then do
      let pool ← reopenPool
      pure (← podExecutionDirectory config.directory actor, pure pool)
    else
      discard <| ExecutionBoundary.Boundary.reopen config.directory; pure (config.directory, reopenPool)
  withSupervisorLock directory do
    let pool ← reopenPool
    let route := openedRoute pool
    let launch := NixExecutionBoundary.Admitted.Ledger.remoteNamed route.history route.scope route.claimant detachedHost config.port 5000
    let attachment ← NixExecutionBoundary.Admitted.openExecution ⟨directory, tools.nix, tools.manager, tools.executor, launch⟩ resolve actor tools.profile.manager
    let owner : InputRetention := ⟨directory, route.history, route.scope, attachment⟩
    let supervisor ← pool.openWorker actor (owner.managed tools.nix scopes)
    let worker := supervisor.worker.withLaunchCheck (preflightWithOptionalSigs config.importAdvertisedSignatures owner tools.nix scopes)
    let authority : Grpc.RouteAuthority := ⟨supervisor.verify *> pure (route.history, some route.scope), route.claimant⟩
    let base := _root_.Grpc.Health.register _root_.Grpc.Server.empty
    let server := Grpc.registerEvidenced base worker supervisor.read tools.nix
      (fun d => (select d).isSome) (some authority) .named (publicationTarget.map fun target _ bundle _ captured =>
        discard <| Store.DurablePublication.publish tools.nix bundle.client captured target)
    let server := Grpc.RouteCheck.registerInstance server worker.ledgerIdentity authority actor
    let adm := pool.admission
    let readback := { adm with
      claim := fun _ _ _ => pure .refused
      readLaunchable := fun req h occ => if tools.profile = .pod ∧ req ≠ actor then pure none else adm.readLaunchable req h occ }
    let server := NamedAuthority.ManagedAdmission.Grpc.register server readback
    let upkeep ← IO.asTask (Hydra.Agent.ManagedWarmWorker.reconcileManaged worker) (prio := .dedicated)
    try Hydra.Transport.Grpc.listenH2c { host := config.host, port } server.handlerFor
    finally IO.cancel upkeep; discard <| IO.wait upkeep

private def retryInputs (psql nix nixStore file : System.FilePath) (profile request generation assignment : String) : IO Unit := do
  let (request, generation, assignment) := (← coordinate request, ← coordinate generation, ← coordinate assignment)
  unless request < UInt64.size && generation < UInt64.size do throw (IO.userError "occurrence key exceeds UInt64")
  let config ← Config.read file
  let some selected := (← loadScopes config.launchScopes config.advertisedDerivationCaches nixStore)[profile]?
    | throw (IO.userError "unknown managed launch profile")
  let pool ← Controller.WarmPool.Postgres.Managed.reopen (config.postgres.connection psql).transaction config.fleet config.claimant
  match ← InputRetention.retry config.directory nix selected (config.fleet.route config.claimant) config.history pool.journal ⟨⟨request.toUInt64, generation.toUInt64⟩, assignment⟩ with
  | .released => IO.println "input release confirmed"
  | .busy => throw (IO.userError "input registry busy")
  | .missing => throw (IO.userError "missing input binding")
  | .mismatch => throw (IO.userError "input attachment mismatch")

public def main (args : List String) : IO UInt32 := do
  let (profile, rest) : Profile × List String := match args with
    | "--scoped" :: rest => (.local, rest) | "--pod" :: rest => (.pod, rest) | rest => (.systemd, rest)
  let usageText := usage profile
  let parse := fun
    | [psql, nix, nixStore, _, _, cfg, "--retry-inputs", scope, req, gen, assign] =>
      if profile = .pod then Hydra.Cli.failUsage usageText else .ok (retryInputs psql nix nixStore cfg scope req gen assign)
    | [psql, nix, nixStore, mgr, exec, cfg, "--retire-unentered", request] =>
      if profile = .pod then Hydra.Cli.failUsage usageText else
        .ok (retire ⟨psql, nix, nixStore, mgr, exec, profile⟩ cfg request)
    | [psql, nix, nixStore, mgr, exec, cfg] => .ok (serve ⟨psql, nix, nixStore, mgr, exec, profile⟩ cfg)
    | _ => Hydra.Cli.failUsage usageText
  match Hydra.Cli.parseWrappedHelpAt 5 usageText usageText parse rest with
  | .ok (.help text) => IO.println text *> pure 0
  | .ok (.parsed cmd) =>
    try
      cmd
      pure 0
    finally Hydra.Sql.Postgres.closePool
  | .error err => Hydra.Cli.exitError err
