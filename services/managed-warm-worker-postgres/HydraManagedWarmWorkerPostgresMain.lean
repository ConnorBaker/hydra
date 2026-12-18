import Grpc.Health
import HydraCompletionApi.ResourceReservation.Json
import HydraElasticityPostgres.Managed.Worker
import HydraNixExecution.LaunchScope.InputRetention
import HydraNixExecution.NixExecutionBoundary.Admitted
import HydraSqlPostgres.Service
import HydraStore.DurablePublication
import HydraTransport.Grpc
import HydraWorkerRecovery.WorkerInstance
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraWorkerServer.Grpc

/-! Serve one managed warm claimant and its detached admission reads using
the same protected PostgreSQL pool and the original local execution boundary. -/

open Lean (FromJson Json)
open Hydra Hydra.Agent Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Agent.LaunchScope.Preparation
open Hydra.Completion.ResourceReservation (Limit)

private structure LocalScope where
  key : String
  systems : Array String
  deriving FromJson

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
  publicationCache : Option Json := none
  deriving FromJson

private def Config.fleet (config : Config) : Controller.WarmPool.Postgres.Config :=
  ⟨config.history, config.wireHistory, config.pool, config.resourceLimits, config.scope, config.claimants⟩

private def Config.read (path : System.FilePath) : IO Config := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let allowed := ["postgres", "history", "wireHistory", "scope", "pool", "resourceLimits",
    "claimants", "claimant", "host", "port", "directory", "launchScopes", "advertisedDerivationCaches",
    "publicationCache"]
  for (key, _) in ← IO.ofExcept json.getObj? do
    unless allowed.contains key do throw (IO.userError s!"unexpected managed warm worker field {key}")
  for scope in ← IO.ofExcept (json.getObjValAs? (Array Json) "launchScopes") do
    for (key, _) in ← IO.ofExcept scope.getObj? do
      unless key == "key" || key == "systems" do
        throw (IO.userError s!"unexpected managed warm launch scope field {key}")
  -- Older supervisors reject this top-level field. Omission keeps the
  -- prepositioned input policy, while an explicit null is invalid.
  if let .ok .null := json.getObjVal? "publicationCache" then
    throw (IO.userError "publicationCache cannot be null; omit it to disable durable cache publication")
  let configured := if (json.getObjVal? "advertisedDerivationCaches").isOk then json
    else json.setObjVal! "advertisedDerivationCaches" (.mkObj [])
  IO.ofExcept (Lean.fromJson? configured)

private def Config.scopes (config : Config) (nixStore : System.FilePath) :
    IO (Std.HashMap String ProvisionedScope) := do
  unless !config.launchScopes.isEmpty do
    throw (IO.userError "configure a managed warm worker launch scope")
  let localStore : Store.Nix.Client := ⟨nixStore, "local"⟩
  let mut scopes : Std.HashMap String ProvisionedScope := {}
  for profile in config.launchScopes do
    unless LaunchDescriptor.validProfile profile.key && !scopes.contains profile.key &&
        !profile.systems.isEmpty && profile.systems.all (!·.trimAscii.isEmpty) do
      throw (IO.userError s!"invalid or duplicate managed warm worker scope {repr profile.key}")
    scopes := scopes.insert profile.key ⟨⟨profile.key, localStore, localStore, "/nix/store", profile.systems⟩, .none⟩
  for (key, url) in ← IO.ofExcept config.advertisedDerivationCaches.getObj? do
    let some scope := scopes[key]?
      | throw (IO.userError s!"no managed warm launch scope for advertised cache {repr key}")
    let selector ← IO.ofExcept url.getStr?
    unless binaryCacheSelector selector do
      throw (IO.userError s!"invalid advertised derivation cache for {repr key}")
    -- Only the transfer is direct. Preparation and managed execution
    -- share the fixed local store, so no second input transfer is needed.
    scopes := scopes.insert key {scope with cache := .direct ⟨nixStore, selector⟩}
  return scopes

private inductive Profile where
  | systemd
  | local
  | pod
  deriving DecidableEq

private def Profile.manager : Profile → NixExecutionBoundary.ProcessManager
  | .systemd => .systemd
  | .local | .pod => .scoped

private structure Tools where
  psql : System.FilePath
  nix : System.FilePath
  nixStore : System.FilePath
  manager : System.FilePath
  executor : System.FilePath
  profile : Profile

private def podExecutionDirectory (parent : System.FilePath)
    (actor : WorkerInstance) : IO System.FilePath := do
  let .dir := (← parent.symlinkMetadata).type
    | throw (IO.userError "expected a private managed warm Pod execution directory")
  -- The retained directory is a one-shot startup marker for this Pod UID.
  -- An interrupted initialization leaves the marker and fails closed.
  let directory := parent / s!"pod-{actor.text}"
  try
    discard <| ExecutionBoundary.Boundary.openNew directory
  catch error =>
    match error with
    | .alreadyExists .. =>
      throw (IO.userError "managed warm Pod UID already started; replace the Pod")
    | _ => throw error
  return directory

private def reconcile (worker : Worker UInt64 UInt64 String Store.Realization.Bundle
    (Evidenced.Decision ByteArray)) : IO Unit := do
  let mut after := none
  while !(← IO.checkCanceled) do
    try
      let (next, results) ← worker.reconcileManagedPage after 32
      after := next
      for (handle, result) in results do
        if let .error cause := result then
          IO.eprintln s!"managed warm reconciliation for {handle.key.request}/{handle.key.generation}: {cause}"
    catch cause =>
      IO.eprintln s!"managed warm reconciliation: {cause}"
    IO.sleep 1500

private def openedRoute {route : NamedAuthority.Route}
    (_ : Controller.WarmPool.Postgres.Managed.ScopedPool route) : NamedAuthority.Route := route

private def serve (tools : Tools) (file : System.FilePath) : IO Unit := do
  let config ← Config.read file
  let required := [tools.psql, tools.nix, tools.nixStore, tools.manager, tools.executor, config.directory]
  unless required.all System.FilePath.isAbsolute do
    throw (IO.userError "managed warm worker requires absolute execution and tool paths")
  unless 0 < config.port && config.port < UInt16.size do
    throw (IO.userError "expected a managed warm worker port in 1 through 65535")
  let port := config.port.toUInt16
  let some bind := Hydra.Transport.Grpc.bindAddress? config.host port
    | throw (IO.userError "expected a numeric managed warm worker bind address")
  let detachedHost := match bind with
    | .v4 address => if address.addr.toString == "0.0.0.0" then "127.0.0.1" else config.host
    | .v6 address => if address.addr.toString == "::" then "::1" else config.host
  let some stated ← IO.getEnv "HYDRA_WORKER_INSTANCE"
    | throw (IO.userError "managed warm worker requires HYDRA_WORKER_INSTANCE")
  let actor ← IO.ofExcept (WorkerInstance.parse stated)
  if let .scoped := tools.profile.manager then
    let probe ← IO.Process.output {
      cmd := tools.manager.toString, args := #["check"], inheritEnv := false }
    unless probe.exitCode == 0 && probe.stdout == "local-descendants-v1\n" do
      throw (IO.userError s!"managed warm local process manager unavailable: {probe.stderr}")
  let publicationTarget ← match config.publicationCache with
    | none => pure none
    | some pubJson => do
      let target ← IO.ofExcept (Store.DurablePublication.Target.fromJsonStrict pubJson)
      -- Fail closed at startup if the signing key is missing, unreadable, or invalid.
      discard <| target.publicKey tools.nix
      pure (some target)
  let scopes ← config.scopes tools.nixStore
  let work := fun descriptor => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret descriptor
  let select := selectWork {} scopes work
  let resolve := fun descriptor => do
    let some selection := select descriptor
      | throw (IO.userError "managed warm worker scope or exact selection did not match")
    pure selection
  let tx := (config.postgres.connection tools.psql).transaction
  let reopenPool := Controller.WarmPool.Postgres.Managed.reopenScoped tx config.fleet config.claimant
  let (directory, reopenPool) ← if tools.profile = .pod then
      -- A writer outage before initial validation should not consume the UID.
      let pool ← reopenPool
      pure (← podExecutionDirectory config.directory actor, pure pool)
    else
      -- Legacy supervisors validate and lock the original boundary first.
      discard <| ExecutionBoundary.Boundary.reopen config.directory
      pure (config.directory, reopenPool)
  IO.FS.withFile (directory / "supervisor.lock") .append fun lock => do
    unless ← lock.tryLock do throw (IO.userError "managed warm boundary already has a supervisor")
    try
      let pool ← reopenPool
      let route := openedRoute pool
      let launch := NixExecutionBoundary.Admitted.Ledger.remoteNamed route.history route.scope
        route.claimant detachedHost config.port 5000
      let attachment ← NixExecutionBoundary.Admitted.openExecution
        ⟨directory, tools.nix, tools.manager, tools.executor, launch⟩ resolve actor tools.profile.manager
      let owner : InputRetention := ⟨directory, route.history, route.scope, attachment⟩
      let supervisor ← pool.openWorker actor (owner.managed tools.nix scopes)
      let worker := supervisor.worker.withLaunchCheck (owner.preflight tools.nix scopes)
      let authority : Grpc.RouteAuthority :=
        ⟨supervisor.verify *> pure (route.history, some route.scope), route.claimant⟩
      let base := _root_.Grpc.Health.register _root_.Grpc.Server.empty
      let server := match publicationTarget with
        | none =>
          Grpc.registerEvidenced base worker supervisor.read tools.nix
            (fun descriptor => (select descriptor).isSome) (some authority) (mode := .named)
        | some target =>
          Grpc.registerPublishedEvidenced base worker supervisor.read tools.nix
            (fun descriptor => (select descriptor).isSome) (some authority) (mode := .named)
            fun _ bundle _ captured =>
              discard <| Store.DurablePublication.publish tools.nix bundle.client captured target
      let server := Grpc.RouteCheck.registerInstance server worker.ledgerIdentity authority actor
      let admission := pool.admission
      let readback := {admission with
        claim := fun _ _ _ => pure .refused
        readLaunchable := fun requested handle occurrence =>
          if tools.profile = .pod ∧ requested ≠ actor then pure none
          else admission.readLaunchable requested handle occurrence }
      let server := NamedAuthority.ManagedAdmission.Grpc.register server readback
      let upkeep ← IO.asTask (reconcile worker) (prio := .dedicated)
      try
        Hydra.Transport.Grpc.listenH2c { host := config.host, port } server.handlerFor
      finally
        IO.cancel upkeep
        discard <| IO.wait upkeep
    finally
      lock.unlock

private def coordinate (text : String) : IO Nat := do
  let some n := text.toNat? | throw (IO.userError "expected a decimal occurrence coordinate")
  unless toString n == text do throw (IO.userError "expected a canonical occurrence coordinate")
  return n

-- A maintenance read can run alongside a supervisor. Never enroll a
-- replacement instance, retire a permission or change a capacity hold.
private def retryInputs (psql nix nixStore file : System.FilePath)
    (profile request generation assignment : String) : IO Unit := do
  let request ← coordinate request
  let generation ← coordinate generation
  let assignment ← coordinate assignment
  unless request < UInt64.size && generation < UInt64.size do
    throw (IO.userError "occurrence key exceeds UInt64")
  let config ← Config.read file
  let scopes ← config.scopes nixStore
  let some selected := scopes[profile]? | throw (IO.userError "unknown managed launch profile")
  let pool ← Controller.WarmPool.Postgres.Managed.reopen
    (config.postgres.connection psql).transaction config.fleet config.claimant
  let route := config.fleet.route config.claimant
  match ← InputRetention.retry config.directory nix selected route config.history pool.journal
      ⟨⟨request.toUInt64, generation.toUInt64⟩, assignment⟩ with
  | .released => IO.println "input release confirmed"
  | .busy => throw (IO.userError "input registry busy")
  | .missing => throw (IO.userError "missing input binding")
  | .mismatch => throw (IO.userError "input attachment mismatch")

private def usage (profile : Profile) : String :=
  let retry := " [--retry-inputs PROFILE REQUEST GENERATION ASSIGNMENT]"
  let (name, args, note) := match profile with
    | .systemd => ("hydra-managed-warm-worker-postgres", retry, "")
    | .local => ("hydra-managed-warm-worker-postgres-local", retry,
        "\nRequires isolated, nondelegating local Nix builds. No process reattachment or freezer.")
    | .pod => ("hydra-managed-warm-worker-postgres-pod", "",
        "\nSet HYDRA_WORKER_INSTANCE from metadata.uid. Configure an exclusive per-Pod execution volume and isolated local Nix store.")
  s!"Usage: {name} CONFIG{args}\n" ++
    "Serve one managed warm worker against its existing protected PostgreSQL pool." ++ note

def main (args : List String) : IO UInt32 := do
  let (profile, args) : Profile × List String := match args with
    | "--scoped" :: rest => (.local, rest)
    | "--pod" :: rest => (.pod, rest)
    | rest => (.systemd, rest)
  match args with
  | [_, _, _, _, _, "--help"] | [_, _, _, _, _, "-h"] =>
    IO.println (usage profile)
    return 0
  | [psql, nix, nixStore, _, _, config, "--retry-inputs", scope, request, generation, assignment] =>
    if profile = .pod then
      IO.eprintln (usage profile)
      return 1
    retryInputs psql nix nixStore config scope request generation assignment
    return 0
  | [psql, nix, nixStore, manager, executor, config] =>
    serve ⟨psql, nix, nixStore, manager, executor, profile⟩ config
    return 0
  | _ =>
    IO.eprintln (usage profile)
    return 1
