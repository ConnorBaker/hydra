module

public import HydraFoundation.Cli
public import HydraFoundation.Config
public import HydraFoundationIo.ServiceCli
public import HydraNixApi.StoreUri
public import HydraNixExecution.LaunchScope.InputRetention
public import HydraNixExecution.NixExecutionBoundary.Admitted
public import HydraStore.DerivationReplica
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import Std.Data.HashMap

/-! Configuration, launch-scope loading, pod execution directory initialization,
and input-retention preflight helpers for `hydra-managed-warm-worker-postgres`. -/

@[expose] public section

namespace Hydra.Agent.ManagedWarmWorker

open Lean (FromJson Json)
open Hydra Hydra.Agent Hydra.Agent.ExecutionAuthority
open Hydra.Agent.LaunchScope.Preparation

structure LocalScope where
  key : String
  systems : Array String
  deriving FromJson

inductive Profile where
  | systemd
  | local
  | pod
  deriving DecidableEq

def Profile.manager : Profile → NixExecutionBoundary.ProcessManager
  | .systemd => .systemd
  | .local | .pod => .scoped

structure Tools where
  psql : System.FilePath
  nix : System.FilePath
  nixStore : System.FilePath
  manager : System.FilePath
  executor : System.FilePath
  profile : Profile

def loadScopes (launchScopes : Array LocalScope) (advertisedDerivationCaches : Json)
    (nixStore : System.FilePath) : IO (Std.HashMap String ProvisionedScope) := do
  unless !launchScopes.isEmpty do
    throw (IO.userError "configure a managed warm worker launch scope")
  let localStore : Store.Nix.Client := ⟨nixStore, "local"⟩
  let mut scopes : Std.HashMap String ProvisionedScope := {}
  for profile in launchScopes do
    unless LaunchDescriptor.validProfile profile.key && !scopes.contains profile.key &&
        !profile.systems.isEmpty && profile.systems.all (!·.trimAscii.isEmpty) do
      throw (IO.userError s!"invalid or duplicate managed warm worker scope {repr profile.key}")
    scopes := scopes.insert profile.key ⟨⟨profile.key, localStore, localStore, "/nix/store", profile.systems⟩, .none⟩
  for (key, url) in ← IO.ofExcept advertisedDerivationCaches.getObj? do
    let some scope := scopes[key]?
      | throw (IO.userError s!"no managed warm launch scope for advertised cache {repr key}")
    let selector ← IO.ofExcept url.getStr?
    unless Hydra.Store.Nix.binaryCacheSelector selector do
      throw (IO.userError s!"invalid advertised derivation cache for {repr key}")
    scopes := scopes.insert key { scope with cache := .direct ⟨nixStore, selector⟩ }
  return scopes

def podExecutionDirectory (parent : System.FilePath) (actor : WorkerInstance) :
    IO System.FilePath := do
  let .dir := (← parent.symlinkMetadata).type
    | throw (IO.userError "expected a private managed warm Pod execution directory")
  let directory := parent / s!"pod-{actor.text}"
  try
    discard <| ExecutionBoundary.Boundary.openNew directory
  catch error =>
    match error with
    | .alreadyExists .. =>
      throw (IO.userError "managed warm Pod UID already started; replace the Pod")
    | _ => throw error
  return directory

def preflightWithOptionalSigs (importSigs : Bool) (owner : InputRetention)
    (nix : System.FilePath) (scopes : Std.HashMap String ProvisionedScope)
    (h : Control.DispatchHandle) : IO Bool := do
  if importSigs then
    let descriptor ← IO.ofExcept ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor)
    if let some profile := scopeFor scopes descriptor then
      if let .direct cache := profile.cache then
        let ⟨_, launch⟩ ← IO.ofExcept (LaunchScope.resolve profile.launch descriptor)
        let (source, target) := endpoints profile.launch cache h
        Store.DerivationReplica.importPreloadedSignatures nix source target launch.request
  owner.preflight nix scopes h

def coordinate (text : String) : IO Nat := do
  let some n := Hydra.ServiceCli.parseCanonicalNat? text
    | throw (IO.userError "expected a canonical occurrence coordinate")
  return n

def validateBind (host : String) (portNat : Nat)
    (bindAddress? : String → UInt16 → Option α) (isV4 : α → String) : IO (UInt16 × String) := do
  unless 0 < portNat && portNat < UInt16.size do
    throw (IO.userError "expected a managed warm worker port in 1 through 65535")
  let port := portNat.toUInt16
  let some bind := bindAddress? host port
    | throw (IO.userError "expected a numeric managed warm worker bind address")
  return (port, isV4 bind)

def checkScopedManager (manager : System.FilePath) : IO Unit := do
  let probe ← IO.Process.output {
    cmd := manager.toString, args := #["check"], inheritEnv := false }
  unless probe.exitCode == 0 && probe.stdout == "local-descendants-v1\n" do
    throw (IO.userError s!"managed warm local process manager unavailable: {probe.stderr}")

def withSupervisorLock {α : Type} (directory : System.FilePath) (body : IO α) : IO α :=
  IO.FS.withFile (directory / "supervisor.lock") .append fun lock => do
    unless ← lock.tryLock do throw (IO.userError "managed warm boundary already has a supervisor")
    try body finally lock.unlock

def usage (profile : Profile) : String :=
  let retry := " [--retry-inputs PROFILE REQUEST GENERATION ASSIGNMENT | --retire-unentered CLAIM.json]"
  let (name, args, note) := match profile with
    | .systemd => ("hydra-managed-warm-worker-postgres", retry, "")
    | .local => ("hydra-managed-warm-worker-postgres-local", retry,
        "\nRequires isolated, nondelegating local Nix builds. No process reattachment or freezer.")
    | .pod => ("hydra-managed-warm-worker-postgres-pod", "",
        "\nSet HYDRA_WORKER_INSTANCE from metadata.uid. Configure an exclusive per-Pod execution volume and isolated local Nix store.")
  s!"Usage: {name} CONFIG{args}\n" ++
    "Serve one managed warm worker against its existing protected PostgreSQL pool." ++ note

def reconcileManaged {Decision : Type}
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision) : IO Unit := do
  let mut after := none
  while !(← IO.checkCanceled) do
    try
      let (next, outcomes) ← worker.reconcileManagedPage after 32
      after := next
      for (handle, result) in outcomes do
        if let .error error := result then
          IO.eprintln s!"managed reconciliation for {handle.key.request}/{handle.key.generation}: {error}"
    catch error =>
      IO.eprintln s!"managed reconciliation: {error}"
    IO.sleep 1500

end Hydra.Agent.ManagedWarmWorker
