module

public import HydraNixExecution.LaunchScope
public import HydraStore.DerivationReplica
public import HydraStore.DerivationFootprint
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import Std.Data.HashMap

/-! Worker-side preparation of exact work selected under a dynamic scope.
An operator provisions each route. No descriptor chooses a cache. -/

namespace Hydra.Agent.LaunchScope.Preparation

open Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)

/-- Which observation to require before checking the origin. -/
public inductive LaunchCache where
  /-- Inspect the origin directly. -/
  | none
  /-- Verify the source and destination for managed execution. -/
  | managed (client : Store.Nix.Client)
  /-- Check the advertisement and verify the receiving store for direct execution. -/
  | direct (client : Store.Nix.Client)

/-- Select the metadata source for a separate footprint estimate. -/
public def LaunchCache.getD (cache : LaunchCache) (fallback : Store.Nix.Client) : Store.Nix.Client :=
  match cache with
  | .none => fallback
  | .managed client | .direct client => client

/-- A dynamic profile and its staging policy. -/
public structure ProvisionedScope where
  /-- Pinned stores and supported systems. -/
  launch : Scope
  /-- Optional source of the derivation closure. -/
  cache : LaunchCache

/-- Look up the dynamic profile in an exact descriptor. -/
public def scopeFor (scopes : Std.HashMap String ProvisionedScope) (descriptor : String) :
    Option ProvisionedScope :=
  if scopes.isEmpty then none else do
    let .exact expected ← (LaunchDescriptor.decode descriptor).toOption | none
    scopes[expected.profile]?

/-- Select work through the configured descriptor decoder. A matching
dynamic scope takes precedence, including when it refuses the route. -/
public def selectWork (profiles : Std.HashMap String NixSelection)
    (scopes : Std.HashMap String ProvisionedScope) (work : String → Except String String)
    (encoded : String) : Option NixSelection := do
  let descriptor ← (work encoded).toOption
  if let some scope := scopeFor scopes descriptor then
    (Agent.LaunchScope.resolve scope.launch descriptor).toOption.map fun resolved => resolved.2.selection
  else
    Agent.LaunchDescriptor.resolve (fun profile => profiles[profile]?) descriptor

/-- A provisioned binary cache without caller-controlled store options. -/
public def binaryCacheSelector (selector : String) : Bool :=
  ["https://", "http://", "file://"].any (fun scheme =>
    selector.startsWith scheme && selector.length > scheme.length) &&
    !selector.contains '?' && !selector.contains '#'

private def storePathOption (selector option : String) : Bool :=
  selector.startsWith option && !selector.toList.any fun c =>
    c == '&' || c == '%' || c == '#' || c == '\x00' || c.isWhitespace

/-- An explicit local store, optionally rooted beneath a provisioned directory. -/
public def localStore (selector : String) : Bool :=
  selector == "local" || storePathOption selector "local?root=/"

/-- The worker daemon, optionally using a separate physical store mount. -/
public def daemonStore (selector : String) : Bool :=
  selector == "daemon" || storePathOption selector "daemon?real=/"

/-- Direct staging and observation must refer to a single receiving store. -/
@[expose] public def directStores (origin target : String) : Bool :=
  origin == target && (localStore target || daemonStore target)

/-- A daemon can report on missing inputs only against a separate direct
cache. Local scopes may also use their own provisioned origin. -/
@[expose] public def ProvisionedScope.supportsFootprint (route : ProvisionedScope) : Bool :=
  let s := route.launch
  s.storeDir.toString == "/nix/store" && match route.cache with
  | .direct cache =>
    directStores s.origin.store s.target.store && (binaryCacheSelector cache.store &&
      !cache.store.toList.any fun c => c == '\x00' || c.isWhitespace)
  | _ => localStore s.origin.store && localStore s.target.store

/-- Derive the exact job from the charged descriptor and check the complete
route. The request cannot override the configured cache or store client. -/
@[expose] public def footprintSelection (scopes : Std.HashMap String ProvisionedScope)
    (encoded : String) : Option (ProvisionedScope × LaunchDescriptor.Expected) := do
  let (descriptor, _) ← (LaunchDescriptor.NamedCapacity.interpret encoded).toOption
  let route ← scopeFor scopes descriptor
  guard route.supportsFootprint
  let ⟨expected, _⟩ ← (resolve route.launch descriptor).toOption
  return (route, expected)

/-- Read only the selected derivation's registration footprint. This path
never invokes staging, realization or a permission operation. -/
@[expose] public def footprint (nix : System.FilePath) (scopes : Std.HashMap String ProvisionedScope)
    (encoded : String) : IO (Option Nat) :=
  match footprintSelection scopes encoded with
  | none => pure none
  | some (route, expected) =>
    Store.DerivationFootprint.estimate nix (route.cache.getD route.launch.origin)
      route.launch.target route.launch.storeDir expected.derivationPath

/-- Resolve the entire group before any metadata read. The exact profile
selects a single provisioned route, including the cache. Separate proposals
can name the same derivation. The RPC checks the proposal identities. -/
public def footprintGroup (nix : System.FilePath) (scopes : Std.HashMap String ProvisionedScope)
    (encoded : Array String) : IO (Option Nat) := do
  unless encoded.size ≥ 2 do return none
  let some selected := encoded.mapM (footprintSelection scopes) | return none
  let some (route, first) := selected[0]? | return none
  unless selected.all (fun (_, job) => job.profile == first.profile) do return none
  Store.DerivationFootprint.estimateGroup nix (route.cache.getD route.launch.origin)
    route.launch.target route.launch.storeDir (selected.map (·.2.derivationPath))

/-- Label the transfer observation with the request, generation and assignment. -/
public def endpoints (route : Scope) (cache : Store.Nix.Client) (handle : DispatchHandle) :
    Store.DerivationReplica.Endpoint × Store.DerivationReplica.Endpoint :=
  let occurrence := s!"{handle.key.request}-{handle.key.generation}-{handle.dispatch.assignment}"
  (⟨cache, ⟨s!"{route.profile}/cache", occurrence, route.storeDir⟩⟩,
   ⟨route.origin, ⟨s!"{route.profile}/local", occurrence, route.storeDir⟩⟩)

-- Check the bytes in a fresh store before the worker can reuse local paths.
-- Recheck the original source advertisement after the remote transfer.
private def stageThrough {route : Scope} {expected : LaunchDescriptor.Expected}
    (nix : System.FilePath) (source staging target : Store.DerivationReplica.Endpoint)
    (launch : Launch route expected) : IO Unit := do
  let copied ← Store.DerivationReplica.stageAdvertised nix source staging launch.request
  let roots := #[copied.root]
  Store.PublicationEvidence.checkAdvertisement nix source.client source.scope roots copied.advertised
  staging.client.copyDerivationTo nix target.client copied.root.path
  discard <| Store.PublicationEvidence.capture nix target.client target.scope roots (some copied.advertised)

private def prepareManaged {route : Scope} {expected : LaunchDescriptor.Expected}
    (nix : System.FilePath) (source target : Store.DerivationReplica.Endpoint)
    (launch : Launch route expected) : IO Unit := do
  let url := source.client.store
  let original := discard <| Store.DerivationReplica.observeAndStage nix source target launch.request
  unless url.startsWith "https://" || url.startsWith "http://" do return ← original
  IO.FS.withTempDir fun dir => do
    -- Only build a file URI when the path needs no escaping.
    unless dir.isAbsolute && dir.toString.toList.all (fun c => c.isAlphanum || "/._-".contains c) do
      return ← original
    let client := { source.client with store := s!"file://{dir}?compression=none" }
    let scope := { target.scope with destination := s!"{route.profile}/staging" }
    stageThrough nix source ⟨client, scope⟩ target launch

/-- The operator binds the cache to the publisher. Concurrent checks can
repeat the transfer. A fresh claim still guards launch. -/
public def prepareLaunch (scope : ProvisionedScope) (descriptor : String)
    (nix : System.FilePath) (handle : DispatchHandle) : IO Unit := do
  let ⟨_, launch⟩ ← IO.ofExcept (resolve scope.launch descriptor)
  match scope.cache with
  | .none => pure ()
  | .managed cache =>
    let (source, target) := endpoints scope.launch cache handle
    prepareManaged nix source target launch
  | .direct cache =>
    let (source, target) := endpoints scope.launch cache handle
    discard <| Store.DerivationReplica.stageAdvertised nix source target launch.request
  discard <| launch.prepare nix

/-- Require preparation only for work routed through a dynamic scope. -/
public def preflight (nix : System.FilePath) (scopes : Std.HashMap String ProvisionedScope)
    (work : String → Except String String) (handle : DispatchHandle) : IO Bool := do
  let descriptor ← IO.ofExcept (work handle.dispatch.descriptor)
  let some scope := scopeFor scopes descriptor | return true
  prepareLaunch scope descriptor nix handle
  return true

/-- Install the scope check before any fresh launch claim. -/
public def checkLaunches {Decision : Type}
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision) (nix : System.FilePath)
    (scopes : Std.HashMap String ProvisionedScope) (work : String → Except String String) :
    IO (Worker UInt64 UInt64 String Store.Realization.Bundle Decision) := do
  if scopes.isEmpty then return worker
  return worker.withLaunchCheck (preflight nix scopes work)

end Hydra.Agent.LaunchScope.Preparation
