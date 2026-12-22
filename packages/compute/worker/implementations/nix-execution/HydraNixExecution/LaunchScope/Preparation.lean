module

public import HydraNixExecution.LaunchScope
public import HydraStore.DerivationReplica
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import Std.Data.HashMap
import Std.Http.Data.URI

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

private def validComponent (decoded : Option String) : Bool :=
  decoded.any fun value => value.all (fun c => c.toNat ≥ 32 && c.toNat != 127)

/-- A provisioned HTTP(S) or absolute file cache. Validate the complete
URI without rewriting the selector passed to Nix. No store options or fragments. -/
public def binaryCacheSelector (selector : String) : Bool := Id.run do
  let some uri := Std.Http.URI.parse? selector | return false
  let some authority := uri.authority | return false
  if uri.query.isSome || uri.fragment.isSome ||
      !uri.path.segments.all (fun part => validComponent part.decode) then return false
  if selector.startsWith "file:///" then return true
  unless selector.startsWith "https://" || selector.startsWith "http://" do return false
  if let some info := authority.userInfo then
    unless validComponent info.username.decode &&
        info.password.all (fun part => validComponent part.decode) do return false
  if let .empty := authority.host then return false
  return match authority.port with
    | .omitted => true
    | .value n => n > 0
    | .empty => false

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

/-- Whether a route uses a single local store shared by origin and target. -/
@[expose] public def localRetentionEligible (route : Scope) : Bool :=
  localStore route.origin.store && route.origin.store == route.target.store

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
    (launch : Launch route expected) : IO Store.PublicationEvidence.Receipt := do
  let copied ← Store.DerivationReplica.stageAdvertised nix source staging launch.request
  let roots := #[copied.root]
  Store.PublicationEvidence.checkAdvertisement nix source.client source.scope roots copied.advertised
  staging.client.copyDerivationTo nix target.client copied.root.path
  Store.PublicationEvidence.capture nix target.client target.scope roots (some copied.advertised)

/-- Stage and verify a managed cache derivation, returning the receiving
store's verified publication receipt so callers can retain a GC root. -/
public def prepareManaged {route : Scope} {expected : LaunchDescriptor.Expected}
    (nix : System.FilePath) (source target : Store.DerivationReplica.Endpoint)
    (launch : Launch route expected) : IO Store.PublicationEvidence.Receipt := do
  let url := source.client.store
  let original : IO Store.PublicationEvidence.Receipt := do
    let ⟨_, receipt⟩ ← Store.DerivationReplica.observeAndStage nix source target launch.request
    return receipt.destination
  unless url.startsWith "https://" || url.startsWith "http://" do return ← original
  IO.FS.withTempDir fun dir => do
    -- Only build a file URI when the path needs no escaping.
    unless dir.isAbsolute && dir.toString.toList.all (fun c => c.isAlphanum || "/._-".contains c) do
      return ← original
    let client := { source.client with store := s!"file://{dir}?compression=none" }
    let scope := { target.scope with destination := s!"{route.profile}/staging" }
    stageThrough nix source ⟨client, scope⟩ target launch

/-- Capture a verified local origin receipt for retention before launch when no
remote cache staging step ran. -/
public def captureLocalOrigin {route : Scope} {expected : LaunchDescriptor.Expected}
    (nix : System.FilePath) (handle : DispatchHandle) (_launch : Launch route expected) :
    IO Store.PublicationEvidence.Receipt := do
  let occurrence := s!"{handle.key.request}-{handle.key.generation}-{handle.dispatch.assignment}"
  let scope : Store.PublicationEvidence.Scope :=
    ⟨s!"{route.profile}/local", occurrence, route.storeDir⟩
  let (_, receipt) ← Store.PublicationEvidence.captureAt nix route.origin scope expected.derivationPath
  return receipt

/-- The operator binds the cache to the publisher. Concurrent checks can
repeat the transfer. A fresh claim still guards launch. -/
public def prepareLaunch (scope : ProvisionedScope) (descriptor : String)
    (nix : System.FilePath) (handle : DispatchHandle) : IO Unit := do
  let ⟨_, launch⟩ ← IO.ofExcept (resolve scope.launch descriptor)
  match scope.cache with
  | .none => pure ()
  | .managed cache =>
    let (source, target) := endpoints scope.launch cache handle
    discard <| prepareManaged nix source target launch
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
