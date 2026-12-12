module

public import Hydra.Agent.LaunchScope
public import Hydra.Store.DerivationReplica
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

/-- Label the transfer observation with the request, generation and assignment. -/
public def endpoints (route : Scope) (cache : Store.Nix.Client) (handle : DispatchHandle) :
    Store.DerivationReplica.Endpoint × Store.DerivationReplica.Endpoint :=
  let occurrence := s!"{handle.key.request}-{handle.key.generation}-{handle.dispatch.assignment}"
  (⟨cache, ⟨s!"{route.profile}/cache", occurrence, route.storeDir⟩⟩,
   ⟨route.origin, ⟨s!"{route.profile}/local", occurrence, route.storeDir⟩⟩)

/-- The operator binds the cache to the publisher. Concurrent checks can
repeat the transfer. A fresh claim still guards launch. -/
public def prepareLaunch (scope : ProvisionedScope) (descriptor : String)
    (nix : System.FilePath) (handle : DispatchHandle) : IO Unit := do
  let ⟨_, launch⟩ ← IO.ofExcept (resolve scope.launch descriptor)
  match scope.cache with
  | .none => pure ()
  | .managed cache =>
    let (source, target) := endpoints scope.launch cache handle
    discard <| Store.DerivationReplica.observeAndStage nix source target launch.request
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
