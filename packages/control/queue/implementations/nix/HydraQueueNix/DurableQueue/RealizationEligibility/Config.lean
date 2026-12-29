module

public import HydraNixExecution.LaunchScope
public import HydraQueue.NamedRealizationConsumer.Route
public import Std.Data.HashMap
import Std.Data.HashSet.Basic
import HydraFoundation.Distinct
public import Lean.Data.Json

/-! Read the worker routes and launch scopes without importing the admission loop. -/

namespace Hydra.Controller.DurableQueue.RealizationEligibility

open Hydra.Agent
open Lean (Json FromJson fromJson?)

private structure Launch where
  key : String
  originStore : String
  targetStore : String
  storeDir : System.FilePath
  metadataStore : Option String := none
  systems : Array String
  deriving FromJson

private structure Worker where
  claimant : UInt64
  host : String
  port : Nat
  footprintScope : Option String := none
  launchScopes : Array Launch
  deriving FromJson

private structure Config where
  nix : System.FilePath
  nixStore : System.FilePath
  workers : Array Worker
  deriving FromJson

/-- A successful observation includes the checked derivation and the system
membership for this exact route and request. -/
public abbrev Resolver := {scope : LaunchScope.Scope} → {expected : LaunchDescriptor.Expected} →
  LaunchScope.Launch scope expected → (source : Hydra.Store.Nix.Client) →
  IO (LaunchScope.Prepared scope expected source)

/-- A trusted map of routes and systems, indexed by the claimant and
profile present in the exact grant. A planner's worker label is insufficient. -/
public structure Policy where
  private mk ::
  /-- Consumer endpoints already matched to the configured workers. -/
  routes : Array (NamedRealizationConsumer.Route × Option String)
  /-- One uncached final check. -/
  resolve : Resolver
  /-- One observation of the offered work. -/
  private offers : IO Resolver
  scopes : Std.HashMap (UInt64 × String) (LaunchScope.Scope × Hydra.Store.Nix.Client)

/-- Replace just the metadata observation while retaining the route checks. -/
public def Policy.withResolver (policy : Policy) (resolve : Resolver) : Policy :=
  { policy with resolve, offers := pure resolve }

private def supportedStore (store : String) : Bool :=
  !store.trimAscii.isEmpty && !store.startsWith "-" && !store.startsWith "ssh://" &&
    !store.startsWith "ssh-ng://" && !store.contains '\x00'

private def configure (config : Config) (routes : Array NamedRealizationConsumer.Route) :
    Except String Policy := do
  unless config.nix.isAbsolute && config.nixStore.isAbsolute && !config.workers.isEmpty &&
      routes.size == config.workers.size do
    throw "realizationEligibility requires absolute tools and one entry per realization worker"
  let mut scopes : Std.HashMap (UInt64 × String) (LaunchScope.Scope × Hydra.Store.Nix.Client) := {}
  let mut matched := #[]
  let mut claimants : Std.HashSet UInt64 := {}
  let mut endpoints : Std.HashSet (String × Nat) := {}
  let endpointsByWorker := (routes.filter (fun r => 0 < r.timeoutMs.getD 5000)).lookupByKey
    (fun r => (r.claimant, r.host, r.port)) config.workers.size
  for worker in config.workers do
    unless !worker.host.trimAscii.isEmpty && 0 < worker.port && worker.port < UInt16.size &&
        !worker.launchScopes.isEmpty && !claimants.contains worker.claimant &&
        !endpoints.contains (worker.host, worker.port) do
      throw "realizationEligibility requires distinct claimants and matching provisioned endpoints"
    let some route := endpointsByWorker.get (worker.claimant, worker.host, worker.port)
      | throw "realizationEligibility requires distinct claimants and matching provisioned endpoints"
    matched := matched.push (route, worker.footprintScope)
    claimants := claimants.insert worker.claimant
    endpoints := endpoints.insert (worker.host, worker.port)
    for launch in worker.launchScopes do
      let key := (worker.claimant, launch.key)
      unless LaunchDescriptor.validProfile launch.key && !scopes.contains key &&
          launch.storeDir.isAbsolute && supportedStore launch.originStore &&
          supportedStore launch.targetStore && launch.metadataStore.all supportedStore &&
          !launch.systems.isEmpty &&
          launch.systems.all (fun system => !system.trimAscii.isEmpty) do
        throw "invalid or duplicate realizationEligibility launch scope"
      let scope : LaunchScope.Scope := ⟨launch.key, ⟨config.nixStore, launch.originStore⟩,
        ⟨config.nixStore, launch.targetStore⟩, launch.storeDir, launch.systems⟩
      scopes := scopes.insert key (scope, ⟨config.nixStore, launch.metadataStore.getD launch.originStore⟩)
  let offers : IO Resolver := do
    let read ← readDerivationBatch config.nix
    return fun launch source => launch.inspectUsing read source
  return ⟨matched, fun launch source => launch.inspect config.nix source, offers, scopes⟩

/-- Read a policy only when requested. Its endpoints must match the
realization consumer's routes in this configuration. Missing or ambiguous
provisioning must not turn the policy off. -/
public def read (queue : Json) : Except String (Option Policy) := do
  let some config := (← queue.getObj?).get? "realizationEligibility" | return none
  let config : Config ← fromJson? config
  let routes ← queue.getObjValAs? (Array NamedRealizationConsumer.Route) "realizationWorkers"
  some <$> configure config routes

end Hydra.Controller.DurableQueue.RealizationEligibility
