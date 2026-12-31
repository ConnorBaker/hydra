module

public import HydraNixExecution.LaunchScope.Preparation
public import HydraStore.DerivationFootprint

/-! Read registration costs for a provisioned worker scope without staging or launching work. -/

namespace Hydra.Agent.LaunchScope.Preparation

/-- Select the metadata source for a separate footprint estimate. -/
public def LaunchCache.getD (cache : LaunchCache) (fallback : Store.Nix.Client) : Store.Nix.Client :=
  match cache with
  | .none => fallback
  | .managed client | .direct client => client

/-- A daemon can report on missing inputs only against a separate direct
cache. Local scopes may also use their own provisioned origin. -/
@[expose] public def ProvisionedScope.supportsFootprint (route : ProvisionedScope) : Bool :=
  let s := route.launch
  s.storeDir.toString == "/nix/store" && match route.cache with
  | .direct cache =>
    directStores s.origin.store s.target.store && Hydra.Store.Nix.binaryCacheSelector cache.store
  | .managed cache =>
    localStore s.origin.store && localStore s.target.store && Hydra.Store.Nix.binaryCacheSelector cache.store
  | .none => localStore s.origin.store && localStore s.target.store

/-- Resolve every checked job against the first job's provisioned route
(including its profile) before reading any metadata. The scalar probe is a
singleton. Distinct proposals can name the same derivation. -/
public def footprint (nix : System.FilePath) (scopes : Std.HashMap String ProvisionedScope)
    (jobs : Array LaunchDescriptor.NamedCapacity.Selection) : IO (Option Nat) := do
  let some first := jobs[0]? | return none
  let some route := scopes[first.expected.profile]? | return none
  unless route.supportsFootprint && jobs.all (fun job => (resolveExact route.launch job.expected).isOk) do
    return none
  Store.DerivationFootprint.estimateGroup nix (route.cache.getD route.launch.origin)
    route.launch.target route.launch.storeDir (jobs.map (·.expected.derivationPath))

end Hydra.Agent.LaunchScope.Preparation
