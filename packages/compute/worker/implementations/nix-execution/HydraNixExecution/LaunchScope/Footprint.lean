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

end Hydra.Agent.LaunchScope.Preparation
