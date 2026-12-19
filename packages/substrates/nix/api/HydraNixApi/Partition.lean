module

public import Lean.Data.Json

/-! An inventory journal binds its authority and partition before launch.
Validate every marked field even for callers that only need the authority. -/

namespace Hydra.Evaluator.ShardPlanner

/-- Immutable arguments to the pinned Iets attribute-path partition. -/
public structure Geometry where
  private mk ::
  /-- The number of buckets in this partition. -/
  count : Nat
  /-- Evidence that the partition has at least one bucket. -/
  positive : 0 < count
  /-- Evidence that the bucket count fits the pinned CLI parameter. -/
  fitsUInt32 : count < UInt32.size
  /-- The path prefix length used to choose an owner. -/
  depth : UInt32
  deriving DecidableEq

/-- Respect a deployment's requested fan-out limit before creating an inventory. -/
public def geometry (maxShards count : Nat) (depth : UInt32) : Except String Geometry :=
  if positive : 0 < count then
    if fits : count < UInt32.size then
      if count ≤ maxShards then .ok ⟨count, positive, fits, depth⟩
      else .error "shard count exceeds the configured fan-out limit"
    else .error "shard count does not fit the Iets CLI"
  else .error "shard count must be positive"

/-- The finite inventory, including shards that may report no jobs. -/
@[expose] public def Geometry.chunks (geometry : Geometry) : Array (Fin geometry.count) :=
  Array.ofFn id

end Hydra.Evaluator.ShardPlanner

namespace Hydra.Evaluator.IetsInventoryProfile

open Lean
open ShardPlanner (Geometry)

/-- The validated fields of a versioned inventory binding. -/
public structure Partition where
  private mk ::
  /-- Stable authority serving the exact producer journal. -/
  authority : String
  /-- The partition interpreted by the pinned collector. -/
  geometry : Geometry
  /-- The collector's assigned slice. -/
  chunk : Fin geometry.count
  /-- Maximum physical rows retained from a newly started producer. -/
  rowLimit : Nat

private structure VersionField where
  version : Nat
  deriving FromJson

private structure BranchInventoryMode where
  version : Nat
  rowLimit : Nat
  deriving FromJson

private structure InventoryDescriptor where
  authority : String
  context : Array Nat
  count : Nat
  chunk : Nat
  depth : Nat
  branchInventory : BranchInventoryMode
  deriving FromJson

private structure ProfileBindingDescriptor where
  bindingDescriptor : Option Json := none
  deriving FromJson

/-- An absent inventory marker keeps the ordinary report encoding. An
explicit marker requires the attributed profile's exact geometry. -/
public def partitionOfDescriptor (descriptor : Option Json) : Except String (Option Partition) := do
  let some descriptor := descriptor | return none
  let .ok obj := descriptor.getObj? | return none
  let some modeJson := obj.get? "branchInventory" | return none
  let modeVersion : VersionField ← fromJson? modeJson
  let descVersion : VersionField ← fromJson? descriptor
  unless modeVersion.version == 1 && descVersion.version == 2 do
    throw "unsupported Iets branch inventory profile version"
  if obj.contains "managedExecution" then
    throw "Iets branch inventory requires a direct profile"
  let parsed : InventoryDescriptor ← fromJson? descriptor
  unless !parsed.authority.trimAscii.isEmpty && !parsed.context.isEmpty && parsed.context.all (· < 256) do
    throw "Iets branch inventory needs a bound authority and evaluation context"
  unless parsed.depth < UInt32.size do throw "Iets branch inventory depth exceeds UInt32"
  let geometry ← ShardPlanner.geometry parsed.count parsed.count parsed.depth.toUInt32
  if bound : parsed.chunk < geometry.count then
    return some ⟨parsed.authority, geometry, ⟨parsed.chunk, bound⟩, parsed.branchInventory.rowLimit⟩
  else throw "Iets branch inventory chunk is outside its geometry"

/-- Read the partition from the exact bytes of a retained base profile. Legacy
opaque bindings and profiles without this field use ordinary reports. -/
public def partitionOfBinding (binding : String) : Except String (Option Partition) := do
  let .ok profile := Json.parse binding | return none
  let .ok parsed := fromJson? (α := ProfileBindingDescriptor) profile | return none
  partitionOfDescriptor parsed.bindingDescriptor

/-- The journal fixed by the original report binding, if any. Neither
admission nor ordinary report consumers need to select a collector. -/
public def boundAuthority (binding : String) : Except String (Option String) := do
  return (← partitionOfBinding binding).map (·.authority)

end Hydra.Evaluator.IetsInventoryProfile
