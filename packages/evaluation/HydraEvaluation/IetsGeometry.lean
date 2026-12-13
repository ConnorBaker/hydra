module

/-! The pinned Iets CLI uses unsigned 32-bit parameters. Each named report
belongs to its boundary prefix or to the whole path above the boundary. -/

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
public def Geometry.chunks (geometry : Geometry) : Array (Fin geometry.count) :=
  Array.ofFn id

/-- Compile one shard's partition arguments. Use these with one immutable
invocation and exclude independent `--constituents` resolution. -/
public def Geometry.flags (geometry : Geometry) (chunk : Fin geometry.count) : Array String :=
  #["--chunks", toString geometry.count, "--chunk", toString chunk.val,
    "--chunk-depth", toString geometry.depth]

private def fnvByte (hash : UInt64) (byte : UInt8) : UInt64 :=
  (hash ^^^ byte.toUInt64) * 0x100000001b3

private def fnvElement (hash : UInt64) (element : String) : UInt64 :=
  fnvByte (element.toUTF8.foldl fnvByte hash) 0

/-- Route an Iets named report by the pinned FNV-1a algorithm with
NUL-terminated UTF-8 path components. Root setup and process failures have
their own status and do not establish coverage. -/
public def Geometry.owner (geometry : Geometry) (path : List String) : Fin geometry.count :=
  let boundary := path.take geometry.depth.toNat
  let hash := boundary.foldl fnvElement 0xcbf29ce484222325
  ⟨hash.toNat % geometry.count, Nat.mod_lt _ geometry.positive⟩

/-- Descending below the split boundary stays within the same shard. -/
public theorem Geometry.owner_append (geometry : Geometry) (path extension : List String)
    (reached : geometry.depth.toNat ≤ path.length) :
    geometry.owner (path ++ extension) = geometry.owner path := by
  simp [Geometry.owner, List.take_append_of_le_length reached]

end Hydra.Evaluator.ShardPlanner
