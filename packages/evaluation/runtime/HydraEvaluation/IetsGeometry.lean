module

public import HydraNixReportApi.Partition

/-! Command-line options and path ownership for the pinned Iets producer. -/

namespace Hydra.Evaluator.ShardPlanner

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
