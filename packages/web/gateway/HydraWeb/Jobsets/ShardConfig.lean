module

public import HydraEvaluationApi.Profiles.Binding
public import HydraEvaluation.IetsGeometry
import Std.Net.Addr
import Std.Http.Data.URI.Basic

/-! A fixed Iets partition retained with the original web trigger. -/

namespace Hydra.Web.Jobsets.ShardConfig

open Lean Hydra.Evaluator

/-- Trusted address and origin for the fixed worker at one chunk index. -/
public structure Worker where
  /-- Stable name of the exact journal served by this endpoint. -/
  authority : String
  /-- IPv4 address of the trusted evaluator. -/
  host : String
  /-- Native evaluator gRPC port. -/
  port : Nat
  /-- Store holding the producer's reported derivations. -/
  originStore : String
  /-- Preconfigured Iets profile for this chunk. -/
  profile : String
  deriving FromJson, ToJson, DecidableEq

/-- Static placements in chunk order and their shared input attestations. -/
public structure Plan where
  /-- Exact snapshot identity attested by the operator in all origins. -/
  snapshot : String
  /-- Binding to the effective evaluator environment on all workers. -/
  context : String
  /-- Absolute executable expected by each worker profile. -/
  iets : String
  /-- Prefix depth used by the pinned Iets routing algorithm. -/
  depth : Nat
  /-- Maximum concurrent shard readers for this run. -/
  parallelism : Nat
  /-- One assigned endpoint and profile per chunk. -/
  workers : Array Worker
  /-- Enable mixed inventory capture with this maximum number of rows per producer. -/
  inventoryRowLimit : Option Nat := none
  deriving FromJson, DecidableEq

/-- Preserve the exact retained shape of a plan that uses ordinary reports. -/
public instance : ToJson Plan := ⟨fun plan => Json.mkObj <| [
  ("snapshot", toJson plan.snapshot), ("context", toJson plan.context), ("iets", toJson plan.iets),
  ("depth", toJson plan.depth), ("parallelism", toJson plan.parallelism), ("workers", toJson plan.workers)
] ++ (plan.inventoryRowLimit.map fun limit => ("inventoryRowLimit", toJson limit)).toList⟩

/-- A live operator authorization for one assignment transition. Keep the
commissioned endpoint in the request when relocating its listener. -/
public structure Reassignment where
  /-- Registry invocation of the accepted parent. -/
  invocation : Nat
  /-- Zero-based index in the retained partition. -/
  chunk : Nat
  /-- Current positive assignment epoch, compared before advancing. -/
  expectedEpoch : Nat
  /-- Current journal authority for the named chunk and epoch. -/
  previous : String
  /-- Protected journal and its commissioned address for the new attempt. -/
  target : Worker
  deriving FromJson, ToJson

/-- Opt in a configured jobset to a static plan. -/
public structure Policy where
  project : String
  jobset : String
  plan : Plan
  /-- Explicit changes to pending runs, separate from the retained plan. -/
  replacements : Option (Array Reassignment) := none
  deriving FromJson

/-- Validate the Iets partition and the configured reader bound. -/
public def Plan.geometry (plan : Plan) : Except String ShardPlanner.Geometry := do
  if plan.depth ≥ UInt32.size then throw "the Iets chunk depth must fit UInt32"
  unless 0 < plan.parallelism && plan.parallelism ≤ plan.workers.size do
    throw "shard parallelism must be positive and no greater than the worker inventory"
  ShardPlanner.geometry 64 plan.workers.size plan.depth.toUInt32

/-- Refuse invalid fixed profile keys or ambiguous endpoint aliases. -/
public def Plan.validate (plan : Plan) : Except String Unit := do
  discard plan.geometry
  unless !plan.snapshot.trimAscii.isEmpty && !plan.context.trimAscii.isEmpty &&
      (System.FilePath.mk plan.iets).isAbsolute do
    throw "sharded jobsets require snapshot and context identities and an absolute Iets executable"
  let mut previous : Array Worker := #[]
  for worker in plan.workers do
    unless !worker.authority.trimAscii.isEmpty && !worker.originStore.trimAscii.isEmpty &&
        (!worker.host.contains '\x00' &&
          ((Std.Net.IPv4Addr.ofString worker.host).isSome ||
            (Std.Http.URI.DomainName.ofString? worker.host).isSome)) &&
        0 < worker.port && worker.port < UInt16.size &&
        Profiles.validKey worker.profile do
      throw "invalid sharded evaluator endpoint, origin store, or profile"
    for prior in previous do
      if prior.authority == worker.authority then
        unless prior.host == worker.host && prior.port == worker.port && prior.originStore == worker.originStore do
          throw "one shard journal authority must have one endpoint and origin store"
        if prior.profile == worker.profile then throw "chunk profiles must be distinct within one journal authority"
      else if prior.host == worker.host && prior.port == worker.port then
        throw "one shard evaluator endpoint may not designate multiple journal authorities"
    previous := previous.push worker

private def sameProducer (retained candidate : Worker) : Bool :=
  candidate.authority == retained.authority && candidate.profile == retained.profile &&
    candidate.originStore == retained.originStore

/-- Resolve the current listener for the exact retained producer. Worker
indices, addresses, and reader limits are routing policy for this lookup. -/
public def Plan.resolve (live : Plan) (retained : Worker) : Option Worker :=
  live.workers.find? (sameProducer retained)

/-- Relocation preserves the logical journal, selected profile, and the
origin of any artifacts produced by that worker. -/
public theorem Plan.resolve_preserves_producer {live : Plan} {retained current : Worker}
    (resolved : live.resolve retained = some current) :
    current.authority = retained.authority ∧ current.profile = retained.profile ∧
      current.originStore = retained.originStore := by
  have exact := Array.find?_some resolved
  simp only [sameProducer, Bool.and_eq_true_iff, beq_iff_eq] at exact
  exact ⟨exact.1.1, exact.1.2, exact.2⟩

end Hydra.Web.Jobsets.ShardConfig
