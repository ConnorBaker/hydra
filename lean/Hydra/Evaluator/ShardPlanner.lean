module

public import Hydra.Scheduler.Snapshot

/-!
# Advisory placement for partitioned evaluation

An invocation has a fixed partition of the report paths. Placement selects
eligible execution alternatives from a supplied snapshot. The plan carries no
evidence of execution, accepted reports, or coverage.
-/

namespace Hydra.Evaluator.ShardPlanner

/-! The geometry below belongs to the Iets adapter. The pinned CLI reads
the parameters as unsigned 32-bit integers. Each report is assigned to its
boundary prefix or to the whole path for a report above the boundary. -/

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

/-- The invocation context a worker's offer must support. The caller supplies
a binding to the accepted inputs and evaluation semantics, including any
externally resolved data. A shared source spelling alone is insufficient. -/
public structure Context where
  binding : ByteArray
  system : String
  deriving DecidableEq

/-- One ordered scheduler alternative and the context in which it was offered. -/
public structure Offer where
  context : Context
  alternative : Hydra.Scheduler.Snapshot.Alternative

/-- One supplied placement observation. Each array index identifies the
corresponding partition shard. Worker eligibility, held load, and snapshot
identity are supplied by the caller. -/
public structure Inventory where
  snapshotId : String
  context : Context
  geometry : Geometry
  resources : Array Hydra.Scheduler.Snapshot.Resource
  offers : Array (Array Offer)

/-- A plan for one geometry and context, with ordinary snapshot placements.
If no offered worker fits, a shard may be omitted from the plan. -/
public structure Plan where
  context : Context
  geometry : Geometry
  placement : Hydra.Scheduler.Snapshot.Plan

private def Inventory.requests (inventory : Inventory) : Array Hydra.Scheduler.Snapshot.Request :=
  inventory.offers.zipIdx.map fun (offers, index) =>
    { id := toString index
      kind := .evaluation
      alternatives := offers.filterMap fun offer =>
        if offer.context = inventory.context then some offer.alternative else none }

private def Inventory.snapshot (inventory : Inventory) : Except String Hydra.Scheduler.Snapshot :=
  if inventory.context.binding.isEmpty || inventory.context.system.trimAscii.isEmpty then
    .error "shard scheduling requires an accepted source binding and evaluator system"
  else if inventory.offers.size ≠ inventory.geometry.count then
    .error "shard offer inventory must contain one entry per shard"
  else
    .ok ⟨inventory.snapshotId, inventory.resources, inventory.requests⟩

/-- Produce advisory placements using the common scheduler. -/
public def Inventory.plan (inventory : Inventory) : Except String Plan := do
  let snapshot ← inventory.snapshot
  return ⟨inventory.context, inventory.geometry, ← snapshot.plan⟩

/-- Validate an external result against this context, exact offered
placements, and cumulative capacity in the supplied snapshot. Current
authority and launch eligibility must still be established before dispatch. -/
public def Inventory.validate (inventory : Inventory) (plan : Plan) : Except String Unit := do
  if plan.context ≠ inventory.context then
    throw "shard plan refers to a different evaluation context"
  if plan.geometry ≠ inventory.geometry then
    throw "shard plan refers to a different partition"
  (← inventory.snapshot).validate plan.placement

/-- The planner's output passes the same snapshot check used for external plans. -/
public theorem Inventory.plan_valid (inventory : Inventory) (plan : Plan)
    (planned : inventory.plan = .ok plan) : inventory.validate plan = .ok () := by
  cases observed : inventory.snapshot with
  | error message =>
    simp [Inventory.plan, observed, Bind.bind, Except.bind] at planned
  | ok snapshot =>
    cases selected : snapshot.plan with
    | error message =>
      simp [Inventory.plan, observed, selected, Bind.bind, Except.bind] at planned
    | ok placement =>
      have same : ⟨inventory.context, inventory.geometry, placement⟩ = plan := by
        simpa [Inventory.plan, observed, selected, Bind.bind, Except.bind, pure, Except.pure] using planned
      subst plan
      simpa [Inventory.validate, observed, Bind.bind, Except.bind] using snapshot.plan_valid placement selected

/-- An accepted selection names an in-range shard and preserves a compatible
original offer, including its complete machine and resource charges. -/
public theorem Inventory.validate_offer (inventory : Inventory) (plan : Plan)
    (accepted : inventory.validate plan = .ok ()) (selection : Hydra.Scheduler.Snapshot.Selection)
    (member : selection ∈ plan.placement.selected.toList) :
    selection.kind = .evaluation ∧
      ∃ chunk : Fin inventory.geometry.count, selection.requestId = toString chunk.val ∧
        ∃ offers, inventory.offers[chunk.val]? = some offers ∧
          ∃ offer ∈ offers, offer.context = inventory.context ∧ offer.alternative = selection.alternative := by
  by_cases context : plan.context = inventory.context <;>
    simp [Inventory.validate, context, throw, Bind.bind, Except.bind] at accepted
  by_cases partition : plan.geometry = inventory.geometry <;>
    simp [partition] at accepted
  cases observed : inventory.snapshot with
  | error error => simp [observed] at accepted
  | ok snapshot =>
    simp only [observed] at accepted
    have schema : inventory.offers.size = inventory.geometry.count ∧
        snapshot = ⟨inventory.snapshotId, inventory.resources, inventory.requests⟩ := by
      unfold Inventory.snapshot at observed
      split at observed
      · contradiction
      split at observed
      · contradiction
      next sized =>
        exact ⟨not_not.mp sized, (Except.ok.inj observed).symm⟩
    rw [schema.2] at accepted
    obtain ⟨_, _, original⟩ := Hydra.Scheduler.Snapshot.validate_selections _ _ accepted
    obtain ⟨request, supplied, sameId, kind, chosen⟩ := original selection member
    simp only [Inventory.requests, Array.toList_map, List.mem_map] at supplied
    obtain ⟨⟨offers, index⟩, indexed, rfl⟩ := supplied
    obtain ⟨_, indexBound, exactInventory⟩ := Array.mem_zipIdx (Array.mem_toList_iff.mp indexed)
    simp only [Nat.zero_add, Nat.sub_zero] at indexBound exactInventory
    obtain ⟨offer, offerMember, exactOffer⟩ := Array.mem_filterMap.mp (Array.mem_toList_iff.mp chosen)
    by_cases compatible : offer.context = inventory.context
    · simp [compatible] at exactOffer
      exact ⟨kind.symm, ⟨index, schema.1 ▸ indexBound⟩, sameId.symm, offers,
        (Array.getElem?_eq_getElem indexBound).trans (congrArg some exactInventory.symm),
        offer, offerMember, compatible, exactOffer⟩
    · simp [compatible] at exactOffer

/-- Retrieve a selected placement by its canonical numeric shard identity. -/
public def Plan.find? (plan : Plan) (chunk : Fin plan.geometry.count) :
    Option Hydra.Scheduler.Snapshot.Selection :=
  plan.placement.selected.find? (fun selected => selected.requestId == toString chunk.val)

end Hydra.Evaluator.ShardPlanner
