module

public import HydraEvaluation.IetsGeometry
public import HydraPlacement.Snapshot

/-!
# Advisory placement for partitioned evaluation

An invocation has a fixed partition of the report paths. Placement selects
eligible execution alternatives from a supplied snapshot. The plan carries no
evidence of execution, accepted reports, or coverage.
-/

namespace Hydra.Evaluator.ShardPlanner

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
