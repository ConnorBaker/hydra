module

public import HydraJobsetApi.Service.Types.Core

/-! Trigger replies, operations topology, pool resources, route telemetry, and blocking summaries. -/

namespace Hydra.Jobset

/-- The authoritative reply to a jobset trigger. -/
public inductive TriggerResult where
  /-- The project and jobset were absent from this scope. -/
  | unknown
  /-- The trigger was refused by the enabled setting. -/
  | disabled
  /-- This service requires a caller-supplied identity to submit an occurrence. -/
  | identityRequired
  /-- The supplied identity already names an occurrence with a different request. -/
  | triggerConflict
  /-- The persistent registry cannot assign another invocation identity. -/
  | exhausted
  /-- Observe a new run, or the active run when `reused` is true. -/
  | accepted (runId : Nat) (reused : Bool)
  /-- Observe the durable registration of an explicit trigger or its exact replay. -/
  | registered (runId : Nat) (replayed : Bool) (epoch : Option String := none)
  deriving Repr

/-- How this gateway delegates work. The mode does not assert controller health. -/
public inductive OperationMode where
  /-- The gateway manages runs in this process. -/
  | «local»
  /-- The gateway delegates evaluation to remote routes. -/
  | remote
  /-- Separate controllers reconcile the gateway’s durable registrations. -/
  | headless
  /-- The gateway registers work for an external scheduler. -/
  | scheduled
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- The operation supported by one configured route. -/
public inductive MachineRole where
  /-- Evaluate an input and report jobs. -/
  | evaluation
  /-- Realize selected outputs. -/
  | realization
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- One configured role. Availability and physical host identity are unknown. -/
public structure Machine where
  /-- Work delegated to this route. -/
  role : MachineRole
  /-- Display label within this role. -/
  name : String
  /-- Configured systems, empty when unspecified. -/
  systems : Array String := #[]
  /-- Count of configured fixed profiles when known. -/
  profiles : Option Nat := none
  /-- Call limit in this gateway's direct worker pool. -/
  slots : Option Nat := none
  /-- Outstanding calls observed in the same pool. -/
  inUse : Option Nat := none
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- How a configured gateway delegates evaluation. -/
public inductive EvaluationPath where
  /-- Invoke the configured evaluator tool. -/
  | tool
  /-- Request evaluation from a configured service. -/
  | service
  /-- Enroll evaluation for a scheduler to dispatch. -/
  | scheduled
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Where the gateway directs realization requests. -/
public inductive RealizationPath where
  /-- Invoke the configured store without a gateway worker pool. -/
  | store
  /-- Dispatch to one of the configured worker stores. -/
  | pool
  /-- Send work to a designated realization service. -/
  | worker
  /-- Leave dispatch to a separate scheduler. -/
  | scheduled
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- How the service chooses a realization route. -/
public inductive Placement where
  /-- Use the configured destination directly. -/
  | direct
  /-- Apply the reference planner to the worker pool. -/
  | reference
  /-- Request and validate advice from a supplied planner. -/
  | advisory
  /-- Delegate placement to a separate scheduler. -/
  | scheduled
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Execution paths configured for this service. They do not locate
physical execution or establish availability. -/
public structure Topology where
  /-- How inputs are evaluated. -/
  evaluation : EvaluationPath
  /-- How selected outputs are realized. -/
  realization : RealizationPath
  /-- Who selects the realization route. -/
  placement : Placement
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- One named dimension of a shared reservation pool. Holds count charged
units, regardless of which jobs are visible or currently executing. -/
public structure PoolResource where
  /-- Resource dimension within this pool. -/
  name : String
  /-- Maximum units the pool can reserve in this dimension. -/
  capacity : Nat
  /-- Units still held, including reservations awaiting release. -/
  charged : Nat
  /-- The total charge respects the pool limit. -/
  within : charged ≤ capacity

/-- Remaining quota at the observation, before any later grants. -/
public def PoolResource.free (r : PoolResource) : Nat := r.capacity - r.charged

public theorem PoolResource.accounted (r : PoolResource) :
    r.charged + r.free = r.capacity :=
  Nat.add_sub_of_le r.within

/-- Outcome of a single trusted worker route check during an operations read. -/
public inductive RouteResponse where
  /-- The pinned route replied within the check deadline. -/
  | answered
  /-- The check yielded no valid reply. The worker may still be available. -/
  | unconfirmed
  /-- The shared attempt or time budget was exhausted before this route was checked. -/
  | skipped
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- One configured scheduler claimant and the result of its route check. -/
public structure RouteObservation where
  /-- Claimant enrolled for this realization route in the scheduler roster. -/
  claimant : UInt64
  /-- Outcome of this read’s route check, including a skipped check. -/
  response : RouteResponse
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Unreleased grants attributed to one scheduled realization route. -/
public structure RouteHold where
  /-- Claimant ID in the disclosed scheduler roster. -/
  claimant : UInt64
  /-- Held assignments, including those awaiting settlement after completion. -/
  held : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- The measured population can include work unrelated to the route. -/
public inductive LoadDomain where
  /-- One process. -/
  | process
  /-- Processes attributed to a shared owner. -/
  | ownedProcesses
  /-- Aggregate accounting for a resource group. -/
  | resourceGroup
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Final gauge with the provider's meaning of bytes. -/
public inductive LoadMemory where
  /-- Memory charged to the population. -/
  | charged (bytes : Nat)
  /-- Physical footprint reported by the provider. -/
  | physicalFootprint (bytes : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- A stale endpoint gives timing evidence alone. Unavailable covers
transport, decoding or clock loss. Only accepted intervals supply quantities. -/
public inductive LoadSample where
  /-- No pair could be read or the guard or time source failed. -/
  | unavailable
  /-- Decoded data failed identity, time or counter checks. -/
  | rejected
  /-- Only the final UTC timestamp survives expiry. -/
  | stale (lastAtMs : Nat)
  /-- UTC endpoint, elapsed and charged CPU microseconds, rounded-up milli-threads and final gauge. -/
  | recent (lastAtMs elapsedUsec cpuUsec cpuMilli : Nat) (memory : Option LoadMemory)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Independently measured population at a UTC cut. The operator supplies
a public label separate from private meter coordinates. -/
public structure RouteLoad where
  /-- Scheduler route in the disclosed roster. -/
  claimant : UInt64
  /-- Public label for the measured population. -/
  population : String
  /-- Kind of population identified by the expected meter. -/
  domain : LoadDomain
  /-- UTC cut after sampling and rechecking activation, when available. -/
  cutMs : Option Nat
  /-- Independent result for this route at the indicated cut. -/
  sample : LoadSample
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Configured roles, shared limits and one jobset listing. Pool usage and
the listing are separate observations. No cross-provider snapshot is assumed. -/
public structure Operations where
  /-- Configured delegation mode. -/
  mode : OperationMode
  /-- Configured execution routes visible here. Tools and stores alone add no entries. -/
  machines : Array Machine
  /-- One summary per configured jobset. -/
  jobsets : Array Summary
  /-- Shared producer limit, if configured. -/
  evaluationSlots : Option Nat := none
  /-- Shared realization limit, if configured. -/
  realizationSlots : Option Nat := none
  /-- The delegation paths, absent when the runtime does not report them. -/
  topology : Option Topology := none
  /-- Whole-pool reservation units sampled independently of the jobset listing.
  When absent the gateway has no observation to publish. -/
  resources : Option (Array PoolResource) := none
  /-- Configured scheduler realization claimants in route order, when disclosed.
  This inventory supplies no placement, availability or capacity evidence. -/
  realizationRoutes : Option (Array UInt64) := none
  /-- Optional checks in the disclosed realization roster's order. -/
  realizationChecks : Option (Array RouteObservation) := none
  /-- One count per disclosed realization route in order. Missing means no
  reading. A successful reading includes routes with zero holds. -/
  realizationHolds : Option (Array RouteHold) := none
  /-- When enabled, one independent observation per route in order. -/
  realizationLoads : Option (Array RouteLoad) := none

/-- Reason a shared pool dimension or direct worker pool is currently saturated. -/
public inductive PoolBlockingReason where
  /-- A named shared reservation resource has zero remaining units. -/
  | resourceSaturated (name : String) (capacity : Nat)
  /-- A direct gateway worker pool has reached its concurrent call limit. -/
  | machinePoolSaturated (role : MachineRole) (name : String) (slots : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Reason an observed scheduler realization route has a pending concern or block. -/
public inductive RouteBlockingReason where
  /-- The route check did not return a valid reply within its deadline. -/
  | probeUnconfirmed
  /-- The route check was skipped because the shared probe budget expired. -/
  | probeSkipped
  /-- The route still holds unreleased assignment grants. -/
  | holdsActive (held : Nat)
  /-- Resource telemetry could not be collected for this route. -/
  | loadUnavailable
  /-- Resource telemetry failed validation checks. -/
  | loadRejected
  /-- Resource telemetry was older than the freshness threshold at `lastAtMs`. -/
  | loadStale (lastAtMs : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Derived readiness diagnostic for one disclosed scheduler realization route. -/
public structure RouteStatusSummary where
  /-- Claimant ID in the disclosed realization roster. -/
  claimant : UInt64
  /-- True iff no probe, hold, or telemetry blocking reason applies. -/
  ready : Bool
  /-- Structured reasons observed for this route. -/
  blockingReasons : Array RouteBlockingReason
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Collect all saturated shared resources and direct machine pools in `ops`. -/
@[expose] public def Operations.poolBlockingReasons (ops : Operations) :
    Array PoolBlockingReason :=
  let resReasons := (ops.resources.getD #[]).filterMap fun r =>
    if r.free == 0 then some (.resourceSaturated r.name r.capacity) else none
  let machReasons := ops.machines.filterMap fun m =>
    match m.slots, m.inUse with
    | some slots, some used =>
      if used ≥ slots then some (.machinePoolSaturated m.role m.name slots) else none
    | _, _ => none
  resReasons ++ machReasons

/-- Derive per-route blocking summaries aligned with `ops.realizationRoutes`. -/
@[expose] public def Operations.routeBlockingSummaries (ops : Operations) :
    Option (Array RouteStatusSummary) :=
  ops.realizationRoutes.map fun routes =>
    routes.map fun claimant =>
      let checkReasons :=
        match (ops.realizationChecks.getD #[]).find? (·.claimant == claimant) with
        | some ⟨_, .unconfirmed⟩ => #[RouteBlockingReason.probeUnconfirmed]
        | some ⟨_, .skipped⟩ => #[RouteBlockingReason.probeSkipped]
        | _ => #[]
      let holdReasons :=
        match (ops.realizationHolds.getD #[]).find? (·.claimant == claimant) with
        | some ⟨_, held⟩ => if held > 0 then #[RouteBlockingReason.holdsActive held] else #[]
        | none => #[]
      let loadReasons :=
        match (ops.realizationLoads.getD #[]).find? (·.claimant == claimant) with
        | some row =>
          match row.sample with
          | .unavailable => #[RouteBlockingReason.loadUnavailable]
          | .rejected => #[RouteBlockingReason.loadRejected]
          | .stale lastAtMs => #[RouteBlockingReason.loadStale lastAtMs]
          | .recent .. => #[]
        | none => #[]
      let reasons := checkReasons ++ holdReasons ++ loadReasons
      ⟨claimant, reasons.isEmpty, reasons⟩

/-- Every derived route summary marks `ready = true` iff its blocking reasons are empty. -/
public theorem Operations.routeBlockingSummaries_ready_iff (ops : Operations)
    (summaries : Array RouteStatusSummary) (row : RouteStatusSummary)
    (hsum : ops.routeBlockingSummaries = some summaries) (hmem : row ∈ summaries) :
    row.ready = true ↔ row.blockingReasons.isEmpty = true := by
  unfold routeBlockingSummaries at hsum
  cases hroutes : ops.realizationRoutes with
  | none => simp [hroutes] at hsum
  | some routes =>
    simp [hroutes] at hsum
    subst hsum
    obtain ⟨_, _, rfl⟩ := Array.mem_map.mp hmem
    rfl

end Hydra.Jobset
