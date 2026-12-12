module

public import Hydra.Agent.NixExecutionBoundary
public import Hydra.Usage.SystemdTelemetry

/-! An observer of one managed build service. Reading its cgroup never changes
launch, result, or retirement state. The sampler is run outside that service. -/

namespace Hydra.Agent.RealizationTelemetry

open Hydra.Agent.ExecutionBoundary (Binding Boundary)
open Hydra.Usage.PhaseSampler (Source)
export Hydra.Usage.PhaseSampler (collect interval)

/-- A build unit derived from an exact admitted dispatch in the local boundary. -/
public structure Target where
  private mk ::
  /-- The stable occurrence retained for this assignment and boundary. -/
  identity : Recovery.ExecutionIdentity
  /-- The request generation named by the assignment. -/
  attempt : String
  /-- The unit the managed executor uses for this occurrence. -/
  unit : String
  /-- The scheduler's identifier for the local worker. -/
  worker : String
  /-- An operator's key for grouping comparable workload histories. -/
  workKey : String

/-- Read the exact admission and derive the unit name used by the executor.
The configured worker name and comparison key are measurement metadata. -/
public def Target.openAdmitted (boundary : Boundary) (binding : Binding)
    (worker workKey : String) : IO Target := do
  unless !worker.trimAscii.isEmpty && !workKey.trimAscii.isEmpty do
    throw (IO.userError "telemetry requires a worker and work key")
  unless ← boundary.observesUnjoinedAdmission binding do
    throw (IO.userError "no exact managed admission awaiting a join")
  let identity := boundary.identity binding
  return ⟨identity, s!"{binding.key.request}/{binding.key.generation}",
    NixExecutionBoundary.buildUnitName identity, worker, workKey⟩

/-- Bind the admitted build's exact service name to its first observed
invocation. The local execution boundary owns this unit for the occurrence. -/
public def openSystemd (systemctl cgroupRoot : System.FilePath) (target : Target) : IO (Option Source) := do
  let some attached ← Hydra.Usage.SystemdTelemetry.attach systemctl cgroupRoot target.unit
    | return none
  return some {
    execution := ⟨target.identity.boundary, target.attempt, target.identity.occurrence⟩
    incarnation := attached.invocation
    worker := target.worker
    workKey := target.workKey
    scope := attached.scope
    clock := .elapsed
    read := attached.read
  }

end Hydra.Agent.RealizationTelemetry
