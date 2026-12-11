module

public import Hydra.Agent.NixExecutionBoundary
public import Hydra.Usage.PhaseSampler
import Hydra.Usage.CgroupV2

/-! An observer of one managed build service. Reading its cgroup never changes
launch, result, or retirement state. The sampler is run outside that service. -/

namespace Hydra.Agent.RealizationTelemetry

open Hydra.Agent.ExecutionBoundary (Binding Boundary)
open Hydra.Usage.PhaseSampler (Reading Source)
open Hydra.Usage.CgroupV2 (counter readCounter)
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

private structure UnitObservation where
  invocation : String
  cgroup : System.FilePath
  deriving DecidableEq

private def field (output key : String) : Option String := do
  let values := output.splitOn "\n" |>.filterMap fun line => do
    let [name, value] := line.splitOn "=" | none
    if name == key then some value else none
  let [value] := values | none
  return value

private def observeUnit (executable : System.FilePath) (target : Target) : IO (Option UnitObservation) := do
  let result ← (IO.Process.output { cmd := executable.toString, args := #["show",
    "--property=InvocationID", "--property=ControlGroup", "--", target.unit] }).toBaseIO
  let .ok output := result | return none
  if output.exitCode != 0 then return none
  return do
    let invocation ← field output.stdout "InvocationID"
    guard (invocation.length == 32 && invocation.any (· != '0') &&
      invocation.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')))
    let reported ← field output.stdout "ControlGroup"
    let "" :: relative := reported.splitOn "/" | none
    guard (relative.getLast? == some target.unit &&
      relative.all (fun segment => !segment.isEmpty && segment != "." && segment != ".."))
    return ⟨invocation, System.FilePath.mk (String.intercalate "/" relative)⟩

private def readMeters (directory : System.FilePath) (invocation : String) : IO Reading := do
  let cpu ← readCounter (directory / "cpu.stat") (counter "usage_usec")
  let memory ← readCounter (directory / "memory.current") fun value => do
    let some bytes := value.trimAscii.toNat? | throw "invalid memory.current value"
    return bytes
  return ⟨invocation, (← IO.monoNanosNow) / 1000, cpu.toOption, none, memory.toOption⟩

/-- Bind a read-only observer to the active systemd unit. Check the manager's
invocation and path on both sides of the meter read. The cgroup root and
systemctl path belong to the same trusted Linux host. -/
public def openSystemd (systemctl cgroupRoot : System.FilePath) (target : Target) : IO (Option Source) := do
  unless systemctl.isAbsolute && cgroupRoot.isAbsolute do
    throw (IO.userError "telemetry requires absolute systemctl and cgroup paths")
  let some attached ← observeUnit systemctl target | return none
  return some {
    execution := ⟨target.identity.boundary, target.attempt, target.identity.occurrence⟩
    incarnation := attached.invocation
    worker := target.worker
    workKey := target.workKey
    scope := ⟨"linux-cgroup-v2", attached.cgroup.toString, .resourceGroup, some .charged⟩
    clock := .elapsed
    read := do
      unless (← observeUnit systemctl target) == some attached do return none
      let sample ← readMeters (cgroupRoot / attached.cgroup) attached.invocation
      if (← observeUnit systemctl target) == some attached then return some sample
      return none
  }

end Hydra.Agent.RealizationTelemetry
