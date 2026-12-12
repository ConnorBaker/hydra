module

public import Hydra.Agent.NixExecutionBoundary
public import Hydra.Usage.PhaseRecording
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

private def launchUsec (systemctl : System.FilePath) (unit invocation : String) : IO (Option Nat) := do
  let result ← IO.Process.output { cmd := systemctl.toString, args := #["show",
    "--property=InvocationID", "--property=ExecMainStartTimestampMonotonic", "--", unit] }
  if result.exitCode != 0 then return none
  let now := (← IO.monoNanosNow) / 1000
  return do
    let lines := (result.stdout.splitOn "\n").filter (!·.isEmpty)
    guard (lines.length == 2 && lines.contains ("InvocationID=" ++ invocation))
    let field := "ExecMainStartTimestampMonotonic="
    let line ← lines.find? (·.startsWith field)
    let start ← (line.drop field.length).toNat?
    guard (0 < start && start ≤ now)
    return start

/-- Launch means creation of the managed build service's main process.
The manager and collector must share one unshifted monotonic clock and the
unit must have a fresh invocation for each start. The delay before the first
reading is unobserved. No interval means no recording. -/
public def collectRecording (systemctl cgroupRoot : System.FilePath) (target : Target)
    (limit : Nat) (wait : IO Unit) : IO (Option Hydra.Usage.PhaseRecording.Recording) := do
  let some source ← openSystemd systemctl cgroupRoot target | return none
  let some start ← launchUsec systemctl target.unit source.incarnation | return none
  let offset ← IO.mkRef (none : Option Nat)
  let read := do
    let some reading ← source.read | return none
    if reading.clockUsec < start then return none
    if (← offset.get).isNone then offset.set (some (reading.clockUsec - start))
    return some reading
  let captured ← collect { source with read } limit wait
  let some profile := captured.profile | return none
  let some delay ← offset.get | return none
  return some ⟨profile, .launch, delay, captured.stopped⟩

end Hydra.Agent.RealizationTelemetry
