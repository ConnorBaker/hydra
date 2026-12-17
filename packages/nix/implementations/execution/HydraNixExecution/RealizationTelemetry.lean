module

import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST
public import HydraWorkerFilesystem.ExecutionBoundary
public import HydraNixExecution.NixExecutionBoundary.SystemdUnit
public import HydraMetering.PhaseRecording
public import HydraMeteringLinux.SystemdTelemetry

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

/-- The exact grant lookup supplies the occurrence from which the managed
executor derives its build service. Worker and work key remain metadata. -/
public theorem Target.openAdmitted_exact {boundary : Boundary} {binding : Binding}
    {worker workKey : String} {target : Target} {s t : ST.Internal.Void IO.RealWorld}
    (ok : openAdmitted boundary binding worker workKey s = .ok target t) :
    boundary.observesUnjoinedAdmission binding s = .ok true t ∧
    target.identity = boundary.identity binding ∧
    target.unit = NixExecutionBoundary.buildUnitName target.identity ∧
    target.attempt = s!"{binding.key.request}/{binding.key.generation}" ∧
    target.worker = worker ∧ target.workKey = workKey := by
  unfold openAdmitted at ok
  split at ok
  · obtain ⟨answer, _, read, ok⟩ := Hydra.EST.bind_ok.mp ok
    cases answer <;> cases ok
    exact ⟨read, rfl, rfl, rfl, rfl, rfl⟩
  · cases ok

/-- Decorate an attachment with the target metadata after the caller verifies its origin. -/
@[expose] public def sourceFor (target : Target) (attached : Hydra.Usage.SystemdTelemetry.Attachment) : Source :=
  {
    execution := ⟨target.identity.boundary, target.attempt, target.identity.occurrence⟩
    incarnation := attached.invocation
    worker := target.worker
    workKey := target.workKey
    scope := attached.scope
    clock := .elapsed
    read := attached.read
  }

/-- Bind the admitted build's exact service name to its first observed
invocation. The local execution boundary owns this unit for the occurrence. -/
public def openSystemd (systemctl cgroupRoot : System.FilePath) (target : Target) : IO (Option Source) := do
  let some attached ← Hydra.Usage.SystemdTelemetry.attach systemctl cgroupRoot target.unit
    | return none
  return some (sourceFor target attached)

/-- Ask the manager for the named invocation’s positive, nonfuture monotonic start. -/
public def readLaunchUsec (systemctl : System.FilePath) (unit invocation : String) : IO (Option Nat) := do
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
  let some start ← readLaunchUsec systemctl target.unit source.incarnation | return none
  Hydra.Usage.PhaseRecording.collectFrom source .launch start limit wait

open Hydra.Usage

/-- Independent Linux launch evidence, retained unchanged across retries. -/
public structure Pin where
  /-- Absolute GNU stat executable for device and inode checks. -/
  stat : System.FilePath
  /-- Original service invocation, witnessed outside the sampler. -/
  invocation : String
  /-- Cgroup scope including boot ID, device and inode. -/
  scope : Hydra.Usage.PhaseProfile.Scope
  /-- Service main-process start on the collector's monotonic clock. -/
  launchUsec : Nat
  deriving Lean.FromJson

/-- A complete CPU observation within the requested sampling window.
The unobserved tails are never counted. Memory remains an optional gauge. -/
@[expose] public def Pin.complete (pin : Pin) (target : Target) (limit : Nat)
    (recording : PhaseRecording.Recording) : Prop :=
  let p := recording.profile
  recording.reference = .launch ∧ recording.stopped = .sampleLimit ∧
  p.kind = .realization ∧ p.clock = some .elapsed ∧ p.scope = some pin.scope ∧
  p.citation.build = pin.invocation ∧ p.citation.worker = target.worker ∧
  p.citation.key = target.workKey ∧
  p.execution = ⟨target.identity.boundary, target.attempt, target.identity.occurrence⟩ ∧
  0 < limit ∧ p.points.size = limit ∧ p.points.all (·.cpuUsec.isSome) = true

public instance (pin : Pin) (target : Target) (limit : Nat) (recording : PhaseRecording.Recording) :
    Decidable (pin.complete target limit recording) := by
  unfold Pin.complete
  exact inferInstance

/-- A failed pin, incomplete CPU series or changed service start cannot
supply a pinned recording. The caller never retries through a weaker path. -/
public def Pin.collect (pin : Pin) (systemctl cgroupRoot : System.FilePath) (target : Target)
    (limit : Nat) (wait : IO Unit) : IO (Option PhaseRecording.Recording) := do
  let some attached ← SystemdTelemetry.attachPinned systemctl cgroupRoot target.unit
      pin.invocation (some pin.stat) | return none
  unless attached.scope = pin.scope do return none
  unless (← readLaunchUsec systemctl target.unit pin.invocation) = some pin.launchUsec do return none
  let some recording ← PhaseRecording.collectFrom (sourceFor target attached) .launch pin.launchUsec limit wait
    | return none
  unless pin.complete target limit recording do return none
  unless (← readLaunchUsec systemctl target.unit pin.invocation) = some pin.launchUsec do return none
  return some recording

/-- The successful sampler uses the originally named service, the same
launch observation on both sides, and an attachment with a directory epoch.
Hidden replacement between observations and provider truth are external. -/
public theorem Pin.collect_exact {pin : Pin} {ctl root : System.FilePath} {target : Target}
    {limit : Nat} {wait : IO Unit} {recording : PhaseRecording.Recording}
    {s t : ST.Internal.Void IO.RealWorld}
    (ok : pin.collect ctl root target limit wait s = .ok (some recording) t) :
    pin.complete target limit recording ∧
    ∃ attached a b c,
      SystemdTelemetry.attachPinned ctl root target.unit pin.invocation (some pin.stat) s =
        .ok (some attached) a ∧
      attached.unit = target.unit ∧ attached.invocation = pin.invocation ∧
      attached.epoch.isSome ∧ attached.scope = pin.scope ∧
      readLaunchUsec ctl target.unit pin.invocation a = .ok (some pin.launchUsec) b ∧
      PhaseRecording.collectFrom (sourceFor target attached) .launch pin.launchUsec limit wait b =
        .ok (some recording) c ∧
      readLaunchUsec ctl target.unit pin.invocation c = .ok (some pin.launchUsec) t := by
  unfold collect at ok
  obtain ⟨_ | attached, a, opened, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  rename_i scopeEq
  obtain ⟨_, b, before, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i first
  obtain ⟨_ | observed, c, collected, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  rename_i full
  obtain ⟨_, _, after, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i last
  cases ok
  obtain ⟨unitName, invocation, epoch, _⟩ := SystemdTelemetry.pinned opened
  exact ⟨full, attached, a, b, c, opened, unitName, invocation, epoch rfl, scopeEq,
    first ▸ before, collected, last ▸ after⟩

end Hydra.Agent.RealizationTelemetry
