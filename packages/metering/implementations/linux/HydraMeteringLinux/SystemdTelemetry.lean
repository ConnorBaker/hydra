module

public import HydraMetering.PhaseSampler
import HydraMeteringLinux.CgroupV2

/-! Read-only Linux telemetry for a systemd service. The caller supplies an
exact unit and trusted local manager and cgroup mount. The manager must give
each start a fresh invocation ID and keep its cgroup stable for that lifetime.
The samples alone establish neither admission nor quiescence. -/

namespace Hydra.Usage.SystemdTelemetry

open Hydra.Usage.PhaseSampler (Reading)
open Hydra.Usage.CgroupV2 (counter readCounter)

private structure UnitObservation where
  invocation : String
  cgroup : System.FilePath
  deriving DecidableEq

private def observeUnit (executable : System.FilePath) (unit : String) : IO (Option UnitObservation) := do
  let result ← (IO.Process.output { cmd := executable.toString, args := #["show",
    "--property=InvocationID", "--property=ControlGroup", "--", unit] }).toBaseIO
  let .ok output := result | return none
  if output.exitCode != 0 then return none
  return do
    let lines := (output.stdout.splitOn "\n").filter (!·.isEmpty)
    guard (lines.length == 2)
    let field := fun key => do
      let line ← lines.find? (·.startsWith (key ++ "="))
      let [_, value] := line.splitOn "=" | none
      return value
    let invocation ← field "InvocationID"
    guard (invocation.length == 32 && invocation.any (· != '0') &&
      invocation.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')))
    let reported ← field "ControlGroup"
    let "" :: relative := reported.splitOn "/" | none
    guard (!reported.contains '\x00' && relative.getLast? == some unit &&
      relative.all (fun segment => !segment.isEmpty && segment != "." && segment != ".."))
    return ⟨invocation, System.FilePath.mk (String.intercalate "/" relative)⟩

private def readMeters (directory : System.FilePath) (invocation : String) : IO Reading := do
  let cpu ← readCounter (directory / "cpu.stat") (counter "usage_usec")
  let memory ← readCounter (directory / "memory.current") fun value => do
    let some bytes := value.trimAscii.toNat? | throw "invalid memory.current value"
    return bytes
  return ⟨invocation, (← IO.monoNanosNow) / 1000, cpu.toOption, none, memory.toOption⟩

/-- One observation source pinned to the service incarnation seen at attachment.
The cgroup path is relative to the supplied cgroup mount. -/
public structure Attachment where
  private mk ::
  /-- Exact unit name requested by the observer. -/
  unit : String
  /-- The manager's identifier for this physical start. -/
  invocation : String
  /-- The pinned control group relative to the trusted mount. -/
  cgroup : System.FilePath
  /-- Elapsed monotonic time, cumulative CPU and current charged memory. -/
  read : IO (Option Reading)

/-- The charged resource group includes descendants of the service. -/
public def Attachment.scope (attached : Attachment) : PhaseProfile.Scope :=
  ⟨"linux-cgroup-v2", attached.cgroup.toString, .resourceGroup, some .charged⟩

/-- An optional expected invocation binds the meter to an independently
witnessed start. Recheck both the path and invocation around every sample.
An unavailable counter leaves just that metric unknown. -/
public def attach (systemctl cgroupRoot : System.FilePath) (unit : String)
    (expectedInvocation : Option String := none) : IO (Option Attachment) := do
  unless systemctl.isAbsolute && cgroupRoot.isAbsolute do
    throw (IO.userError "telemetry requires absolute systemctl and cgroup paths")
  let observe := observeUnit systemctl unit
  let some attached ← observe | return none
  if expectedInvocation.any (· != attached.invocation) then return none
  let read := do
    unless (← observe) == some attached do return none
    let sample ← readMeters (cgroupRoot / attached.cgroup) attached.invocation
    if (← observe) == some attached then return some sample
    return none
  return some ⟨unit, attached.invocation, attached.cgroup, read⟩

end Hydra.Usage.SystemdTelemetry
