module

public import HydraMetering.PhaseSampler
import HydraFoundation.Hex
import HydraMeteringLinux.CgroupV2

/-! Read-only Linux telemetry for a systemd service. The caller supplies an
exact unit and trusted local manager and cgroup mount. The manager must give
each start a fresh invocation ID and keep its cgroup stable for that lifetime.
The samples alone establish neither admission nor quiescence. -/

namespace Hydra.Usage.SystemdTelemetry

open Hydra.Usage.PhaseSampler (Reading)

open Hydra.Usage.CgroupV2 (counter readCounter)

/-- The two fields checked from one manager response. -/
public structure UnitObservation where
  /-- Nonzero invocation identifier reported for this service. -/
  invocation : String
  /-- Group path relative to the trusted mount. -/
  cgroup : System.FilePath
  deriving DecidableEq

/-- The nonzero lower-case hexadecimal form emitted by systemd. -/
public def validInvocation (invocation : String) : Bool :=
  invocation.length == 32 && invocation.any (· != '0') &&
    invocation.all Hydra.Hex.isLowerHexDigit

/-- Query both the invocation and group for the named unit. -/
public def observeUnit (executable : System.FilePath) (unit : String) : IO (Option UnitObservation) :=
  OptionT.run do
    let result ← (IO.Process.output { cmd := executable.toString, args := #["show",
      "--property=InvocationID", "--property=ControlGroup", "--", unit] }).toBaseIO
    let output ← OptionT.mk (pure result.toOption)
    guard (output.exitCode == 0)
    let lines := (output.stdout.splitOn "\n").filter (!·.isEmpty)
    guard (lines.length == 2)
    let field := fun key => do
      let line ← lines.find? (·.startsWith (key ++ "="))
      let [_, value] := line.splitOn "=" | none
      return value
    let invocation ← OptionT.mk (pure (field "InvocationID"))
    guard (validInvocation invocation)
    let reported ← OptionT.mk (pure (field "ControlGroup"))
    let "" :: relative := reported.splitOn "/" | failure
    guard (!reported.contains '\x00' && relative.getLast? == some unit &&
      relative.all (fun segment => !segment.isEmpty && segment != "." && segment != ".."))
    return ⟨invocation, System.FilePath.mk (String.intercalate "/" relative)⟩

private def parseMemory (value : String) : Except String Nat := do
  let some bytes := value.trimAscii.toNat? | throw "invalid memory.current value"
  return bytes

private def readMeters (directory : System.FilePath) (invocation : String) : IO Reading := do
  let cpu ← readCounter (directory / "cpu.stat") (counter "usage_usec")
  let memory ← readCounter (directory / "memory.current") parseMemory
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
  /-- Boot, device and inode when an epoch check is configured. -/
  epoch : Option String
  /-- Elapsed monotonic time, cumulative CPU and current charged memory. -/
  read : IO (Option Reading)

/-- The charged resource group includes descendants of the service. -/
public def Attachment.scope (attached : Attachment) : PhaseProfile.Scope :=
  let suffix := match attached.epoch with
    | none => ""
    | some epoch => "/@" ++ epoch
  ⟨"linux-cgroup-v2", attached.cgroup.toString ++ suffix, .resourceGroup, some .charged⟩

/-- An optional expected invocation binds the meter to an independently
witnessed start. Recheck both the path and invocation around every sample.
An unavailable counter leaves just that metric unknown. -/
public def attach (systemctl cgroupRoot : System.FilePath) (unit : String)
    (expectedInvocation : Option String := none) : IO (Option Attachment) := do
  unless systemctl.isAbsolute && cgroupRoot.isAbsolute do
    throw (IO.userError "telemetry requires absolute systemctl and cgroup paths")
  OptionT.run do
    let observe := observeUnit systemctl unit
    let attached ← OptionT.mk observe
    guard (expectedInvocation.all (· == attached.invocation))
    let read := OptionT.run do
      guard ((← observe) == some attached)
      let sample ← OptionT.lift (readMeters (cgroupRoot / attached.cgroup) attached.invocation)
      guard ((← observe) == some attached)
      return sample
    return ⟨unit, attached.invocation, attached.cgroup, none, read⟩

private def epochAt (stat directory : System.FilePath) : IO (Option String) := OptionT.run do
  let boot ← OptionT.mk ((·.toOption) <$> (IO.FS.readFile "/proc/sys/kernel/random/boot_id").toBaseIO)
  let boot := boot.trimAscii.toString
  guard (boot.length == 36 && boot.toList.all (fun c => c == '-' || Hydra.Hex.isLowerHexDigit c))
  let result ← OptionT.mk ((·.toOption) <$> (IO.Process.output {
    cmd := stat.toString
    args := #["-L", "--format=%d:%i", "--", directory.toString] }).toBaseIO)
  guard (result.exitCode == 0)
  let [device, inode] := result.stdout.trimAscii.toString.splitOn ":" | failure
  let dev ← OptionT.mk (pure device.toNat?)
  let ino ← OptionT.mk (pure inode.toNat?)
  guard (ino > 0)
  return s!"{boot}:{dev}:{ino}"

private def reread (file : Option IO.FS.Handle) (parse : String → Except String Nat) :
    IO (Option Nat) := OptionT.run do
  let file ← OptionT.mk (pure file)
  OptionT.mk do
    try
      file.rewind
      return (parse (← file.readToEnd)).toOption
    catch _ => return none

/-- Inspect the directory identity, leaving path-only observations unlabeled. -/
public def directoryEpoch (stat : Option System.FilePath) (directory : System.FilePath) :
    IO (Option String) :=
  match stat with
  | none => pure none
  | some executable => epochAt executable directory

/-- Open each counter once. A missing handle makes only its own metric unknown. -/
public def openCounters (directory : System.FilePath) :
    IO (Option IO.FS.Handle × Option IO.FS.Handle) := do
  let cpu := (← (IO.FS.Handle.mk (directory / "cpu.stat") .read).toBaseIO).toOption
  let memory := (← (IO.FS.Handle.mk (directory / "memory.current") .read).toBaseIO).toOption
  return (cpu, memory)

/-- Keep one open handle per available counter for a single sequential sampler.
Check the unit around opening before returning a binding. With an absolute GNU
stat executable, bracket opening and each reading with the boot, device and
directory inode and include these observations in the scope. This detects
observed replacement, not reuse of an inode or changes hidden between checks. -/
public def attachPinned (systemctl cgroupRoot : System.FilePath) (unit : String)
    (expectedInvocation : String) (stat : Option System.FilePath := none) :
    IO (Option Attachment) := OptionT.run do
  guard (!stat.any (!·.isAbsolute))
  let bound ← OptionT.mk (attach systemctl cgroupRoot unit (some expectedInvocation))
  let directory := cgroupRoot / bound.cgroup
  let epoch ← OptionT.lift (directoryEpoch stat directory)
  guard (!(stat.isSome && epoch.isNone))
  let (cpu, memory) ← OptionT.lift (openCounters directory)
  let same : IO Bool := do return (← directoryEpoch stat directory) == epoch
  guard (← OptionT.lift same)
  let expected : UnitObservation := ⟨bound.invocation, bound.cgroup⟩
  guard ((← OptionT.lift (observeUnit systemctl unit)) == some expected)
  let read := OptionT.run do
    guard ((← OptionT.lift (observeUnit systemctl unit)) == some expected && (← OptionT.lift same))
    let usage ← OptionT.lift (reread cpu (counter "usage_usec"))
    let bytes ← OptionT.lift (reread memory parseMemory)
    let stamp := (← OptionT.lift (IO.monoNanosNow : IO Nat)) / 1000
    guard ((← OptionT.lift same) && (← OptionT.lift (observeUnit systemctl unit)) == some expected)
    return (⟨bound.invocation, stamp, usage, none, bytes⟩ : Reading)
  return { bound with epoch, read }

end Hydra.Usage.SystemdTelemetry
