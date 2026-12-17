module

public import HydraMetering.PhaseSampler
import HydraMeteringLinux.CgroupV2
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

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
    invocation.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

/-- Query both the invocation and group for the named unit. -/
public def observeUnit (executable : System.FilePath) (unit : String) : IO (Option UnitObservation) := do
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
    guard (validInvocation invocation)
    let reported ← field "ControlGroup"
    let "" :: relative := reported.splitOn "/" | none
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

/-- At a fixed cgroup path, the scope distinguishes both epoch changes and
loss of the optional epoch check. -/
public theorem Attachment.epoch_eq {a b : Attachment} (path : a.cgroup = b.cgroup)
    (same : a.scope = b.scope) : a.epoch = b.epoch := by
  have h := congrArg PhaseProfile.Scope.identity same
  simp only [scope, path, String.append_right_inj] at h
  cases x : a.epoch <;> cases y : b.epoch <;>
    simp [x, y, String.append_right_inj] at h ⊢
  · exact h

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
  return some ⟨unit, attached.invocation, attached.cgroup, none, read⟩

private def epochAt (stat directory : System.FilePath) : IO (Option String) := do
  let .ok boot ← (IO.FS.readFile "/proc/sys/kernel/random/boot_id").toBaseIO | return none
  let boot := boot.trimAscii.toString
  unless boot.length == 36 && boot.toList.all ("0123456789abcdef-".contains ·) do return none
  let .ok result ← (IO.Process.output {
    cmd := stat.toString
    args := #["-L", "--format=%d:%i", "--", directory.toString] }).toBaseIO | return none
  if result.exitCode != 0 then return none
  return do
    let [device, inode] := result.stdout.trimAscii.toString.splitOn ":" | none
    let dev ← device.toNat?
    let ino ← inode.toNat?
    guard (ino > 0)
    return s!"{boot}:{dev}:{ino}"

private def reread (file : Option IO.FS.Handle) (parse : String → Except String Nat) :
    IO (Option Nat) := do
  let some file := file | return none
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
    IO (Option Attachment) := do
  if stat.any (!·.isAbsolute) then return none
  let some bound ← attach systemctl cgroupRoot unit (some expectedInvocation) | return none
  let directory := cgroupRoot / bound.cgroup
  let epoch ← directoryEpoch stat directory
  if stat.isSome && epoch.isNone then return none
  let (cpu, memory) ← openCounters directory
  let same : IO Bool := do return (← directoryEpoch stat directory) == epoch
  unless ← same do return none
  let expected : UnitObservation := ⟨bound.invocation, bound.cgroup⟩
  unless (← observeUnit systemctl unit) == some expected do return none
  let read := do
    unless (← observeUnit systemctl unit) == some expected && (← same) do return none
    let usage ← reread cpu (counter "usage_usec")
    let bytes ← reread memory parseMemory
    let stamp := (← IO.monoNanosNow) / 1000
    unless (← same) && (← observeUnit systemctl unit) == some expected do return none
    return some (⟨bound.invocation, stamp, usage, none, bytes⟩ : Reading)
  return some { bound with epoch, read }

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem initial {ctl root unit invocation meter} {s t : Token}
    (ok : attach ctl root unit (some invocation) s = .ok (some meter) t) :
    meter.unit = unit ∧ meter.invocation = invocation ∧
    observeUnit ctl unit s = .ok (some ⟨invocation, meter.cgroup⟩) t := by
  unfold attach at ok
  split at ok
  · obtain ⟨result, u, first, rest⟩ := Hydra.EST.bind_ok.mp ok
    cases result with
    | none => cases rest
    | some view =>
      dsimp only at rest
      split at rest
      · cases rest
      rename_i same
      simp at same
      cases rest
      exact ⟨rfl, same.symm, by rw [same]; exact first⟩
  · cases ok

/-- A returned attachment has two matching manager observations around
the actual counter opens. When configured, both directory checks also
returned its recorded epoch. No claim is made about intervening changes. -/
public theorem pinned {ctl root unit invocation stat meter} {s t : Token}
    (ok : attachPinned ctl root unit invocation stat s = .ok (some meter) t) :
    meter.unit = unit ∧ meter.invocation = invocation ∧
    (stat.isSome → meter.epoch.isSome) ∧
    ∃ a b counters c d,
      observeUnit ctl unit s = .ok (some ⟨invocation, meter.cgroup⟩) a ∧
      directoryEpoch stat (root / meter.cgroup) a = .ok meter.epoch b ∧
      openCounters (root / meter.cgroup) b = .ok counters c ∧
      directoryEpoch stat (root / meter.cgroup) c = .ok meter.epoch d ∧
      observeUnit ctl unit d = .ok (some ⟨invocation, meter.cgroup⟩) t := by
  unfold attachPinned at ok
  split at ok
  · cases ok
  obtain ⟨bound, a, seen, rest⟩ := Hydra.EST.bind_ok.mp ok
  cases bound with
  | none => cases rest
  | some first =>
    obtain ⟨named, rfl, opening⟩ := initial seen
    obtain ⟨epoch, b, before, rest⟩ := Hydra.EST.bind_ok.mp rest
    split at rest
    · cases rest
    rename_i present
    obtain ⟨counters, c, opened, rest⟩ := Hydra.EST.bind_ok.mp rest
    obtain ⟨same, d, checked, rest⟩ := Hydra.EST.bind_ok.mp rest
    obtain ⟨again, e, after, compare⟩ := Hydra.EST.bind_ok.mp checked
    cases compare
    split at rest
    · rename_i unchanged
      obtain ⟨last, u, closed, returned⟩ := Hydra.EST.bind_ok.mp rest
      split at returned
      · rename_i equal
        cases returned
        simp at unchanged equal present
        exact ⟨named, rfl, fun h => Option.isSome_iff_ne_none.mpr (present h), a, b, counters, c, d, opening, before, opened,
          by rw [← unchanged]; exact after, by rw [← equal]; exact closed⟩
      · cases returned
    · cases rest

/-- Even when the directory epoch agrees, a crossed or unavailable
closing manager observation returns no attachment at that same cut. -/
public theorem manager_changed {ctl root unit invocation} {stat : Option System.FilePath} {bound epoch counters last}
    {s a b c d t : Token}
    (configured : stat.any (fun path : System.FilePath => !path.isAbsolute) = false)
    (opening : attach ctl root unit (some invocation) s = .ok (some bound) a)
    (before : directoryEpoch stat (root / bound.cgroup) a = .ok epoch b)
    (present : stat.isSome → epoch.isSome)
    (opened : openCounters (root / bound.cgroup) b = .ok counters c)
    (after : directoryEpoch stat (root / bound.cgroup) c = .ok epoch d)
    (closing : observeUnit ctl unit d = .ok last t)
    (crossed : last ≠ some ⟨bound.invocation, bound.cgroup⟩) :
    attachPinned ctl root unit invocation stat s = .ok none t := by
  unfold attachPinned
  rw [configured, ite_eq_right (by decide)]
  erw [Hydra.EST.bind_of_ok _ opening]
  dsimp only
  erw [Hydra.EST.bind_of_ok _ before]
  have missing : (stat.isSome && epoch.isNone) = false := by
    cases stat <;> cases epoch <;> simp_all
  simp only [missing, Bool.false_eq_true, ↓reduceIte]
  erw [Hydra.EST.bind_of_ok _ opened]
  have check : (do return (← directoryEpoch stat (root / bound.cgroup)) == epoch : IO Bool) c =
      .ok true d := by
    erw [Hydra.EST.bind_of_ok _ after]
    rw [beq_self_eq_true]
    rfl
  erw [Hydra.EST.bind_of_ok _ check]
  simp only [↓reduceIte]
  erw [Hydra.EST.bind_of_ok _ closing]
  simp only [beq_iff_eq, crossed, ↓reduceIte]
  rfl

end Hydra.Usage.SystemdTelemetry
