module

public import HydraPlanning.Planning.Baseline.Json
public import HydraMeteringLinux.SystemdTelemetry
import HydraFoundation.Hex
import HydraMetering.PhaseSampler
import Std.Time

/-! Observe a dedicated allocation on a Linux host. This mode never
attributes the population to individual jobs, grants or clients. -/

namespace Hydra.Controller.Planning.SystemdBaseline

open Hydra.Usage Lean

/-- Wire format shared with the recording forecast and warm pool readers. -/
public abbrev encode := Baseline.Pair.encode

/-- Backdate the UTC calibration to the last meter reading. Reading UTC
before the local elapsed clock conservatively includes the time spent
between those reads when both clocks advance together. Clock alignment,
rate, stability and the accuracy of the counter timestamps are external. -/
public def endpointMs (utcUsec monoUsec lastUsec : Nat) : Option Nat :=
  if lastUsec ≤ monoUsec ∧ monoUsec - lastUsec ≤ utcUsec then
    some ((utcUsec - (monoUsec - lastUsec)) / 1000)
  else none

private def validBoot (id : String) : Bool :=
  (id.splitOn "-").map String.length == [8, 4, 4, 4, 12] &&
    id.all (fun c => c == '-' || Hydra.Hex.isLowerHexDigit c) &&
    id.any (fun c => c != '-' && c != '0')

/-- Require a valid CPU interval unless the caller explicitly accepts
a final memory gauge when a CPU endpoint is unavailable. Never ignore
a measured decrease. -/
public def accepts (allowMemoryOnly : Bool) (first last : PhaseSampler.Reading) : Bool :=
  (PhaseSampler.interval first last).any fun point =>
    point.cpuUsec.isSome ||
      (allowMemoryOnly && (first.cpuUsec.isNone || last.cpuUsec.isNone) && point.memoryBytes.isSome)

/-- Read a single interval from a pinned systemd unit. Both endpoint
reads recheck the manager's invocation and cgroup. CPU is required by default.
The CLI exposes memory-only fallback for one-shot forecasts only.
The caller supplies the host's Linux boot UUID and a worker label. -/
public def collect (source : SystemdTelemetry.Attachment) (worker : String)
    (bootId : IO String) (wait : IO Unit) (allowMemoryOnly : Bool := false) : IO Baseline.Pair := do
  let boot := (← bootId).trimAscii.toString
  unless !worker.trimAscii.isEmpty && validBoot boot do
    throw (IO.userError "expected worker name and valid Linux boot ID")
  let some first ← source.read | throw (IO.userError "no initial unit observation")
  wait
  let some last ← source.read | throw (IO.userError "no final unit observation")
  let .ofNat nanos := (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.val
    | throw (IO.userError "invalid Unix observation time")
  let utc := nanos / 1000
  let some stamp := endpointMs utc ((← IO.monoNanosNow) / 1000) last.clockUsec
    | throw (IO.userError "invalid observation time")
  unless (← bootId).trimAscii.toString == boot do
    throw (IO.userError "Linux boot ID changed")
  unless accepts allowMemoryOnly first last do
    if allowMemoryOnly then throw (IO.userError "invalid population interval or missing measurement")
    throw (IO.userError "expected advancing time and nondecreasing measured CPU")
  return ⟨⟨worker, source.scope, source.invocation, boot⟩, first, last, stamp⟩

/-- Independent meter identity from the forecast or pressure policy. -/
public structure Pin where
  /-- Absolute GNU stat for cgroup directory identity. -/
  stat : System.FilePath
  /-- Includes the cgroup epoch and clock boot identifier. -/
  expected : Hydra.Scheduler.HeldLoad.Meter
  deriving FromJson

/-- Reattach for each pair, keeping one independently configured meter
across all attempts. A failed pin never falls back to a path-only sample. -/
public def Pin.collect (pin : Pin) (systemctl mount : System.FilePath) (unit worker : String)
    (wait : IO Unit) (allowMemoryOnly : Bool := false) : IO Baseline.Pair := do
  let some source ← SystemdTelemetry.attachPinned systemctl mount unit pin.expected.incarnation
      (some pin.stat) | throw (IO.userError "pinned population is unavailable")
  unless source.epoch.isSome && source.scope == pin.expected.scope do
    throw (IO.userError "pinned cgroup epoch changed")
  let pair ← SystemdBaseline.collect source worker (IO.FS.readFile "/proc/sys/kernel/random/boot_id")
    wait allowMemoryOnly
  unless pair.meter = pin.expected ∧ pair.first.incarnation = pin.expected.incarnation do
    throw (IO.userError "pinned population changed")
  return pair

end Hydra.Controller.Planning.SystemdBaseline
