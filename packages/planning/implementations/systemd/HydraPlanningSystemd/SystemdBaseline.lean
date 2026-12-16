module

public import HydraPlanning.Planning.Baseline.Json
public import HydraMeteringLinux.SystemdTelemetry
import all HydraMetering.PhaseSampler
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST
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

/-- Calibration delay consumes freshness even when management calls
between the last meter read and export are slow. The endpoint is rounded
down once, after subtracting that delay. -/
public theorem endpointMs_iff (utc mono last ms : Nat) :
    endpointMs utc mono last = some ms ↔
      last ≤ mono ∧ ms * 1000 + (mono - last) ≤ utc ∧
      utc < (ms + 1) * 1000 + (mono - last) := by
  unfold endpointMs
  split <;> simp <;> omega

private def validBoot (id : String) : Bool :=
  (id.splitOn "-").map String.length == [8, 4, 4, 4, 12] &&
    id.all (fun c => c == '-' || c.isDigit || ('a' ≤ c && c ≤ 'f')) &&
    id.any (fun c => c != '-' && c != '0')

/-- Require a valid CPU interval unless the caller explicitly accepts
a final memory gauge when a CPU endpoint is unavailable. Never ignore
a measured decrease. -/
public def accepts (allowMemoryOnly : Bool) (first last : PhaseSampler.Reading) : Bool :=
  (PhaseSampler.interval first last).any fun point =>
    point.cpuUsec.isSome ||
      (allowMemoryOnly && (first.cpuUsec.isNone || last.cpuUsec.isNone) && point.memoryBytes.isSome)

/-- Exact readings required by the collector after checking the service
and boot identities. A measured zero satisfies either observation. -/
public theorem accepts_iff (allowMemoryOnly : Bool) (first last : PhaseSampler.Reading) :
    accepts allowMemoryOnly first last = true ↔
      first.incarnation = last.incarnation ∧ first.clockUsec < last.clockUsec ∧
        ((∃ a b, first.cpuUsec = some a ∧ last.cpuUsec = some b ∧ a ≤ b) ∨
          (allowMemoryOnly = true ∧ (first.cpuUsec = none ∨ last.cpuUsec = none) ∧
            last.memoryBytes.isSome = true)) := by
  cases h : first.cpuUsec <;> cases k : last.cpuUsec <;>
    simp [accepts, PhaseSampler.interval, h, k, guard, failure]
  all_goals split <;> simp_all <;> grind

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

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem endpoints {s t : Token} {source : SystemdTelemetry.Attachment}
    {worker : String} {bootId : IO String} {wait : IO Unit} {allow : Bool} {pair : Baseline.Pair}
    (ok : collect source worker bootId wait allow s = .ok pair t) :
    pair.meter.scope = source.scope ∧ pair.meter.incarnation = source.invocation ∧
    pair.meter.worker = worker ∧ accepts allow pair.first pair.last = true ∧
    ∃ a b c d, source.read a = .ok (some pair.first) b ∧ wait b = .ok () c ∧
      source.read c = .ok (some pair.last) d := by
  unfold collect at ok
  obtain ⟨_, _, _, body⟩ := EST.bind_ok.mp ok
  split at body
  case isFalse => obtain ⟨_, _, failed, _⟩ := EST.bind_ok.mp body; cases failed
  obtain ⟨_, _, first, body⟩ := EST.bind_ok.mp body
  split at body <;> try cases body
  obtain ⟨_, _, slept, body⟩ := EST.bind_ok.mp body
  obtain ⟨_, _, last, body⟩ := EST.bind_ok.mp body
  split at body <;> try cases body
  rename_i reading
  obtain ⟨utcNow, _, _, body⟩ := EST.bind_ok.mp body
  generalize utcNow.toNanosecondsSinceUnixEpoch.val = ns at body
  cases ns <;> try cases body
  rename_i nanos
  obtain ⟨mono, _, _, body⟩ := EST.bind_ok.mp body
  generalize endpointMs (nanos / 1000) (mono / 1000) reading.clockUsec = stamp at body
  cases stamp <;> try cases body
  obtain ⟨_, _, _, body⟩ := EST.bind_ok.mp body
  split at body
  case isFalse => obtain ⟨_, _, failed, _⟩ := EST.bind_ok.mp body; cases failed
  split at body
  case isFalse =>
    split at body <;> obtain ⟨_, _, failed, _⟩ := EST.bind_ok.mp body <;> cases failed
  cases body
  exact ⟨rfl, rfl, rfl, by assumption, _, _, _, _, first, slept, last⟩

/-- A successful pinned pair comes from both reads of this exact attachment,
with the supplied wait in between. Its scope includes the observed epoch and
its worker, boot and meter agree with the independently supplied policy. -/
public theorem Pin.collected {s t : Token} {pin : Pin} {systemctl mount : System.FilePath}
    {unit worker : String} {wait : IO Unit} {allow : Bool} {pair : Baseline.Pair}
    (ok : pin.collect systemctl mount unit worker wait allow s = .ok pair t) :
    pair.meter = pin.expected ∧ pair.meter.worker = worker ∧
    pair.first.incarnation = pin.expected.incarnation ∧
    pair.last.incarnation = pin.expected.incarnation ∧
    accepts allow pair.first pair.last = true ∧
    ∃ source u, SystemdTelemetry.attachPinned systemctl mount unit pin.expected.incarnation
      (some pin.stat) s = .ok (some source) u ∧ source.epoch.isSome = true ∧
      pair.meter.scope = source.scope ∧ pair.meter.incarnation = source.invocation ∧
      (∀ other : SystemdTelemetry.Attachment, source.cgroup = other.cgroup →
        other.scope = pin.expected.scope → source.epoch = other.epoch) ∧
      SystemdBaseline.collect source worker (IO.FS.readFile "/proc/sys/kernel/random/boot_id")
        wait allow u = .ok pair t ∧
      ∃ a b c d, source.read a = .ok (some pair.first) b ∧ wait b = .ok () c ∧
        source.read c = .ok (some pair.last) d := by
  unfold Pin.collect at ok
  obtain ⟨_, _, opened, body⟩ := EST.bind_ok.mp ok
  split at body <;> try cases body
  split at body
  case isFalse => obtain ⟨_, _, failed, _⟩ := EST.bind_ok.mp body; cases failed
  rename_i matched
  obtain ⟨_, _, sampled, body⟩ := EST.bind_ok.mp body
  split at body
  case isFalse => obtain ⟨_, _, failed, _⟩ := EST.bind_ok.mp body; cases failed
  rename_i same
  cases body
  obtain ⟨scope, invocation, owner, valid, reads⟩ := endpoints sampled
  have continuous := ((accepts_iff ..).mp valid).1
  exact ⟨same.1, owner, same.2, continuous.symm.trans same.2, valid,
    _, _, opened, (by simp at matched; exact matched.1),
    scope, invocation, fun _ path other => SystemdTelemetry.Attachment.epoch_eq path
      (scope.symm.trans ((congrArg (·.scope) same.1).trans other.symm)), sampled, reads⟩

end Hydra.Controller.Planning.SystemdBaseline
