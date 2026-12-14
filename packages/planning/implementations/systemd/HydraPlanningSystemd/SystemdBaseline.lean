module

public import HydraPlanning.Planning.Baseline.Json
public import HydraMeteringLinux.SystemdTelemetry
import all HydraMetering.PhaseSampler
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

end Hydra.Controller.Planning.SystemdBaseline
