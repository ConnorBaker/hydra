module

public import HydraPlanningSystemd.SystemdBaseline
public import HydraPlanning.Planning.Baseline.Json
public import HydraMeteringLinux.SystemdTelemetry
import all HydraMetering.PhaseSampler
public import HydraFoundationProof.WP
public import Std.Time
import all HydraPlanningSystemd.SystemdBaseline
public import HydraMeteringLinuxLaws.SystemdTelemetry

namespace Hydra.Controller.Planning.SystemdBaseline

open Hydra.Usage Lean Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Calibration delay consumes freshness even when management calls
between the last meter read and export are slow. The endpoint is rounded
down once, after subtracting that delay. -/
public theorem endpointMs_iff (utc mono last ms : Nat) :
    endpointMs utc mono last = some ms ↔
      last ≤ mono ∧ ms * 1000 + (mono - last) ≤ utc ∧
      utc < (ms + 1) * 1000 + (mono - last) := by
  unfold endpointMs
  split <;> simp <;> omega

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

private theorem endpoints {s t : World} {source : SystemdTelemetry.Attachment}
    {worker : String} {bootId : IO String} {wait : IO Unit} {allow : Bool} {pair : Baseline.Pair}
    (ok : collect source worker bootId wait allow s = .ok pair t) :
    pair.meter.scope = source.scope ∧ pair.meter.incarnation = source.invocation ∧
    pair.meter.worker = worker ∧ accepts allow pair.first pair.last = true ∧
    ∃ a b c d, source.read a = .ok (some pair.first) b ∧ wait b = .ok () c ∧
      source.read c = .ok (some pair.last) d := by
  apply Triple.of_ok ok
  unfold collect
  vcgen <;> subst_vars <;> grind

/-- A successful pinned pair comes from both reads of this exact attachment,
with the supplied wait in between. Its scope includes the observed epoch and
its worker, boot and meter agree with the independently supplied policy. -/
public theorem Pin.collected {s t : World} {pin : Pin} {systemctl mount : System.FilePath}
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
  have ⟨source, u, opened, matched, sampled, same⟩ : ∃ source u,
      SystemdTelemetry.attachPinned systemctl mount unit pin.expected.incarnation
        (some pin.stat) s = .ok (some source) u ∧
      source.epoch.isSome = true ∧
      SystemdBaseline.collect source worker (IO.FS.readFile "/proc/sys/kernel/random/boot_id")
        wait allow u = .ok pair t ∧
      pair.meter = pin.expected ∧ pair.first.incarnation = pin.expected.incarnation := by
    apply Triple.of_ok ok; unfold Pin.collect; vcgen <;> grind
  obtain ⟨scope, invocation, owner, valid, reads⟩ := endpoints sampled
  have continuous := ((accepts_iff ..).mp valid).1
  exact ⟨same.1, owner, same.2, continuous.symm.trans same.2, valid,
    _, _, opened, matched, scope, invocation,
    fun _ path other => SystemdTelemetry.Attachment.epoch_eq path
      (scope.symm.trans ((congrArg (·.scope) same.1).trans other.symm)),
    sampled, reads⟩

end

end Hydra.Controller.Planning.SystemdBaseline
