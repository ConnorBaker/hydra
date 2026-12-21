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

/-- Exact readings required by the collector after checking the service
and boot identities. A measured zero satisfies either observation. -/
public theorem accepts_iff (allowMemoryOnly : Bool) (first last : PhaseSampler.Reading) :
    accepts allowMemoryOnly first last = true ↔
      first.incarnation = last.incarnation ∧ first.clockUsec < last.clockUsec ∧
        ((∃ a b, first.cpuUsec = some a ∧ last.cpuUsec = some b ∧ a ≤ b) ∨
          (allowMemoryOnly = true ∧ (first.cpuUsec = none ∨ last.cpuUsec = none) ∧
            last.memoryBytes.isSome = true)) := by
  cases h : first.cpuUsec <;> cases k : last.cpuUsec <;>
    simp [accepts, PhaseSampler.interval, h, k, guard, failure] <;>
    split <;> simp_all <;> grind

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

end

end Hydra.Controller.Planning.SystemdBaseline
