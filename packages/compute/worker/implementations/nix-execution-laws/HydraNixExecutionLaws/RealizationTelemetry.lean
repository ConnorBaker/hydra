module

public import HydraNixExecution.RealizationTelemetry
public import HydraFoundationProof.WP
public import HydraWorkerFilesystem.ExecutionBoundary
public import HydraNixExecution.NixExecutionBoundary.SystemdUnit
public import HydraMetering.PhaseRecording
public import HydraMeteringLinux.SystemdTelemetry
import all HydraNixExecution.RealizationTelemetry
public import HydraMeteringLinuxLaws.SystemdTelemetry

namespace Hydra.Agent.RealizationTelemetry

open Hydra.Agent.ExecutionBoundary (Binding Boundary)

open Hydra.Usage.PhaseSampler (Source)
open Hydra.WP Std.WP

export Hydra.Usage.PhaseSampler (collect interval)

section
set_option experimental.vcgen true

/-- The exact grant lookup supplies the occurrence from which the managed
executor derives its build service. Worker and work key remain metadata. -/
public theorem Target.openAdmitted_exact {boundary : Boundary} {binding : Binding}
    {worker workKey : String} {target : Target} {s t : World}
    (ok : openAdmitted boundary binding worker workKey s = .ok target t) :
    boundary.observesUnjoinedAdmission binding s = .ok true t ∧
    target.identity = boundary.identity binding ∧
    target.unit = NixExecutionBoundary.buildUnitName target.identity ∧
    target.attempt = s!"{binding.key.request}/{binding.key.generation}" ∧
    target.worker = worker ∧ target.workKey = workKey := by
  unfold openAdmitted at ok
  split at ok
  · obtain ⟨answer, _, read, ok⟩ := EIO.bind_ok ok
    cases answer
    · exact False.elim (by apply Triple.of_ok ok; vcgen)
    · obtain ⟨h1, rfl⟩ := EIO.pure_ok ok
      cases h1
      exact ⟨read, rfl, rfl, rfl, rfl, rfl⟩
  · exact False.elim (by apply Triple.of_ok ok; vcgen)

end

open Hydra.Usage

/-- The successful sampler uses the originally named service, the same
launch observation on both sides, and an attachment with a directory epoch.
Hidden replacement between observations and provider truth are external. -/
public theorem Pin.collect_exact {pin : Pin} {ctl root : System.FilePath} {target : Target}
    {limit : Nat} {wait : IO Unit} {recording : PhaseRecording.Recording}
    {s t : World}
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
  obtain ⟨attached, a, opened, ok⟩ := OptionT.bind_some ok
  obtain ⟨_, a', g1, ok⟩ := OptionT.bind_some ok
  obtain ⟨scopeEq, rfl⟩ := OptionT.guard_some g1
  obtain ⟨firstVal, b, hFirst, ok⟩ := OptionT.bind_some ok
  have before := OptionT.lift_some hFirst
  obtain ⟨_, b', g2, ok⟩ := OptionT.bind_some ok
  obtain ⟨first, rfl⟩ := OptionT.guard_some g2
  obtain ⟨observed, c, collected, ok⟩ := OptionT.bind_some ok
  obtain ⟨_, c', g3, ok⟩ := OptionT.bind_some ok
  obtain ⟨full, rfl⟩ := OptionT.guard_some g3
  obtain ⟨lastVal, t', hLast, ok⟩ := OptionT.bind_some ok
  have after := OptionT.lift_some hLast
  obtain ⟨_, t'', g4, ok⟩ := OptionT.bind_some ok
  obtain ⟨last, rfl⟩ := OptionT.guard_some g4
  obtain ⟨hrec, rfl⟩ := EIO.pure_ok ok
  cases hrec
  obtain ⟨unitName, invocation, epoch, _⟩ := SystemdTelemetry.pinned opened
  exact ⟨full, attached, a, b, c, opened, unitName, invocation, epoch rfl, scopeEq,
    first ▸ before, collected, last ▸ after⟩

end Hydra.Agent.RealizationTelemetry
