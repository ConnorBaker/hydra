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
  (apply Triple.of_ok ok; unfold openAdmitted; split <;> vcgen) <;>
    first | (subst_vars; simp_all; exact rfl) | (subst_vars; simp_all)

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
  obtain ⟨attached, a, hAttach, ok⟩ := OptionT.bind_some ok
  obtain ⟨⟨⟩, _, h, ok⟩ := OptionT.bind_some ok; obtain ⟨hscope, rfl⟩ := OptionT.guard_some h
  obtain ⟨l1, b, hR1, ok⟩ := OptionT.bind_some ok
  obtain ⟨⟨⟩, _, h, ok⟩ := OptionT.bind_some ok; obtain ⟨g1, rfl⟩ := OptionT.guard_some h
  obtain ⟨rec, c, hColl, ok⟩ := OptionT.bind_some ok
  obtain ⟨⟨⟩, _, h, ok⟩ := OptionT.bind_some ok; obtain ⟨hcomp, rfl⟩ := OptionT.guard_some h
  obtain ⟨l2, d, hR2, ok⟩ := OptionT.bind_some ok
  obtain ⟨⟨⟩, _, h, ok⟩ := OptionT.bind_some ok; obtain ⟨g2, rfl⟩ := OptionT.guard_some h
  rw [OptionT.run_pure] at ok; obtain ⟨hrec, rfl⟩ := EIO.pure_ok ok; cases hrec
  obtain ⟨unitName, invocation, epoch, _⟩ := SystemdTelemetry.pinned hAttach
  exact ⟨hcomp, _, _, _, _, hAttach, unitName, invocation, epoch rfl, hscope,
    g1 ▸ OptionT.lift_some hR1, hColl, g2 ▸ OptionT.lift_some hR2⟩

end Hydra.Agent.RealizationTelemetry
