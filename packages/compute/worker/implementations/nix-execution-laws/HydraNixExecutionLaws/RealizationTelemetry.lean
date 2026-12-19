module

public import HydraNixExecution.RealizationTelemetry
import HydraFoundationProof.WP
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

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : ST.Internal.Void IO.RealWorld}
    (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : ST.Internal.Void IO.RealWorld}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

section
set_option experimental.vcgen true

/-- The exact grant lookup supplies the occurrence from which the managed
executor derives its build service. Worker and work key remain metadata. -/
public theorem Target.openAdmitted_exact {boundary : Boundary} {binding : Binding}
    {worker workKey : String} {target : Target} {s t : ST.Internal.Void IO.RealWorld}
    (ok : openAdmitted boundary binding worker workKey s = .ok target t) :
    boundary.observesUnjoinedAdmission binding s = .ok true t ∧
    target.identity = boundary.identity binding ∧
    target.unit = NixExecutionBoundary.buildUnitName target.identity ∧
    target.attempt = s!"{binding.key.request}/{binding.key.generation}" ∧
    target.worker = worker ∧ target.workKey = workKey := by
  unfold openAdmitted at ok
  split at ok
  · obtain ⟨answer, _, read, ok⟩ := eio_bind_ok ok
    cases answer
    · exact False.elim (by apply Triple.of_ok ok; vcgen)
    · obtain ⟨h1, rfl⟩ := eio_pure_ok ok
      cases h1
      exact ⟨read, rfl, rfl, rfl, rfl, rfl⟩
  · exact False.elim (by apply Triple.of_ok ok; vcgen)

end

open Hydra.Usage

private theorem optionT_bind_some {α β : Type} {x : OptionT IO α} {k : α → OptionT IO β}
    {v : β} {s t : ST.Internal.Void IO.RealWorld}
    (ok : (x >>= k).run s = .ok (some v) t) :
    ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  obtain ⟨res, m, hx, hk⟩ := eio_bind_ok ok
  cases res with
  | none => cases (eio_pure_ok hk).1
  | some a => exact ⟨a, m, hx, hk⟩

private theorem optionT_lift_some {α : Type} {x : IO α} {a : α} {s t : ST.Internal.Void IO.RealWorld}
    (ok : (OptionT.lift x).run s = .ok (some a) t) : x s = .ok a t := by
  obtain ⟨val, m, hx, hp⟩ := eio_bind_ok ok
  obtain ⟨hval, rfl⟩ := eio_pure_ok hp
  cases hval
  exact hx

private theorem optionT_guard_some {p : Prop} [Decidable p] {s t : ST.Internal.Void IO.RealWorld}
    (ok : (guard p : OptionT IO Unit).run s = .ok (some ()) t) : p ∧ s = t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run] at ok
    exact ⟨hp, (eio_pure_ok ok).2⟩
  · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run] at ok
    have hnone := (eio_pure_ok ok).1
    cases hnone

/-- The successful sampler uses the originally named service, the same
launch observation on both sides, and an attachment with a directory epoch.
Hidden replacement between observations and provider truth are external. -/
public theorem Pin.collect_exact {pin : Pin} {ctl root : System.FilePath} {target : Target}
    {limit : Nat} {wait : IO Unit} {recording : PhaseRecording.Recording}
    {s t : ST.Internal.Void IO.RealWorld}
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
  obtain ⟨attached, a, opened, ok⟩ := optionT_bind_some ok
  obtain ⟨_, a', g1, ok⟩ := optionT_bind_some ok
  obtain ⟨scopeEq, rfl⟩ := optionT_guard_some g1
  obtain ⟨firstVal, b, hFirst, ok⟩ := optionT_bind_some ok
  have before := optionT_lift_some hFirst
  obtain ⟨_, b', g2, ok⟩ := optionT_bind_some ok
  obtain ⟨first, rfl⟩ := optionT_guard_some g2
  obtain ⟨observed, c, collected, ok⟩ := optionT_bind_some ok
  obtain ⟨_, c', g3, ok⟩ := optionT_bind_some ok
  obtain ⟨full, rfl⟩ := optionT_guard_some g3
  obtain ⟨lastVal, t', hLast, ok⟩ := optionT_bind_some ok
  have after := optionT_lift_some hLast
  obtain ⟨_, t'', g4, ok⟩ := optionT_bind_some ok
  obtain ⟨last, rfl⟩ := optionT_guard_some g4
  obtain ⟨hrec, rfl⟩ := eio_pure_ok ok
  cases hrec
  obtain ⟨unitName, invocation, epoch, _⟩ := SystemdTelemetry.pinned opened
  exact ⟨full, attached, a, b, c, opened, unitName, invocation, epoch rfl, scopeEq,
    first ▸ before, collected, last ▸ after⟩

end Hydra.Agent.RealizationTelemetry
