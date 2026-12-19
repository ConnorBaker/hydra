module

public import HydraSystemLaws.Placement.RecordingForecast.Rate
import all HydraSystemLaws.Placement.RecordingForecast.Rate
import all HydraMetering.PhaseSampler
import all HydraMetering.PhaseRecording
import all HydraMetering.PhaseProfile
import all HydraMetering.PhaseAccounting
import all HydraMetering.PhaseAlignment
import all HydraPlanning.PhaseTelemetry.Projection
public import HydraMeteringLaws.PhaseAccounting

namespace Hydra.Scheduler.RecordingForecast

open Hydra.Usage.PhaseSampler Hydra.Usage.PhaseAccounting
open Hydra.Usage.PhaseRecording (Recording Selection)
open Hydra.Usage.PhaseProfile (RetainedProfile Scope)
open Hydra.Scheduler.PhaseTelemetry (Grid Series)

private def burst (source : RetainedProfile) (early : Bool) : Recording :=
  ⟨{ source with clock := some .elapsed, points :=
    #[⟨10, some (if early then 10 else 0), none, none⟩,
      ⟨10, some (if early then 0 else 10), none, none⟩] }, .launch, 0, .sampleLimit⟩

private def reading (name : String) (clock cpu : Nat) : Reading :=
  ⟨name, clock, some cpu, none, none⟩

/-- Two possible recordings with the same attribution, clock endpoints,
sample times and total CPU yield different first-slot charges. Each is
checked in its own history. No completion or placement decision follows. -/
public theorem totals_hide_phase (source : RetainedProfile) (scope : Scope)
    (valid : source.validate = .ok ()) (measured : source.scope = some scope) :
    ∃ (first last a b : Reading) (early late : Recording) (offer : Offer)
      (series : Series) (grid : Grid),
      early.profile = { source with clock := some .elapsed, points := early.profile.points } ∧
      late = { early with profile := { early.profile with points := late.profile.points } } ∧
      early.offsetUsec = 0 ∧ offer.offsetUsec = 0 ∧ early.stopped = .sampleLimit ∧
      Chain first [a, last] early.profile.points.toList last ∧
      Chain first [b, last] late.profile.points.toList last ∧
      first.clockUsec = 0 ∧ a.clockUsec = 10 ∧ b.clockUsec = 10 ∧ last.clockUsec = 20 ∧
      cpuTotal early.profile.points.toList = some 10 ∧
      cpuTotal late.profile.points.toList = some 10 ∧
      offer.selection.select #[early] grid.originMs = .ok early ∧
      offer.selection.select #[late] grid.originMs = .ok late ∧
      grid.series = #[series] ∧ series.worker = offer.selection.worker ∧
      series.metric = .cpuMilli ∧ grid.slotUsec = 10 ∧
      (offer.recordedCharges grid early grid.originMs series)[0]? = some (.ok 1000) ∧
      (offer.recordedCharges grid late grid.originMs series)[0]? = some (.ok 0) := by
  let c := source.citation
  let series : Series := ⟨c.worker, .cpuMilli, 1000, #[some 0, some 0], some ⟨scope.domain, none⟩⟩
  let grid : Grid := ⟨c.recordedAtMs + 1, 10, 2, #[series], some .elapsed⟩
  let offer : Offer := ⟨"job", "a", 0, ⟨c.worker, c.key, source.kind, c, source.execution, .launch, 1⟩⟩
  have selected (front : Bool) : offer.selection.check (burst source front) grid.originMs = .ok () := by
    apply (Selection.check_ok_iff _ _ _).mpr
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_succ _, Nat.le_refl _⟩
    simp [Recording.validate, burst, RetainedProfile.validate, measured] at valid ⊢
    rw [valid]
  have chosen (front : Bool) :
      offer.selection.select #[burst source front] grid.originMs = .ok (burst source front) := by
    have matchKey : (burst source front).profile.citation == offer.selection.profile := by
      change (c == c) = true
      simp
    have one : #[burst source front].filter (·.profile.citation == offer.selection.profile) = #[burst source front] := by
      apply Array.toList_inj.mp
      simp [matchKey]
    unfold Selection.select
    rw [one]
    change (offer.selection.check (burst source front) grid.originMs >>= fun _ => pure (burst source front)) = _
    rw [selected]
    rfl
  let sample := reading c.build
  refine ⟨sample 0 0, sample 20 10, sample 10 10, sample 10 0, burst source true,
    burst source false, offer, series, grid, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    chosen true, chosen false, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine .cons ?_ (.cons ?_ (.nil _)) <;> simp [sample, reading, interval]
  · refine .cons ?_ (.cons ?_ (.nil _)) <;> simp [sample, reading, interval]
  all_goals
    apply (Offer.recorded_cpu_iff _ _ _ _ _ _ _ rfl rfl (by simp [series])).mpr
    exact ⟨⟨⟨.elapsed, rfl, rfl⟩, _, scope, rfl, measured, rfl⟩, rfl⟩

end Hydra.Scheduler.RecordingForecast
