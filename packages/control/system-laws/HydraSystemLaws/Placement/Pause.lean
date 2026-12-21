module

public import HydraMeteringLaws.PhaseAccounting
public import HydraSystemLaws.Placement.RecordingForecast.Rate
public import HydraWorkerSession.Protocol.WorkerControl
public import Mathlib.Order.Interval.Finset.Nat
import all HydraMetering.PhaseSampler
import all HydraPlanning.PhaseTelemetry.Metric
import all HydraSystemLaws.Placement.RecordingForecast.Rate
import all HydraMetering.PhaseAlignment
import all HydraWorkerSession.Protocol.WorkerControl
import all HydraAuthority.WorkerRecovery

/-! A paused execution remains live. Elapsed samples include suspension,
while the CPU counter charges whatever the meter observed. A separately
aligned cumulative pause counter can explain part of elapsed time. -/

namespace Hydra.Usage.Pause

open PhaseProfile PhaseSampler PhaseAccounting PhaseRecording
open Hydra.Scheduler.RecordingForecast
open Hydra.Scheduler.PhaseTelemetry (Grid Series pointValue)

/-- Optional cumulative suspended microseconds at the same observation.
A completed-pause meter must return none at a pending or paused endpoint.
The provider supplies alignment, incarnation fidelity and counter continuity.
Eligibility means only that this pause mechanism did not exclude execution. -/
public def durations (profile : RetainedProfile) (first last : Reading)
    (completed : Reading → Option Nat) : Option (Nat × Nat) := do
  guard (profile.clock = some .elapsed ∧ first.incarnation = profile.citation.build ∧
    last.incarnation = first.incarnation ∧ first.clockUsec < last.clockUsec)
  let initial ← completed first
  let final ← completed last
  let elapsed := last.clockUsec - first.clockUsec
  guard (initial ≤ final ∧ final - initial ≤ elapsed)
  return (final - initial, elapsed - (final - initial))

private theorem duration_eq {profile : RetainedProfile} {first last : Reading}
    {completed : Reading → Option Nat} {paused eligible : Nat}
    (split : durations profile first last completed = some (paused, eligible)) :
    profile.clock = some .elapsed ∧ first.clockUsec < last.clockUsec ∧
      paused + eligible = last.clockUsec - first.clockUsec := by
  cases a : completed first <;> cases b : completed last <;>
    simp [durations, guard, a, b] at split
  split_ifs at split <;> simp_all
  omega

/-- The entire observed prefix splits on the elapsed clock. Counter gaps
can defeat CPU accounting independently of a valid duration split. -/
public theorem accounting (profile : RetainedProfile) (scope : Scope) (execution : Execution)
    (worker key : String) (completed : Reading → Option Nat)
    {first last : Reading} {tail : List Reading} {paused eligible : Nat}
    (chain : Chain first tail profile.points.toList last)
    (split : durations profile first last completed = some (paused, eligible)) (used : Nat) :
    (profile.points.toList.map Point.runningUsec).sum = paused + eligible ∧
    (profile.cpuFor scope .elapsed execution .realization worker key = some used ↔
      profile.validate = .ok () ∧ profile.scope = some scope ∧
      profile.execution = execution ∧ profile.kind = .realization ∧
      profile.citation.worker = worker ∧ profile.citation.key = key ∧
      (first :: tail).IsChain Advances ∧
      ∃ start, first.cpuUsec = some start ∧ last.cpuUsec = some (start + used)) := by
  have elapsed := chain.elapsed
  have bounds := duration_eq split
  have nonempty : profile.points.toList ≠ [] := by
    intro h
    rw [h] at elapsed
    simp at elapsed
    omega
  exact ⟨by omega, by rw [profile.cpuFor_eq_some_iff _ _ _ _ _ _ chain]; simp [bounds.1, nonempty]⟩

/-- A local CPU slot covering a sampled interval uses the whole observed
duration, even when a pause explains most of that interval. -/
public theorem slot_bound (offer : Offer) (grid : Grid) (recording : Recording)
    (acq : Nat) (series : Series) (slot rate : Nat)
    (target : series.worker = offer.selection.worker) (metric : series.metric = .cpuMilli)
    (valid : slot < series.held.size)
    (cell : (offer.recordedCharges grid recording acq series)[slot]? = some (.ok rate))
    {p : Point} (hit : PhaseAlignment.Overlaps recording.profile.points.toList
      (offer.offsetUsec + recording.offsetUsec) (slot * grid.slotUsec) grid.slotUsec p)
    {first last : Reading} (sample : interval first last = some p)
    (completed : Reading → Option Nat) {paused eligible : Nat}
    (split : durations recording.profile first last completed = some (paused, eligible)) :
    ∃ start used, first.cpuUsec = some start ∧ last.cpuUsec = some (start + used) ∧
      used * 1000 ≤ rate * (paused + eligible) := by
  have estimated := ((offer.recorded_cpu_iff grid recording acq series slot rate
    target metric valid).mp cell).2
  have least := ((cpu_estimate_iff _ _ _ _ _).mp estimated).2.2.2.2.2
  have bound := (bounds_interval_iff sample rate).mp (least.1 p hit)
  rwa [(duration_eq split).2.2]

/-- Measured CPU can be zero while the memory series still records a
positive sample. Omitting this interval would shift the next sample into
its slot. Compressing the next interval doubles its observed rate. -/
public theorem compression_changes_forecast :
    let full : Point := ⟨8, some 0, none, some 30⟩
    let next : Point := ⟨8, some 4, none, some 10⟩
    let compressed : Point := { next with runningUsec := 4 }
    let cpu := fun p => pointValue p .cpuMilli
    let memory := fun p => pointValue p .memoryBytes
    PhaseAlignment.estimate #[full, next] cpu 0 0 8 = some 0 ∧
    PhaseAlignment.estimate #[full, next] memory 0 0 8 = some 30 ∧
    PhaseAlignment.estimate #[next] cpu 0 0 8 = some 500 ∧
    PhaseAlignment.estimate #[next] memory 0 0 8 = some 10 ∧
    cpu compressed = some 1000 ∧ next.cpuUsec = compressed.cpuUsec := by
  decide

/-- A pause entirely inside the sample and an eligible wait can have the
same CPU and memory observations. Even the original pair and full recorded
profile cannot decide which split the independent pause meter supplies. -/
public theorem indistinguishable_wait :
    let read := fun t => Reading.mk "run" t (some 3) none (some 30)
    let point := Point.mk 10 (some 0) none (some 30)
    let profile : RetainedProfile :=
      ⟨⟨"run", "worker", "job", 15⟩, ⟨"owner", "attempt", "run"⟩, #[point], some .elapsed,
        some ⟨"meter", "group", .resourceGroup, some .charged⟩, .realization⟩
    let idle := fun _ : Reading => some 0
    let stopped := fun r : Reading =>
      if r.clockUsec < 2 then some 0 else if r.clockUsec < 7 then none else some 5
    interval (read 0) (read 10) = some point ∧
    pointValue point .cpuMilli = some 0 ∧ pointValue point .memoryBytes = some 30 ∧
    durations profile (read 0) (read 10) idle = some (0, 10) ∧
    durations profile (read 0) (read 10) stopped = some (5, 5) ∧
    ¬ ∃ infer : RetainedProfile → Reading → Reading → Bool,
      ∀ meter ∈ [idle, stopped], ∀ paused eligible,
        durations profile (read 0) (read 10) meter = some (paused, eligible) →
          (infer profile (read 0) (read 10) = true ↔ 0 < paused) := by
  intro read point profile idle stopped
  refine ⟨rfl, by decide, rfl, rfl, rfl, ?_⟩
  rintro ⟨infer, exact⟩
  have wait := exact idle (by simp) 0 10 rfl
  have pause := exact stopped (by simp) 5 5 rfl
  exact (Nat.lt_irrefl 0) (wait.mp (pause.mpr (by decide)))

/-- A pause spanning [2,7) only overlaps [5,15) for two microseconds.
A completed-only meter reporting its old count at time five would pass
the duration checks while charging all five. Withhold that endpoint. -/
public theorem open_pause_endpoint (profile : RetainedProfile)
    (elapsed : profile.clock = some .elapsed) :
    let read := fun t => Reading.mk profile.citation.build t (some 0) none none
    let split := durations profile (read 5) (read 15)
    let aligned := fun r : Reading => some (min r.clockUsec 7 - 2)
    let stale := fun r : Reading => some (if r.clockUsec < 7 then 0 else 5)
    let withheld := fun r : Reading => if r.clockUsec < 7 then none else some 5
    split aligned = some (2, 8) ∧ split stale = some (5, 5) ∧ split withheld = none := by
  simp [durations, elapsed, guard]

open Hydra.Protocol.WorkerControl.Managed
open Hydra.WorkerRecovery

/-- A paused occurrence remains in the live inventory, including during
supervisor replacement. The managed session therefore retains its hold and
cannot hand out a second start. Counting only runnable work would be unsafe. -/
public theorem retained {Attempt Occurrence : Type}
    {binding : Binding Attempt Occurrence} {required : Set Occurrence}
    {closed : Quiescence Attempt Occurrence → Prop}
    {after : State Attempt Occurrence} {labels}
    (trace : (session binding required closed).MTr .initial labels after)
    (actual : Inventory Occurrence)
    (coherent : ∀ e, after.retained.evidence = some e → e.observation.Interprets actual)
    (coverage : actual.outstanding ⊆ required)
    (suspended : Set Occurrence) (included : suspended ⊆ actual.live)
    (paused : binding.occurrence ∈ suspended) :
    after.retained.phase.holds ∧ .start .started ∉ labels := by
  refine ⟨?_, (consumed_never_rearms trace).2⟩
  by_contra released
  obtain ⟨_, _, empty, _⟩ := settlement_accounts_for_occurrences trace released actual coherent coverage
  have live : binding.occurrence ∈ actual.outstanding := .inl (included paused)
  rw [empty] at live
  exact live

/-- A recovery source omitting suspended work can apparently justify
settlement even with full declared coverage and a closed launch boundary. -/
public theorem omitted_pause :
    let b : Binding Unit Unit := ⟨(), (), 0⟩
    let e : Quiescence Unit Unit := ⟨(), ⟨(), 0, Set.univ, ⟨∅, ∅⟩⟩⟩
    let actual : Inventory Unit := ⟨{()}, ∅⟩
    let closed := fun _ : Quiescence Unit Unit => True
    (session b Set.univ closed).MTr .initial
      [.binding b true, .recordQuiet, .settlement (.settled true)] ⟨.settled e, true⟩ ∧
      b.occurrence ∈ actual.live ∧ ¬ e.observation.Interprets actual := by
  dsimp only
  refine ⟨.stepL (.attached _) (.stepL (.recordQuiet _ ?_) (.stepL (.released _) .refl)), ?_⟩
  · simp [Quiescence.Exact, Observation.Eligible, Inventory.outstanding]
  · simp [Observation.Interprets]

/-- Interval in which a single opportunity can keep suspension requested.
A clear decision or loss of the requester can only shorten that interval.
All quantities refer to one invocation and monotone microsecond clock. -/
public def requested (opened budget : Nat) (clear : Option Nat) : Set Nat :=
  Set.Ico opened (min (opened + budget) (clear.getD (opened + budget)))

/-- Every physical pause needs a recent outstanding request. The lag
includes watchdog scheduling, effect delivery and actual resumption. This
premise is stronger than merely sending a thaw command. -/
public def Responsive (requests suspended : Set Nat) (lag : Nat) : Prop :=
  ∀ t ∈ suspended, ∃ s ∈ requests, s ≤ t ∧ t ≤ s + lag

/-- Once the bounded opportunity ends and the response lag passes, an
occurrence has resumed eligibility or ceased to be live. Neither outcome
proves that every other occurrence and launch permission has drained. -/
public theorem suspension_bound {opened budget lag : Nat} {clear : Option Nat}
    {requests suspended : Set Nat} (single : requests ⊆ requested opened budget clear)
    (response : Responsive requests suspended lag) :
    suspended ⊆ Set.Ico opened (min (opened + budget) (clear.getD (opened + budget)) + lag) := by
  intro t paused
  obtain ⟨s, issued, earlier, recent⟩ := response t paused
  obtain ⟨start, stop⟩ := single issued
  exact ⟨start.trans earlier, recent.trans_lt (Nat.add_lt_add_right stop _)⟩

/-- Giving a replacement a fresh budget on every tick defeats the bound,
even with immediate response and only one tick in each opportunity. -/
public theorem renewal_starves :
    Responsive Set.univ Set.univ 0 ∧
    (∀ tick, tick ∈ requested tick 1 none) ∧
    ¬ ∃ bound, (Set.univ : Set Nat) ⊆ Set.Ico 0 bound := by
  refine ⟨fun t _ => ⟨t, Set.mem_univ _, le_rfl, le_rfl⟩, by simp [requested], ?_⟩
  rintro ⟨bound, h⟩
  exact (Nat.lt_irrefl _) (h (Set.mem_univ bound)).2

/-- After the cutoff, the bound occurrence is either absent from the live
inventory or free from this suspension and still held. Absence alone does
not establish quiescence of the whole attempt. -/
public theorem resume_or_abandon {Attempt Occurrence : Type}
    {binding : Binding Attempt Occurrence} {required : Set Occurrence}
    {closed : Quiescence Attempt Occurrence → Prop}
    {after : State Attempt Occurrence} {labels}
    (trace : (session binding required closed).MTr .initial labels after)
    {now opened budget lag : Nat} {clear : Option Nat}
    (actual : Nat → Inventory Occurrence)
    (coherent : ∀ e, after.retained.evidence = some e → e.observation.Interprets (actual now))
    (coverage : (actual now).outstanding ⊆ required)
    (paused : Nat → Set Occurrence) {requests : Set Nat}
    (single : requests ⊆ requested opened budget clear)
    (response : Responsive requests {t | binding.occurrence ∈ paused t} lag)
    (later : min (opened + budget) (clear.getD (opened + budget)) + lag ≤ now) :
    binding.occurrence ∉ (actual now).live ∨
      binding.occurrence ∈ (actual now).live ∧ binding.occurrence ∉ paused now ∧
      after.retained.phase.holds := by
  by_cases live : binding.occurrence ∈ (actual now).live
  · refine .inr ⟨live, fun h => (not_lt_of_ge later) ((suspension_bound single response) h).2, ?_⟩
    by_contra released
    obtain ⟨_, _, empty, _⟩ := settlement_accounts_for_occurrences trace released (actual now) coherent coverage
    have held : binding.occurrence ∈ (actual now).outstanding := .inl live
    rw [empty] at held
    exact held
  · exact .inl live

/-- With an aligned count of suspended ticks, the single opportunity and
the provider's response lag bound how much elapsed time can be excluded.
The provider has to establish that count, independently of requested time. -/
public theorem eligible_bound {profile : RetainedProfile} {first last : Reading}
    {completed : Reading → Option Nat} {paused eligible : Nat}
    (split : durations profile first last completed = some (paused, eligible))
    {opened budget lag : Nat} {clear : Option Nat} {requests suspended : Set Nat}
    (single : requests ⊆ requested opened budget clear)
    (response : Responsive requests suspended lag)
    [DecidablePred (· ∈ suspended)]
    (aligned : paused = ((Finset.Ico first.clockUsec last.clockUsec).filter (· ∈ suspended)).card) :
    last.clockUsec - first.clockUsec ≤ eligible + budget + lag := by
  have incl : ((Finset.Ico first.clockUsec last.clockUsec).filter (· ∈ suspended)) ⊆
      Finset.Ico opened (opened + budget + lag) := by
    intro t member
    obtain ⟨lo, hi⟩ := suspension_bound single response (Finset.mem_filter.mp member).2
    exact Finset.mem_Ico.mpr ⟨lo, by omega⟩
  have bound := Finset.card_le_card incl
  rw [Nat.card_Ico, ← aligned] at bound
  have elapsed := (duration_eq split).2.2
  omega

end Hydra.Usage.Pause
