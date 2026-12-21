module

public import HydraMeteringLaws.PhaseAccounting
public import HydraSystemLaws.Placement.RecordingForecast.Rate
public import HydraPlanning.HeldLoad
public import HydraWorkerSession.Protocol.WorkerControl
public import HydraCompletionApi.LaunchRecovery
public import HydraWorker.Control
public import Mathlib.Order.Interval.Finset.Nat
import all HydraPlanning.HeldLoad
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
  have nonempty : profile.points.toList ≠ [] := fun h => by rw [h] at elapsed; simp at elapsed; omega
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
  have bound := (bounds_interval_iff sample rate).mp
    (((cpu_estimate_iff _ _ _ _ _).mp estimated).2.2.2.2.2.1 p hit)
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
  refine ⟨rfl, by decide, rfl, rfl, rfl, fun ⟨infer, exact⟩ => ?_⟩
  exact (Nat.lt_irrefl 0) ((exact idle (by simp) 0 10 rfl).mp ((exact stopped (by simp) 5 5 rfl).mpr (by decide)))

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

private theorem holds_of_live {Attempt Occurrence : Type}
    {binding : Binding Attempt Occurrence} {required : Set Occurrence}
    {closed : Quiescence Attempt Occurrence → Prop}
    {after : State Attempt Occurrence} {labels}
    (trace : (session binding required closed).MTr .initial labels after)
    {actual : Inventory Occurrence}
    (coherent : ∀ e, after.retained.evidence = some e → e.observation.Interprets actual)
    (coverage : actual.outstanding ⊆ required)
    (live : binding.occurrence ∈ actual.live) :
    after.retained.phase.holds := by
  by_contra released
  obtain ⟨_, _, empty, _⟩ := settlement_accounts_for_occurrences trace released actual coherent coverage
  have held : binding.occurrence ∈ actual.outstanding := .inl live
  rw [empty] at held
  exact held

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
    after.retained.phase.holds ∧ .start .started ∉ labels :=
  ⟨holds_of_live trace coherent coverage (included paused), (consumed_never_rearms trace).2⟩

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
  refine ⟨fun t _ => ⟨t, Set.mem_univ _, le_rfl, le_rfl⟩, by simp [requested], fun ⟨bound, h⟩ => ?_⟩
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
  · exact .inr ⟨live, fun h => (not_lt_of_ge later) ((suspension_bound single response) h).2,
      holds_of_live trace coherent coverage live⟩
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
  have bound := Finset.card_le_card (fun t member => by
    obtain ⟨lo, hi⟩ := suspension_bound single response (Finset.mem_filter.mp member).2
    exact Finset.mem_Ico.mpr ⟨lo, by omega⟩ :
      ((Finset.Ico first.clockUsec last.clockUsec).filter (· ∈ suspended)) ⊆
        Finset.Ico opened (opened + budget + lag))
  rw [Nat.card_Ico, ← aligned] at bound
  have elapsed := (duration_eq split).2.2; omega

namespace Watchdog

/-- Upper bounds supplied by the runtime, including scheduling latency. -/
public structure Limits where
  /-- From the final check through the write and acknowledgement attempt. -/
  issue : Nat
  /-- Additional delay before starting restoration after timeout or withdrawal. -/
  wake : Nat
  /-- One restoration attempt, including readback. -/
  attempt : Nat
  /-- Delay between failed readback or write and the next attempt. -/
  retry : Nat
  /-- Maximum failures before clearing the request or losing the target. -/
  failures : Nat

/-- A freeze attempt, including an uncertain write. The deadline starts
before preflight. A failed issue bypasses waiting and enters cleanup. -/
public structure Window where
  /-- When the watchdog starts the lease. -/
  opened : Nat
  /-- Last check before issuing the request. -/
  checked : Nat
  /-- When the remaining wait is computed, or issue fails. -/
  poll : Nat
  /-- When withdrawal becomes observable to the watchdog, if ever. -/
  withdrawal : Option Nat
  /-- Completion of the first restore attempt. -/
  first : Nat
  /-- Completion of each further attempt after a failure, in order.
  The last attempt clears the request or observes target disappearance. -/
  retries : List Nat

/-- The earliest of the original deadline and observable withdrawal. -/
public def Window.stop (w : Window) (lease : Nat) : Nat :=
  min (w.opened + lease) (w.withdrawal.getD (w.opened + lease))

/-- No wait is owed when the write outlasts the deadline. -/
public def Window.limit (w : Window) (lease : Nat) (l : Limits) : Nat :=
  max (w.checked + l.issue) (w.stop lease) + l.wake + l.attempt +
    l.failures * (l.retry + l.attempt)

/-- A complete watchdog trace on one clock. Restoration is independent of
controller progress. A finite retry bound requires a responsive provider. -/
public def Window.Within (w : Window) (lease : Nat) (l : Limits) : Prop :=
  w.opened ≤ w.checked ∧ w.checked < w.opened + lease ∧
  w.checked ≤ w.poll ∧ w.poll ≤ w.checked + l.issue ∧
  w.poll ≤ w.first ∧ w.first ≤ w.poll + (w.stop lease - w.poll) + l.wake + l.attempt ∧
  (w.first :: w.retries).IsChain (fun a b => a ≤ b ∧ b ≤ a + (l.retry + l.attempt)) ∧
  w.retries.length ≤ l.failures

/-- Conservative exposure from the final check through completion of
restoration. Bounded physical response after this interval is separate. -/
public def Window.exposure (w : Window) : Set Nat :=
  Set.Ico w.checked (w.retries.getLastD w.first)

private theorem retry_bound {a step : Nat} {xs : List Nat}
    (chain : (a :: xs).IsChain (fun x y => x ≤ y ∧ y ≤ x + step)) :
    xs.getLastD a ≤ a + xs.length * step := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨⟨_, next⟩, tail⟩ := List.isChain_cons_cons.mp chain
    have := ih tail
    rw [List.getLastD_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Issuing late consumes the remaining wait. Each failed restore can
delay confirmation by at most one retry interval and one attempt. -/
public theorem Window.confirmed {w : Window} {lease : Nat} {l : Limits}
    (progress : w.Within lease l) :
    w.retries.getLastD w.first ≤ w.limit lease l := by
  obtain ⟨_, _, _, issue, _, first, chain, count⟩ := progress
  have := retry_bound chain; have := Nat.mul_le_mul_right (l.retry + l.attempt) count
  unfold limit; omega

/-- One decision under the exclusive lease for this registration.
Preflight can abort after spending, leaving no exposure. -/
public inductive Decision where
  /-- No marker written. -/
  | skip
  /-- Attempt to consume the opportunity, with an optional freeze attempt. -/
  | spend (attempt : Option Window)

/-- A spend can act only if the unchanged registration is still unspent.
Subsequent attempts see the marker, even with a replacement controller. -/
public def Accepted (history : List Decision) (attempt : Option Window) : Prop :=
  ∃ before after, history = before ++ .spend attempt :: after ∧ ∀ d ∈ before, d = .skip

/-- All times at which this registration could have a freeze outstanding. -/
public def exposure (history : List Decision) : Set Nat :=
  {t | ∃ w, Accepted history (some w) ∧ t ∈ w.exposure}

private def firstSpend : List Decision → Option (Option Window)
  | [] => none
  | .skip :: rest => firstSpend rest
  | .spend w :: _ => some w

private theorem Accepted.first {history : List Decision} {attempt : Option Window}
    (ok : Accepted history attempt) : firstSpend history = some attempt := by
  obtain ⟨before, after, rfl, clear⟩ := ok
  induction before with
  | nil => rfl
  | cons d ds ih =>
    rw [clear d (by simp), List.cons_append, firstSpend]
    exact ih (fun x hx => clear x (by simp [hx]))

/-- One registration admits at most one result. Rejection after spending
cannot be followed by a successful issue. -/
public theorem Accepted.unique {history : List Decision} {a b : Option Window}
    (left : Accepted history a) (right : Accepted history b) : a = b :=
  Option.some.inj (left.first.symm.trans right.first)

/-- Withdrawal or expiry after spending leaves no freeze opportunity
in any extension of the serialized registration history. -/
public theorem Accepted.withdrawn {history : List Decision}
    (spent : Accepted history none) (more : List Decision) :
    exposure (history ++ more) = ∅ := by
  have used : Accepted (history ++ more) none := by
    obtain ⟨before, after, rfl, clear⟩ := spent; exact ⟨before, after ++ more, by simp, clear⟩
  exact Set.eq_empty_of_forall_notMem fun t ⟨w, ok, _⟩ => by cases used.unique ok

variable {history : List Decision} {w : Window} {lease : Nat} {l : Limits}

/-- The one admitted attempt bounds the exposure of the entire history. -/
public theorem Accepted.single (accepted : Accepted history (some w))
    (progress : w.Within lease l) :
    exposure history ⊆ requested w.checked (w.limit lease l - w.checked) none := by
  rintro t ⟨other, allowed, lo, hi⟩
  cases Option.some.inj (accepted.unique allowed)
  have finish := Window.confirmed progress
  simp only [requested, Option.getD_none, min_self, Set.mem_Ico]; omega

/-- At the calculated limit plus physical response lag the registered
occurrence has disappeared or regained eligibility with its hold intact. -/
public theorem Accepted.resume {Attempt Occurrence : Type}
    {binding : Binding Attempt Occurrence} {required : Set Occurrence}
    {closed : Quiescence Attempt Occurrence → Prop}
    {after : State Attempt Occurrence} {labels} {now lag : Nat}
    (accepted : Accepted history (some w)) (progress : w.Within lease l)
    (trace : (session binding required closed).MTr .initial labels after)
    (actual : Nat → Inventory Occurrence)
    (coherent : ∀ e, after.retained.evidence = some e → e.observation.Interprets (actual now))
    (coverage : (actual now).outstanding ⊆ required)
    (paused : Nat → Set Occurrence)
    (response : Responsive (exposure history) {t | binding.occurrence ∈ paused t} lag)
    (later : w.limit lease l + lag ≤ now) :
    binding.occurrence ∉ (actual now).live ∨
      binding.occurrence ∈ (actual now).live ∧ binding.occurrence ∉ paused now ∧
      after.retained.phase.holds := by
  apply resume_or_abandon trace actual coherent coverage paused (accepted.single progress) response
  simp only [Option.getD_none, min_self]; unfold Window.limit at *; omega

/-- Independently measured suspension inside a sample can exclude at most
the watchdog exposure and physical response lag from elapsed time. -/
public theorem Accepted.eligible (accepted : Accepted history (some w))
    (progress : w.Within lease l)
    {profile : RetainedProfile} {first last : Reading}
    {completed : Reading → Option Nat} {paused eligible lag : Nat}
    (split : durations profile first last completed = some (paused, eligible))
    {suspended : Set Nat} (response : Responsive (exposure history) suspended lag)
    [DecidablePred (· ∈ suspended)]
    (aligned : paused = ((Finset.Ico first.clockUsec last.clockUsec).filter (· ∈ suspended)).card) :
    last.clockUsec - first.clockUsec ≤ eligible + (w.limit lease l - w.checked) + lag :=
  eligible_bound split (accepted.single progress) response aligned

/-- A restore either needs another attempt, confirms a clear request,
or reports disappearance of the pinned target. -/
public inductive Reply where
  /-- The write or readback did not confirm release. -/
  | retry
  /-- The provider read back a cleared request. -/
  | cleared
  /-- The provider reported loss of the original object. -/
  | gone

/-- An observation of one restore attempt. The pin identifies the original
control object throughout its lifetime, even when its name is reused. -/
public structure Restore (Pin : Type) where
  /-- Lifetime identity of the open control object. -/
  pin : Pin
  /-- Start of this restore attempt. -/
  started : Nat
  /-- Time the provider returned its reply. -/
  finished : Nat
  /-- Result of this attempt. -/
  reply : Reply

variable {Pin : Type} {pin : Pin} {steps : Nat → Option (Restore Pin)} {ready : Nat}

/-- The first attempt is owed on wakeup. Only a failed restore of the
original object obliges another try. A partial trace may leave it missing. -/
public inductive Due (pin : Pin) (steps : Nat → Option (Restore Pin)) (ready : Nat) :
    Nat → Nat → Prop where
  /-- Cleanup becomes due on timeout, withdrawal or issue failure. -/
  | first : Due pin steps ready 0 ready
  /-- A failed attempt on the same pin starts the next retry delay. -/
  | next {i t r} : Due pin steps ready i t → steps i = some r →
      r.pin = pin → r.reply = .retry → Due pin steps ready (i + 1) r.finished

/-- Local scheduling and provider premises. Each due operation starts
and finishes within budget on the same object. A natural rank bounds
how many more transient failures the provider can return. -/
public def Progress (pin : Pin) (steps : Nat → Option (Restore Pin)) (ready : Nat)
    (l : Limits) : Prop :=
  ∃ rank : Nat → Nat, rank 0 ≤ l.failures ∧
    ∀ i t, Due pin steps ready i t → ∃ r, steps i = some r ∧ r.pin = pin ∧
      t ≤ r.started ∧ r.started ≤ t + (if i = 0 then l.wake else l.retry) ∧
      r.started ≤ r.finished ∧ r.finished ≤ r.started + l.attempt ∧
      (r.reply = .retry → rank (i + 1) < rank i)

/-- A final reply exists even without a completed window as input. The
watchdog needs no more controller actions once cleanup becomes due. -/
public theorem Progress.finishes (progress : Progress pin steps ready l) :
    ∃ i t r, Due pin steps ready i t ∧ steps i = some r ∧ r.pin = pin ∧
      r.reply ≠ .retry ∧ i ≤ l.failures ∧
      r.finished ≤ ready + l.wake + l.attempt + l.failures * (l.retry + l.attempt) := by
  obtain ⟨rank, initial, run⟩ := progress
  let limit := ready + l.wake + l.attempt + l.failures * (l.retry + l.attempt)
  suffices loop : ∀ fuel i t, Due pin steps ready i t → rank i ≤ fuel → i + fuel ≤ l.failures →
      t + (if i = 0 then l.wake else l.retry) + l.attempt + fuel * (l.retry + l.attempt) ≤ limit →
      ∃ j u r, Due pin steps ready j u ∧ steps j = some r ∧ r.pin = pin ∧
        r.reply ≠ .retry ∧ j ≤ l.failures ∧ r.finished ≤ limit from
    loop l.failures 0 ready .first initial (by omega) (by simp [limit])
  intro fuel
  induction fuel with
  | zero =>
    intro i t due _ _ _
    obtain ⟨r, step, same, _, _, _, _, fewer⟩ := run i t due
    exact ⟨i, t, r, due, step, same, fun again => by have := fewer again; omega, by omega, by omega⟩
  | succ n ih =>
    intro i t due _ _ budget
    obtain ⟨r, step, same, _, _, _, _, fewer⟩ := run i t due
    rw [Nat.succ_mul] at budget
    by_cases again : r.reply = .retry
    · have := fewer again
      exact ih (i + 1) r.finished (.next due step same again) (by omega) (by omega)
        (by simp only [Nat.succ_ne_zero, ↓reduceIte]; omega)
    · exact ⟨i, t, r, due, step, same, again, by omega, by omega⟩

/-- Clearing cuts off outstanding requests for this occurrence, whereas
disappearance rules out continued life. These physical implications, the
response lag and the managed inventory must all refer to the original pin.
A replacement controller may not rearm it. -/
public theorem Progress.resume {Attempt Occurrence : Type}
    {binding : Binding Attempt Occurrence} {required : Set Occurrence}
    {closed : Quiescence Attempt Occurrence → Prop}
    {after : State Attempt Occurrence} {labels} {now lag : Nat}
    {checked poll stop : Nat}
    (progress : Progress pin steps ready l)
    (issue : checked ≤ poll ∧ poll ≤ checked + l.issue)
    (wake : poll ≤ ready ∧ ready ≤ poll + (stop - poll))
    (trace : (session binding required closed).MTr .initial labels after)
    (actual : Inventory Occurrence)
    (coherent : ∀ e, after.retained.evidence = some e → e.observation.Interprets actual)
    (coverage : actual.outstanding ⊆ required)
    (requests : Pin → Set Nat) (paused : Nat → Set Occurrence)
    (response : Responsive (requests pin) {t | binding.occurrence ∈ paused t} lag)
    (provider : ∀ i t r, Due pin steps ready i t → steps i = some r → r.pin = pin →
      (r.reply = .cleared → requests pin ⊆ Set.Iio r.finished) ∧
      (r.reply = .gone → r.finished ≤ now → binding.occurrence ∉ actual.live))
    (later : max (checked + l.issue) stop + l.wake + l.attempt +
      l.failures * (l.retry + l.attempt) + lag ≤ now) :
    binding.occurrence ∉ actual.live ∨
      binding.occurrence ∈ actual.live ∧ binding.occurrence ∉ paused now ∧
      after.retained.phase.holds ∧ .start .started ∉ labels := by
  obtain ⟨i, t, r, due, step, same, terminal, _, bound⟩ := progress.finishes
  obtain ⟨clear, gone⟩ := provider i t r due step same
  by_cases live : binding.occurrence ∈ actual.live
  · refine .inr ⟨live, fun frozen => ?_, holds_of_live trace coherent coverage live, (consumed_never_rearms trace).2⟩
    obtain ⟨s, outstanding, _, recent⟩ := response now frozen
    cases reply : r.reply with
    | retry => exact terminal reply
    | gone => exact gone reply (by omega) live
    | cleared => have : s < r.finished := clear reply outstanding; omega
  · exact .inl live

/-- A partial restore trace suffices for an elapsed sample. The provider
bounds the lifetime of requests after a clear and the lifetime of physical
suspension after disappearance. Neither assumption supplies a finish time. -/
public theorem Progress.eligible (progress : Progress pin steps ready l)
    {checked poll stop lag : Nat}
    (issue : checked ≤ poll ∧ poll ≤ checked + l.issue)
    (wake : poll ≤ ready ∧ ready ≤ poll + (stop - poll))
    (requests suspended : Pin → Set Nat)
    (start : requests pin ⊆ Set.Ici checked)
    (provider : ∀ i t r, Due pin steps ready i t → steps i = some r → r.pin = pin →
      (r.reply = .cleared → requests pin ⊆ Set.Iio r.finished) ∧
      (r.reply = .gone → suspended pin ⊆ Set.Iio r.finished))
    (response : Responsive (requests pin) (suspended pin) lag)
    {profile : RetainedProfile} {first last : Reading}
    {completed : Pin → Reading → Option Nat} {paused eligible : Nat}
    (split : durations profile first last (completed pin) = some (paused, eligible))
    [DecidablePred (· ∈ suspended pin)]
    (aligned : paused = ((Finset.Ico first.clockUsec last.clockUsec).filter (· ∈ suspended pin)).card) :
    last.clockUsec - first.clockUsec ≤ eligible +
      (max (checked + l.issue) stop + l.wake + l.attempt +
        l.failures * (l.retry + l.attempt) - checked) + lag := by
  obtain ⟨i, t, r, due, step, same, terminal, _, bound⟩ := progress.finishes
  obtain ⟨clear, gone⟩ := provider i t r due step same
  -- After disappearance only earlier requests can witness physical pauses.
  have prior : Responsive (requests pin ∩ Set.Iio r.finished) (suspended pin) lag := fun u pausedAt => by
    obtain ⟨s, requestedAt, past, recent⟩ := response u pausedAt
    refine ⟨s, ⟨requestedAt, ?_⟩, past, recent⟩
    cases reply : r.reply with
    | retry => exact (terminal reply).elim
    | cleared => exact clear reply requestedAt
    | gone => exact lt_of_le_of_lt past (gone reply pausedAt)
  apply eligible_bound split (opened := checked) (clear := none) _ prior aligned
  rintro s ⟨requestedAt, earlier⟩
  have lower : checked ≤ s := start requestedAt
  change s < r.finished at earlier
  simp only [requested, Option.getD_none, min_self, Set.mem_Ico]; omega

/-- A punctual clear on a replacement file cannot serve the original pin,
even when the operating system reused its descriptor number. -/
public theorem wrong_pin {other : Pin} (different : other ≠ pin) :
    let steps := fun _ : Nat => some (Restore.mk other ready ready .cleared)
    Progress other steps ready l ∧ ¬ Progress pin steps ready l := by
  intro steps
  refine ⟨⟨fun _ => 0, Nat.zero_le _, fun i t due => ?_⟩, fun ⟨_, _, run⟩ => ?_⟩
  · cases due with
    | first => exact ⟨_, rfl, rfl, le_rfl, Nat.le_add_right _ _, le_rfl, Nat.le_add_right _ _, by simp⟩
    | next _ step _ retry => cases step; cases retry
  · obtain ⟨_, step, same, _⟩ := run 0 ready .first
    cases step; exact different same

/-- An arbitrarily long succession of punctual retries on the right
object can leave cleanup unfinished. No finite failure budget fits it. -/
public theorem retries_forever (pin : Pin) (start delay : Nat) :
    let steps := fun i : Nat =>
      some (Restore.mk pin (start + i * delay) (start + (i + 1) * delay) .retry)
    (∀ i, Due pin steps start i (start + i * delay)) ∧
    ∀ l, ¬ Progress pin steps start l := by
  intro steps
  refine ⟨fun i => ?_, fun l progress => ?_⟩
  · induction i with
    | zero => simpa using (Due.first (pin := pin) (steps := steps) (ready := start))
    | succ i ih => exact .next (r := Restore.mk pin (start + i * delay) (start + (i + 1) * delay) .retry) ih rfl rfl rfl
  · obtain ⟨_, _, _, _, step, _, terminal, _⟩ := progress.finishes; cases step; exact terminal rfl

/-- A write outlasting a two-second lease can leave a freeze outstanding
at the deadline, even if polling adds no delay and the first restore works. -/
public theorem blocked_issue :
    let w : Window := ⟨0, 0, 2250000, none, 2250001, []⟩
    let l : Limits := ⟨2250000, 0, 1, 20000, 0⟩
    w.Within 2000000 l ∧ 2000000 ∈ w.exposure ∧
      2000000 ∉ requested w.opened 2000000 none ∧ w.limit 2000000 l = 2250001 := by
  simp [Window.Within, Window.stop, Window.exposure, Window.limit, requested]

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (ExecutionIdentity)

/-- Deployment evidence for one opportunity. The protected launcher
supplies the exact grant. A unit name alone cannot supply it. -/
public structure Target (Pin : Type) where
  /-- The charged native dispatch, execution identity and recovery epoch. -/
  binding : Binding DispatchHandle ExecutionIdentity
  /-- The independently observed invocation of that execution. -/
  invocation : String
  /-- Lifetime identity of the open control object. -/
  pin : Pin

/-- Index a spend in one serialized registration history, counting from
zero. Skips need no control handle. A withdrawal can still spend the marker. -/
public def Spent (log : List (Decision × Option (Target Pin))) (i : Nat)
    (target : Target Pin) (attempt : Option Window) : Prop :=
  log[i]? = some (.spend attempt, some target) ∧
    ∀ j < i, log[j]?.map Prod.fst = some .skip

variable {log : List (Decision × Option (Target Pin))} {i : Nat}
  {target : Target Pin} {attempt : Option Window}

/-- Erasing the launcher and handle preserves the original spend decision. -/
public theorem Spent.accepted (spent : Spent log i target attempt) :
    Accepted (log.map Prod.fst) attempt := by
  obtain ⟨lt, atSpend⟩ := List.getElem?_eq_some_iff.mp spent.1
  refine ⟨(log.take i).map Prod.fst, (log.drop (i + 1)).map Prod.fst, ?_, fun d mem => ?_⟩
  · have split := List.take_append_drop i log; rw [List.drop_eq_getElem_cons lt, atSpend] at split
    exact (congrArg (List.map Prod.fst) split).symm.trans (by simp)
  · obtain ⟨j, lt, eq⟩ := List.mem_iff_getElem.mp mem
    have key := List.getElem?_eq_some_iff.mpr ⟨lt, eq⟩; have prior : j < i := by simp at lt; omega
    rw [List.getElem?_map, List.getElem?_take, ite_eq_left prior] at key
    exact Option.some.inj (key.symm.trans (spent.2 _ prior))

/-- Replacement adds decisions to the history without rewriting earlier
positions. -/
public theorem Spent.append (spent : Spent log i target attempt) (more) :
    Spent (log ++ more) i target attempt := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp spent.1
  exact ⟨by rw [List.getElem?_append_left lt]; exact spent.1, fun j hj => by
    rw [List.getElem?_append_left (hj.trans lt)]; exact spent.2 j hj⟩

/-- The position and target are unique even for indistinguishable
timestamps. This also rules out a different descriptor at the same key. -/
public theorem Spent.unique {j other later}
    (spent : Spent log i target attempt) (next : Spent log j other later) :
    i = j ∧ target = other ∧ attempt = later := by
  have same : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := next.2 i h; simp [spent.1] at this
    · exact h
    · have := spent.2 j h; simp [next.1] at this
  subst j; have eq := spent.1.symm.trans next.1; simp at eq
  exact ⟨rfl, eq.2, spent.accepted.unique next.accepted⟩

/-- Requests attributed to any permitted issuer for this registration.
The provider specifies outstanding ticks by issuer position and open object. -/
public def outstanding (events : List (Decision × Option (Target Pin)))
    (requests : Nat → Pin → Set Nat) : Set Nat :=
  {t | ∃ j other window, Spent events j other (some window) ∧ t ∈ requests j other.pin}

/-- Even after replacement, only the original issuer can contribute
requests. This alone puts no bound on how long its last write persists. -/
public theorem Spent.original (spent : Spent log i target (some w)) (more)
    (requests : Nat → Pin → Set Nat) :
    outstanding (log ++ more) requests = requests i target.pin := by
  have first := spent.append more; ext t
  exact ⟨fun ⟨j, other, _, next, h⟩ => by obtain ⟨rfl, rfl, _⟩ := first.unique next; exact h,
    fun h => ⟨_, _, _, first, h⟩⟩

/-- Use the original deadline and physical grant after replacement.
A clear needs to end only the original issuer's requests. No caller
needs to assume a completed window or its list of retry times. -/
public theorem Spent.resume (spent : Spent log i target (some w)) (more)
    {required : Set ExecutionIdentity}
    {closed : Quiescence DispatchHandle ExecutionIdentity → Prop}
    {after : State DispatchHandle ExecutionIdentity} {labels} {now lag : Nat}
    (progress : Progress target.pin steps ready l)
    (fresh : w.opened ≤ w.checked ∧ w.checked < w.opened + lease)
    (issue : w.checked ≤ w.poll ∧ w.poll ≤ w.checked + l.issue)
    (wake : w.poll ≤ ready ∧ ready ≤ w.poll + (w.stop lease - w.poll))
    (trace : (session target.binding required closed).MTr .initial labels after)
    (actual : Inventory ExecutionIdentity)
    (coherent : ∀ e, after.retained.evidence = some e → e.observation.Interprets actual)
    (coverage : actual.outstanding ⊆ required)
    (requests : Nat → Pin → Set Nat) (paused : Nat → Set ExecutionIdentity)
    (response : Responsive (outstanding (log ++ more) requests)
      {t | target.binding.occurrence ∈ paused t} lag)
    (provider : ∀ j t r, Due target.pin steps ready j t → steps j = some r → r.pin = target.pin →
      (r.reply = .cleared → requests i target.pin ⊆ Set.Iio r.finished) ∧
      (r.reply = .gone → r.finished ≤ now → target.binding.occurrence ∉ actual.live))
    (later : w.opened + lease + l.issue + l.wake + l.attempt +
      l.failures * (l.retry + l.attempt) + lag ≤ now) :
    target.binding.occurrence ∉ actual.live ∨
      target.binding.occurrence ∈ actual.live ∧ target.binding.occurrence ∉ paused now ∧
      after.retained.phase.holds ∧ .start .started ∉ labels := by
  rw [spent.original more requests] at response
  apply progress.resume issue wake trace actual coherent coverage (requests i) paused response provider
  unfold Window.stop; omega

/-- A replacement starting from an erased marker can accept a second
identical spend. Preserving the marker still cannot supply the missing
restore if the original watchdog dies after issuing the request. -/
public theorem lost_watchdog (original : Target Pin) (window : Window) (due : Nat) (limits : Limits) :
    let spend := (Decision.spend (some window), some original)
    Spent [spend] 0 original (some window) ∧
    ¬ Spent [spend, spend] 1 original (some window) ∧
    ¬ Progress original.pin (fun _ => none) due limits := by
  intro spend
  refine ⟨⟨rfl, by simp⟩, fun second => by have := second.2 0 Nat.zero_lt_one; simp [spend] at this,
    fun progress => by obtain ⟨_, _, _, _, missing, _⟩ := progress.finishes; contradiction⟩

/-- Even with the same key, assignment, occurrence, invocation and
control pin, changing the dispatch bytes cannot recover the spend. -/
public theorem Spent.changed_descriptor (spent : Spent log i target attempt)
    (more) (j : Nat) (later : Option Window) (other : String)
    (changed : target.binding.attempt.dispatch.descriptor ≠ other) :
    let crossed : Target Pin := { target with binding.attempt.dispatch.descriptor := other }
    ¬ Spent (log ++ more) j crossed later := fun next =>
  changed (congrArg (fun t : Target Pin => t.binding.attempt.dispatch.descriptor)
    ((spent.append more).unique next).2.1)

end Watchdog

end Hydra.Usage.Pause

namespace Hydra.Scheduler.HeldLoad

open Hydra.Usage PhaseTelemetry

private theorem measured {s : Sample} {p : Point} {m : Metric} {v : Nat}
    (step : PhaseSampler.interval s.first s.last = some p) (value : pointValue p m = some v) :
    match m with
    | .cpuMilli => ∃ start delta, s.first.cpuUsec = some start ∧
        s.last.cpuUsec = some (start + delta) ∧
        ∀ rate, v ≤ rate ↔ delta * 1000 ≤ rate * (s.last.clockUsec - s.first.clockUsec)
    | .runnableMilli => s.last.runnableMilli = some v
    | .memoryBytes => s.last.memoryBytes = some v := by
  cases m with
  | cpuMilli =>
    obtain ⟨_, _, elapsed, counter⟩ := PhaseAccounting.checked step
    have upper (rate : Nat) := RecordingForecast.pointValue_le_iff p rate
    simp [value, RecordingForecast.Bounds] at upper
    obtain ⟨positive, delta, used, _⟩ := (upper v).mp le_rfl
    obtain ⟨start, first, last⟩ := (counter delta).mp used
    exact ⟨start, delta, first, last, fun rate => by
      rw [upper, ← elapsed, Nat.add_sub_cancel_left]; simp [used, positive]⟩
  | runnableMilli | memoryBytes =>
    unfold PhaseSampler.interval at step; simp [guard] at step
    split at step
    · simp only [Option.bind_some, Option.some.injEq] at step; subst p; exact value
    · contradiction

/-- A known slot uses a unique binding and sample for this worker. CPU
is the least whole milli-thread bound on the measured interval average.
Gauges use the endpoint, with a shared memory basis for byte readings. -/
public theorem cell_measurement {c : Config} {samples : Array Sample} {budget : Budget} {i v : Nat}
    (known : (held c samples budget)[i]? = some (some v)) :
    ∃ b s, c.plan.bindings.filter (·.expected.worker == budget.worker) = #[b] ∧
      samples.filter (·.meter.worker == budget.worker) = #[s] ∧ s.meter = b.expected ∧
      s.first.incarnation = s.meter.incarnation ∧ s.last.incarnation = s.meter.incarnation ∧
      s.first.clockUsec < s.last.clockUsec ∧ s.meter.scope.domain = budget.measurement.domain ∧
      match budget.metric with
      | .cpuMilli => ∃ start delta, s.first.cpuUsec = some start ∧
          s.last.cpuUsec = some (start + delta) ∧
          ∀ rate, v ≤ rate ↔ delta * 1000 ≤ rate * (s.last.clockUsec - s.first.clockUsec)
      | .runnableMilli => s.last.runnableMilli = some v
      | .memoryBytes => s.last.memoryBytes = some v ∧ ∃ basis,
          s.meter.scope.memoryBasis = some basis ∧ budget.measurement.memoryBasis = some basis := by
  obtain ⟨_, o, found, _, _, _, _, _, rfl⟩ := (cell_eq_some_iff ..).mp known
  delta observe at found
  generalize c.plan.bindings.filter (·.expected.worker == budget.worker) = bs at found ⊢
  rcases bs with ⟨_ | ⟨b, _ | _⟩⟩ <;> try contradiction
  generalize samples.filter (·.meter.worker == budget.worker) = ss at found ⊢
  rcases ss with ⟨_ | ⟨s, _ | _⟩⟩ <;> try contradiction
  obtain ⟨_, check, found⟩ := Option.bind_eq_some_iff.mp found
  simp [guard, Option.bind_eq_some_iff, Array.getLit] at check found
  obtain ⟨_, _, domain, read⟩ := found
  have fromPair :
      (budget.metric = .memoryBytes → ∃ basis, b.expected.scope.memoryBasis = some basis ∧
        budget.measurement.memoryBasis = some basis) ∧
      ∃ p, PhaseSampler.interval s.first s.last = some p ∧ pointValue p budget.metric = some o.value := by
    split at read
    · simp [Option.bind_eq_some_iff, Option.isSome_iff_exists] at read
      obtain ⟨⟨⟨basis, provided⟩, same⟩, p, step, _, result, rfl⟩ := read
      exact ⟨fun _ => ⟨basis, provided, same.symm.trans provided⟩, p, step, result⟩
    · rename_i different; simp [Option.bind_eq_some_iff] at read
      obtain ⟨p, step, _, result, rfl⟩ := read; exact ⟨fun h => (different h).elim, p, step, result⟩
  obtain ⟨basis, p, step, result⟩ := fromPair
  obtain ⟨same, positive, _⟩ := PhaseAccounting.checked step
  refine ⟨b, s, rfl, rfl, check.1, ?_⟩; rw [check.1]
  refine ⟨check.2, same.symm.trans check.2, positive, domain, ?_⟩
  cases metric : budget.metric <;>
    (rw [metric] at result; have data := measured (s := s) step result; first | exact data | exact ⟨data, basis metric⟩)

/-- In a supported CPU slot, zero means the counter was present at both
ends and unchanged. This says nothing about load after the last reading. -/
public theorem cpu_zero_iff {c : Config} {samples : Array Sample} {budget : Budget} {i v : Nat}
    (known : (held c samples budget)[i]? = some (some v)) (cpu : budget.metric = .cpuMilli)
    {s : Sample} (present : s ∈ samples) (worker : s.meter.worker = budget.worker) :
    v = 0 ↔ ∃ n, s.first.cpuUsec = some n ∧ s.last.cpuUsec = some n := by
  obtain ⟨_, actual, _, readings, _, _, _, _, _, measurement⟩ := cell_measurement known
  have selected : s ∈ samples.filter (·.meter.worker == budget.worker) :=
    Array.mem_filter.mpr ⟨present, beq_iff_eq.mpr worker⟩
  rw [readings] at selected
  have same : s = actual := by simpa using selected
  subst actual; rw [cpu] at measurement
  obtain ⟨start, delta, first, last, bound⟩ := measurement
  simpa [first, last, Nat.mul_eq_zero] using bound 0

private theorem cpu_pair_iff (s : Sample) (v : Nat) :
    (∃ p, PhaseSampler.interval s.first s.last = some p ∧ pointValue p .cpuMilli = some v) ↔
      s.first.incarnation = s.last.incarnation ∧ s.first.clockUsec < s.last.clockUsec ∧
      ∃ start delta, s.first.cpuUsec = some start ∧ s.last.cpuUsec = some (start + delta) ∧
        ∀ rate, v ≤ rate ↔ delta * 1000 ≤ rate * (s.last.clockUsec - s.first.clockUsec) := by
  constructor
  · rintro ⟨p, step, value⟩
    obtain ⟨same, later, _⟩ := PhaseAccounting.checked step; exact ⟨same, later, measured (s := s) step value⟩
  · rintro ⟨same, later, start, delta, initial, final, least⟩
    obtain ⟨p, step⟩ : ∃ p, PhaseSampler.interval s.first s.last = some p := by simp [PhaseSampler.interval, same, later, guard]
    obtain ⟨_, _, elapsed, counter⟩ := PhaseAccounting.checked step
    have used := (counter delta).mpr ⟨start, initial, final⟩
    have duration : 0 < p.runningUsec := by omega
    have bounds (rate : Nat) : (∃ n, pointValue p .cpuMilli = some n ∧ n ≤ rate) ↔ v ≤ rate := by
      rw [RecordingForecast.pointValue_le_iff, least, ← elapsed, Nat.add_sub_cancel_left]
      simp [RecordingForecast.Bounds, duration, used]
    obtain ⟨n, value, upper⟩ := (bounds v).mpr le_rfl; have lower := (bounds n).mp ⟨n, value, le_rfl⟩
    exact ⟨p, step, by rwa [Nat.le_antisymm lower upper]⟩

/-- For a single binding and sample on the requested worker, characterize
the CPU prediction directly from the inputs. A zero budget for age or
persistence cannot supply a positive-width prediction. -/
public theorem cpu_cell_iff {c : Config} {samples : Array Sample} {budget : Budget}
    {b : Binding} {s : Sample} {i v : Nat} (cpu : budget.metric = .cpuMilli)
    (bound : c.plan.bindings.filter (·.expected.worker == budget.worker) = #[b])
    (read : samples.filter (·.meter.worker == budget.worker) = #[s]) :
    (held c samples budget)[i]? = some (some v) ↔
      i < c.slots ∧ s.meter = b.expected ∧
      s.first.incarnation = b.expected.incarnation ∧
      s.last.incarnation = b.expected.incarnation ∧
      (∀ field ∈ [b.expected.worker, b.expected.scope.provider, b.expected.scope.identity,
        b.expected.incarnation, b.expected.clockId], field.trimAscii.isEmpty = false) ∧
      (∀ other ∈ c.plan.bindings, other.expected.worker ≠ budget.worker →
        b.expected.clockId = other.expected.clockId →
        b.expected.scope.provider = other.expected.scope.provider →
        b.expected.scope.identity ≠ other.expected.scope.identity ∧
          b.expected.incarnation ≠ other.expected.incarnation) ∧
      b.expected.scope.domain = budget.measurement.domain ∧
      s.first.clockUsec < s.last.clockUsec ∧
      c.plan.cutMs ≤ c.plan.originMs ∧ 0 < c.slotUsec ∧
      s.last.clockUsec ≤ b.cutUsec ∧ b.cutUsec ≤ s.first.clockUsec + b.maxAgeUsec ∧
      b.cutUsec + (c.plan.originMs - c.plan.cutMs) * 1000 + (i + 1) * c.slotUsec ≤
        s.last.clockUsec + b.persistUsec ∧
      ∃ start delta, s.first.cpuUsec = some start ∧ s.last.cpuUsec = some (start + delta) ∧
        ∀ rate, v ≤ rate ↔ delta * 1000 ≤ rate * (s.last.clockUsec - s.first.clockUsec) := by
  rw [cell_eq_some_iff]
  have parse {o : Observation} : observe c.plan samples budget = some o ↔
      s.meter = b.expected ∧ s.first.incarnation = b.expected.incarnation ∧
      (∀ field ∈ [b.expected.worker, b.expected.scope.provider, b.expected.scope.identity,
        b.expected.incarnation, b.expected.clockId], field.trimAscii.isEmpty = false) ∧
      (∀ other ∈ c.plan.bindings, other.expected.worker ≠ budget.worker →
        b.expected.clockId = other.expected.clockId →
        b.expected.scope.provider = other.expected.scope.provider →
        b.expected.scope.identity ≠ other.expected.scope.identity ∧
          b.expected.incarnation ≠ other.expected.incarnation) ∧
      b.expected.scope.domain = budget.measurement.domain ∧
      ∃ p v, PhaseSampler.interval s.first s.last = some p ∧ pointValue p .cpuMilli = some v ∧
        (⟨b, s.first.clockUsec, s.last.clockUsec, v⟩ : Observation) = o := by
    delta observe; rw [bound, read]; refine Option.bind_eq_some_iff.trans ?_
    have members (p : Binding → Prop) : (∀ x ∈ c.plan.bindings, p x) ↔
        ∀ i (h : i < c.plan.bindings.size), p c.plan.bindings[i] :=
      ⟨fun all i h => all _ (Array.getElem_mem h), fun all x hx => by
        obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp hx; exact all i h⟩
    simp [cpu, aliases, guard, Option.bind_eq_some_iff, Array.getLit, members, and_assoc]
  simp [parse, cpu_pair_iff]; intro _; grind only

end Hydra.Scheduler.HeldLoad
