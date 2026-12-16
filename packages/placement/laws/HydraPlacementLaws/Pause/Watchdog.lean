module

public import HydraPlacementLaws.Pause
import all HydraPlacementLaws.Pause

/-! One serialized spending opportunity per registration. Account for
blocking between the final freshness check and polling, scheduler delay
and retries through the same control handle. Time is in microseconds. -/

namespace Hydra.Usage.Pause.Watchdog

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
  have endTime := retry_bound chain
  have retries := Nat.mul_le_mul_right (l.retry + l.attempt) count
  unfold limit
  omega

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
    obtain ⟨before, after, rfl, clear⟩ := spent
    exact ⟨before, after ++ more, by simp, clear⟩
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨w, ok, _⟩
  cases used.unique ok

variable {history : List Decision} {w : Window} {lease : Nat} {l : Limits}

/-- The one admitted attempt bounds the exposure of the entire history. -/
public theorem Accepted.single (accepted : Accepted history (some w))
    (progress : w.Within lease l) :
    exposure history ⊆ requested w.checked (w.limit lease l - w.checked) none := by
  rintro t ⟨other, allowed, lo, hi⟩
  cases Option.some.inj (accepted.unique allowed)
  have finish := Window.confirmed progress
  simp only [requested, Option.getD_none, min_self, Set.mem_Ico]
  omega

open Hydra.Protocol.WorkerControl.Managed Hydra.WorkerRecovery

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
  simp only [Option.getD_none, min_self]
  unfold Window.limit at *
  omega

open Hydra.Usage.PhaseSampler Hydra.Usage.PhaseProfile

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
  suffices loop : ∀ fuel i t, Due pin steps ready i t → rank i ≤ fuel →
      i + fuel ≤ l.failures →
      t + (if i = 0 then l.wake else l.retry) + l.attempt + fuel * (l.retry + l.attempt) ≤ limit →
      ∃ j u r, Due pin steps ready j u ∧ steps j = some r ∧ r.pin = pin ∧
        r.reply ≠ .retry ∧ j ≤ l.failures ∧ r.finished ≤ limit by
    exact loop l.failures 0 ready .first initial (by omega) (by simp [limit])
  intro fuel
  induction fuel with
  | zero =>
    intro i t due bound count budget
    obtain ⟨r, step, same, _, woke, _, ended, fewer⟩ := run i t due
    exact ⟨i, t, r, due, step, same, fun again => by have := fewer again; omega, by omega, by omega⟩
  | succ n ih =>
    intro i t due bound count budget
    obtain ⟨r, step, same, _, woke, _, ended, fewer⟩ := run i t due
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
  · refine .inr ⟨live, ?_, ?_, (consumed_never_rearms trace).2⟩
    · intro frozen
      obtain ⟨s, outstanding, _, recent⟩ := response now frozen
      cases reply : r.reply with
      | retry => exact terminal reply
      | gone => exact gone reply (by omega) live
      | cleared =>
        have : s < r.finished := clear reply outstanding
        omega
    · by_contra released
      obtain ⟨_, _, empty, _⟩ := settlement_accounts_for_occurrences trace released actual coherent coverage
      have held : binding.occurrence ∈ actual.outstanding := .inl live
      rw [empty] at held
      exact held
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
  have prior : Responsive (requests pin ∩ Set.Iio r.finished) (suspended pin) lag := by
    intro u pausedAt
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
  simp only [requested, Option.getD_none, min_self, Set.mem_Ico]
  omega

/-- A punctual clear on a replacement file cannot serve the original pin,
even when the operating system reused its descriptor number. -/
public theorem wrong_pin {other : Pin} (different : other ≠ pin) :
    let steps := fun _ : Nat => some (Restore.mk other ready ready .cleared)
    Progress other steps ready l ∧ ¬ Progress pin steps ready l := by
  intro steps
  constructor
  · refine ⟨fun _ => 0, Nat.zero_le _, ?_⟩
    intro i t due
    cases due with
    | first => exact ⟨_, rfl, rfl, le_rfl, Nat.le_add_right _ _, le_rfl, Nat.le_add_right _ _, by simp⟩
    | next _ step _ retry =>
      simp only [steps, Option.some.injEq] at step
      cases step
      cases retry
  · rintro ⟨_, _, run⟩
    obtain ⟨_, step, same, _⟩ := run 0 ready .first
    cases step
    exact different same


/-- An arbitrarily long succession of punctual retries on the right
object can leave cleanup unfinished. No finite failure budget fits it. -/
public theorem retries_forever (pin : Pin) (start delay : Nat) :
    let steps := fun i : Nat =>
      some (Restore.mk pin (start + i * delay) (start + (i + 1) * delay) .retry)
    (∀ i, Due pin steps start i (start + i * delay)) ∧
    ∀ l, ¬ Progress pin steps start l := by
  intro steps
  constructor
  · intro i
    induction i with
    | zero => simpa using (Due.first (pin := pin) (steps := steps) (ready := start))
    | succ i ih =>
      exact .next (r := Restore.mk pin (start + i * delay) (start + (i + 1) * delay) .retry)
        ih rfl rfl rfl
  · intro l progress
    obtain ⟨_, _, _, _, step, _, terminal, _⟩ := progress.finishes
    cases step
    exact terminal rfl

/-- A write outlasting a two-second lease can leave a freeze outstanding
at the deadline, even if polling adds no delay and the first restore works. -/
public theorem blocked_issue :
    let w : Window := ⟨0, 0, 2250000, none, 2250001, []⟩
    let l : Limits := ⟨2250000, 0, 1, 20000, 0⟩
    w.Within 2000000 l ∧ 2000000 ∈ w.exposure ∧
      2000000 ∉ requested w.opened 2000000 none ∧ w.limit 2000000 l = 2250001 := by
  simp [Window.Within, Window.stop, Window.exposure, Window.limit, requested]

end Hydra.Usage.Pause.Watchdog
