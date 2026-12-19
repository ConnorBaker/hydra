module

public import HydraSystemLaws.Placement.Pause
public import HydraCompletionApi.LaunchRecovery
public import HydraWorker.Control
import all HydraSystemLaws.Placement.Pause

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
  refine ⟨(log.take i).map Prod.fst, (log.drop (i+1)).map Prod.fst, ?_, ?_⟩
  · have split := List.take_append_drop i log
    rw [List.drop_eq_getElem_cons lt, atSpend] at split
    exact (congrArg (List.map Prod.fst) split).symm.trans (by simp)
  · intro d mem
    obtain ⟨j, lt, eq⟩ := List.mem_iff_getElem.mp mem
    have key := List.getElem?_eq_some_iff.mpr ⟨lt, eq⟩
    have prior : j < i := by simp at lt; omega
    rw [List.getElem?_map, List.getElem?_take, ite_eq_left prior] at key
    exact Option.some.inj (key.symm.trans (spent.2 _ prior))

/-- Replacement adds decisions to the history without rewriting earlier
positions. -/
public theorem Spent.append (spent : Spent log i target attempt) (more) :
    Spent (log ++ more) i target attempt := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp spent.1
  exact ⟨by rw [List.getElem?_append_left lt]; exact spent.1, fun j hj => by
    rw [List.getElem?_append_left (hj.trans lt)]
    exact spent.2 j hj⟩

/-- The position and target are unique even for indistinguishable
timestamps. This also rules out a different descriptor at the same key. -/
public theorem Spent.unique {j other later}
    (spent : Spent log i target attempt) (next : Spent log j other later) :
    i = j ∧ target = other ∧ attempt = later := by
  have same : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := next.2 i h
      simp [spent.1] at this
    · exact h
    · have := spent.2 j h
      simp [next.1] at this
  subst j
  have eq := spent.1.symm.trans next.1
  simp at eq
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
  have first := spent.append more
  ext t
  constructor
  · rintro ⟨j, other, _, next, h⟩
    obtain ⟨rfl, rfl, _⟩ := first.unique next
    exact h
  · exact fun h => ⟨_, _, _, first, h⟩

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
  unfold Window.stop
  omega

/-- A replacement starting from an erased marker can accept a second
identical spend. Preserving the marker still cannot supply the missing
restore if the original watchdog dies after issuing the request. -/
public theorem lost_watchdog (original : Target Pin) (window : Window) (due : Nat) (limits : Limits) :
    let spend := (Decision.spend (some window), some original)
    Spent [spend] 0 original (some window) ∧
    ¬ Spent [spend, spend] 1 original (some window) ∧
    ¬ Progress original.pin (fun _ => none) due limits := by
  intro spend
  refine ⟨⟨rfl, by simp⟩, fun second => ?_, fun progress => ?_⟩
  · have early := second.2 0 Nat.zero_lt_one
    simp [spend] at early
  · obtain ⟨_, _, _, _, missing, _⟩ := progress.finishes
    contradiction

/-- Even with the same key, assignment, occurrence, invocation and
control pin, changing the dispatch bytes cannot recover the spend. -/
public theorem Spent.changed_descriptor (spent : Spent log i target attempt)
    (more) (j : Nat) (later : Option Window) (other : String)
    (changed : target.binding.attempt.dispatch.descriptor ≠ other) :
    let crossed : Target Pin := { target with binding.attempt.dispatch.descriptor := other }
    ¬ Spent (log ++ more) j crossed later := by
  intro crossed next
  exact changed (congrArg (fun t : Target Pin => t.binding.attempt.dispatch.descriptor)
    ((spent.append more).unique next).2.1)

end Hydra.Usage.Pause.Watchdog
