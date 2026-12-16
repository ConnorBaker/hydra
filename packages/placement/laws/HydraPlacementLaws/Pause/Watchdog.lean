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

/-- A write outlasting a two-second lease can leave a freeze outstanding
at the deadline, even if polling adds no delay and the first restore works. -/
public theorem blocked_issue :
    let w : Window := ⟨0, 0, 2250000, none, 2250001, []⟩
    let l : Limits := ⟨2250000, 0, 1, 20000, 0⟩
    w.Within 2000000 l ∧ 2000000 ∈ w.exposure ∧
      2000000 ∉ requested w.opened 2000000 none ∧ w.limit 2000000 l = 2250001 := by
  simp [Window.Within, Window.stop, Window.exposure, Window.limit, requested]

end Hydra.Usage.Pause.Watchdog
