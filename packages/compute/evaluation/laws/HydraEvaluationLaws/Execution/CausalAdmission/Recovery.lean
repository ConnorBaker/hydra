module

public import HydraEvaluationLaws.Execution.CausalAdmission
import all HydraEvaluationLaws.Execution.CausalAdmission
import all Batteries.Data.Except
import all HydraIngestion.EvaluationIngestion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.AuthorizedCompletion
import all HydraStoreApi.Evaluation
import all HydraAuthorityLaws.Execution.SchedulerProgress
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraAuthority.GrantProposal
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.ReservedGrant
import all HydraAuthorityLaws.Execution.PrefixService

/-!
# Recovering an initial grant after contention

A planning turn prepares the exact call. A full pool at a later submission
does not consume the operation. The first contact that clears reservation
checks must still find the expected generation. Only the retained receipt
and caller state need survive the intervening actions before recovery.
-/

namespace Hydra.CausalAdmission

open Cslib SchedulerProgress

variable {R : Type} [Fintype R] {n : Nat}

/-- Caller state and authority for one shared-scope operation. -/
public abbrev Focus (R : Type) := SchedulerProgress.State Attempt (Context R) Nat Nat Work Work
local notation "cycleAt" => cycle Context.limit Context.charge authorize eligible

/-- A serviced contact meets the reservation policy and fits the counted
load at that instant. The assignment comparison is a separate check. -/
@[expose] public def Opportunity (s : Scope R) (c : Candidate) (contact : Contact) : Prop :=
  contact ≠ .unavailable ∧
  (s.reservation.reserve Context.limit Context.charge authorize eligible
    (ReservedGrant.State.reservationProposal c.key c.call.request)).1 = true

/-- Finite restriction of the focused protocol. Each step includes intervening
work, which may change everything except the watched record and caller.
An observed reply here includes local settlement of a matching receipt. -/
@[expose] public def Reconciles (states : ωSequence (Focus R)) (contacts : ωSequence Contact)
    (c : Candidate) (start last : Nat) : Prop :=
  ∀ t, start ≤ t → t ≤ last →
    let after := cycleAt (states t) (contacts t)
    (states (t + 1)).record c.call = after.record c.call ∧
      (states (t + 1)).caller = after.caller

variable {states : ωSequence (Focus R)} {contacts : ωSequence Contact} {c : Candidate}
  {start last : Nat}

private theorem wait_until {t : Nat} (steps : Reconciles states contacts c start last)
    (pending : (states start).caller = .pending c.call)
    (fresh : (states start).record c.call = none)
    (lower : start ≤ t) (upper : t ≤ last)
    (miss : ∀ u, start ≤ u → u < t → ¬Opportunity (states u).authority c (contacts u)) :
    (states t).caller = .pending c.call ∧ (states t).record c.call = none := by
  induction t, lower using Nat.le_induction with
  | base => exact ⟨pending, fresh⟩
  | succ t le ih =>
    obtain ⟨waiting, absent⟩ := ih (by omega) (fun u lo hi => miss u lo (by omega))
    obtain ⟨record, caller⟩ := steps t le (by omega)
    rw [caller, record]
    by_cases reached : contacts t = .unavailable
    · rw [reached]
      exact ⟨waiting, absent⟩
    have refused := (states t).authority.reservation_refusal_unchanged
      Context.limit Context.charge authorize eligible c.key c.operation c.call.request absent
      (Bool.eq_false_iff.mpr fun fits => miss t le (by omega) ⟨reached, fits⟩)
    simp only [Candidate.call] at refused
    cases kind : contacts t with
    | unavailable => contradiction
    | lost | observed =>
      simp [cycle, waiting, GrantProposal.State.retry, refused,
        GrantProposal.State.advance, State.record, Candidate.call] at absent ⊢
      exact absent

private theorem commit {t : Nat} (steps : Reconciles states contacts c start last)
    (lower : start ≤ t) (upper : t ≤ last) (reached : contacts t ≠ .unavailable)
    (waiting : (states t).caller = .pending c.call)
    (admitted : Admitted (states t).authority c) :
    Accepted (states (t+1)) c.call 0 ∧
    ((states (t+1)).caller = .settled c.call (.granted 0) ↔ contacts t = .observed) := by
  obtain ⟨record, caller⟩ := steps t lower upper
  have result := admitted.1
  have installed := admitted.2.1.1
  unfold submit at result installed
  simp only [Candidate.call] at result installed
  cases kind : contacts t with
  | unavailable => contradiction
  | lost | observed =>
    simp only [Accepted, record, caller, kind, cycle, waiting, GrantProposal.State.retry]
    simp [State.record, result, installed, GrantProposal.State.advance, Candidate.call]

private theorem recover {t : Nat} (steps : Reconciles states contacts c start last)
    (lower : start ≤ t) (upper : t ≤ last)
    (accepted : Accepted (states (t+1)) c.call 0)
    (initial : (states (t+1)).caller = .settled c.call (.granted 0) ↔ contacts t = .observed) :
    Accepted (states (last+1)) c.call 0 ∧
      ((states (last+1)).caller = .settled c.call (.granted 0) ↔
        ∃ u, t ≤ u ∧ u ≤ last ∧ contacts u = .observed) := by
  induction last, upper using Nat.le_induction with
  | base =>
    refine ⟨accepted, initial.trans ⟨fun seen => ⟨t, le_rfl, le_rfl, seen⟩, ?_⟩⟩
    rintro ⟨u, lo, hi, seen⟩
    rwa [le_antisymm lo hi]
  | succ k le ih =>
    obtain ⟨active, known⟩ := ih (fun u lo hi => steps u lo (by omega))
    obtain ⟨record, caller⟩ := steps (k+1) (by omega) le_rfl
    constructor
    · have after := cycle_preserves_acceptance Context.limit Context.charge authorize eligible
        (states (k+1)) c.call 0 (contacts (k+1)) active
      unfold Accepted at after ⊢
      rwa [record, caller]
    rw [caller]
    by_cases heard : contacts (k+1) = .observed
    · rw [heard]
      exact iff_of_true (observed_cycle_settles Context.limit Context.charge authorize eligible
        _ _ _ active) ⟨k+1, by omega, le_rfl, heard⟩
    have unchanged : (cycleAt (states (k+1)) (contacts (k+1))).caller = (states (k+1)).caller := by
      cases op : contacts (k+1) with
      | observed => contradiction
      | unavailable => rfl
      | lost =>
        rcases active.2 with pending | pending <;>
          simp [cycle, pending, GrantProposal.State.retry, GrantProposal.State.advance]
    rw [unchanged, known]
    constructor
    · exact fun ⟨u, lo, hi, seen⟩ => ⟨u, lo, by omega, seen⟩
    · rintro ⟨u, lo, hi, seen⟩
      have neq : u ≠ k+1 := fun eq => heard (eq ▸ seen)
      exact ⟨u, lo, by omega, seen⟩

/-- Finite contention and transport assumptions after preparation.
A single serviced opportunity suffices. A competing mutation of the expected
assignment matters only when the fresh operation reaches comparison. -/
public structure Window (states : ωSequence (Focus R)) (contacts : ωSequence Contact)
    (c : Candidate) (start last : Nat) : Prop where
  /-- The chosen operation is initially unused. -/
  fresh : (states start).record c.call = none
  /-- Reconcile the original submission through this finite prefix. -/
  steps : Reconciles states contacts c start last
  /-- Contact and feasibility must coincide at least once. -/
  service : ∃ t, start ≤ t ∧ t ≤ last ∧ Opportunity (states t).authority c (contacts t)
  /-- No competing assignment consumes the initial comparison. -/
  current : ∀ t, start ≤ t → t ≤ last → Opportunity (states t).authority c (contacts t) →
    (states t).record c.call = none → (states t).authority.completion.authority c.key = .pending none

/-- The first serviced reservation opportunity installs the initial grant.
The caller records that exact assignment by the end iff it observes a contact
from that point onward. Earlier observed refusals cannot supply evidence. -/
public theorem Window.outcome (w : Window states contacts c start last)
    (pending : (states start).caller = .pending c.call) :
    ∃ t, start ≤ t ∧ t ≤ last ∧ Opportunity (states t).authority c (contacts t) ∧
      (∀ u, start ≤ u → u < t → ¬Opportunity (states u).authority c (contacts u)) ∧
      Admitted (states t).authority c ∧ Accepted (states (last+1)) c.call 0 ∧
      ((states (last+1)).caller = .settled c.call (.granted 0) ↔
        ∃ u, t ≤ u ∧ u ≤ last ∧ contacts u = .observed) := by
  classical
  let t := Nat.find w.service
  obtain ⟨lo, hi, contact⟩ := Nat.find_spec w.service
  have first : ∀ u, start ≤ u → u < t → ¬Opportunity (states u).authority c (contacts u) :=
    fun u lower earlier found => Nat.find_min w.service earlier ⟨lower, by omega, found⟩
  obtain ⟨waiting, absent⟩ := wait_until w.steps pending w.fresh lo hi first
  have ready : Ready (states t).authority c := by
    apply (enabled_iff ..).mp
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Option.isNone_iff_eq_none.mpr absent, decide_eq_true (w.current t lo hi contact absent)⟩,
      contact.2⟩
  have installed := admit ready
  obtain ⟨accepted, initial⟩ := commit w.steps lo hi contact.1 waiting installed
  exact ⟨t, lo, hi, contact, first, installed, recover w.steps lo hi accepted initial⟩

/-- Within one rotation the planning visit need only be ready at the turn.
A finite retry window with a final observed contact then suffices, including
direct delivery. Neither the roster nor spare capacity needs to stay fixed
while awaiting the serviced opportunity.
The recovered grant is historical and may no longer be dispatchable. -/
public theorem rotating_recovery {run : ωSequence (Frame R n)} (i : Fin (n+1))
    (same : ∀ t, (states t).authority = (run t).scope)
    (prepare : PrefixService.PreparesBy PrefixService.eager (watch run i)
      (fun t => (states t).caller) c.call)
    (idle : (states start).caller = .unprepared)
    (onTurn : ∀ t, start ≤ t → t < start + (n+1) → visit rotating run t = some i →
      (run t).roster i = c ∧ Ready (run t).scope c)
    (retry : ∀ t, start ≤ t → t < start + (n+1) → (states t).caller = .unprepared →
      propose rotating run t = some c →
      (states (t+1)).caller = .pending c.call →
        Window states contacts c (t+1) last)
    (observed : contacts last = .observed) :
    ∃ t, start ≤ t ∧ t < start + (n+1) ∧ propose rotating run t = some c ∧
      (states (t+1)).caller = .pending c.call ∧
      ∃ u, t < u ∧ u ≤ last ∧ contacts u ≠ .unavailable ∧ Admitted (run u).scope c ∧
        (states (last+1)).caller = .settled c.call (.granted 0) ∧
        (run (last+1)).scope.completion.records (c.key, c.operation) =
          some ⟨c.call.request, .granted 0⟩ := by
  have existsTurn := turn run start i
  let t := Nat.find existsTurn
  obtain ⟨lo, hi, seen⟩ := Nat.find_spec existsTurn
  have before : ∀ u, start ≤ u → u ≤ t → (states u).caller = .unprepared := by
    intro u lower upper
    induction u, lower using Nat.le_induction with
    | base => exact idle
    | succ u le ih =>
      have missed : visit rotating run u ≠ some i :=
        fun hit => Nat.find_min existsTurn upper ⟨le, by omega, hit⟩
      have off : (watch run i u).visited = false := decide_eq_false missed
      simpa [off] using prepare u (ih (by omega))
  obtain ⟨fixed, ready⟩ := onTurn t lo hi seen
  have enabledAt : (watch run i t).enabled = true := by
    change enabled (run t).scope ((run t).roster i) = true
    rw [fixed, enabled_iff]
    exact ready
  have hit : (watch run i t).visited = true := decide_eq_true seen
  have proposal : propose rotating run t = some c := by
    change visit rotating run t = some i at seen
    simp [propose, seen, Frame.observe, fixed, (enabled_iff ..).mpr ready]
  have pending : (states (t+1)).caller = .pending c.call := by
    simpa [enabledAt, hit, PrefixService.eager_prompt _ _ enabledAt hit,
      GrantProposal.State.advance] using prepare t (before t lo le_rfl)
  obtain ⟨u, later, bound, contact, _, installed, accepted, heard⟩ :=
    (retry t lo hi (before t lo le_rfl) proposal pending).outcome pending
  refine ⟨t, lo, hi, proposal, pending, u, later, bound, contact.1, ?_,
    heard.mpr ⟨last, bound, le_rfl, observed⟩, ?_⟩
  · rwa [← same]
  · rw [← same]
    exact accepted.1

/-- The caller observes a refusal while a competitor holds the only slot.
The next contact gets the grant but loses the reply. A response somewhere
in the window is insufficient, even with exact reconciliation. -/
public theorem observed_too_early :
    ∃ (trace : ωSequence (Focus Unit)) (events : ωSequence Contact) (candidate : Candidate),
      Window trace events candidate 0 1 ∧
      (trace 0).caller = .pending candidate.call ∧ events 0 = .observed ∧
      (submit (trace 0).authority candidate).1 = .reservationRefused ∧
      events 1 = .lost ∧ Accepted (trace 2) candidate.call 0 ∧
      (trace 2).caller = .pending candidate.call := by
  let job : Job := ⟨"drv", [("out", none)]⟩
  let seed : Reports := .initial ⟨1, 2, 3⟩
  let reports := (seed.offer ["a"] (.ok job)).2
  let candidate : Candidate := ⟨⟨1, 0⟩, 7, 1, ⟨4, (1, 2, 3), ["a"], job, "out"⟩⟩
  let context : Context Unit := ⟨fun _ => reports, fun _ _ _ => true,
    fun _ _ => true, fun _ _ => true, fun _ => 1, fun _ _ => 1⟩
  let free : Focus Unit := ⟨⟨⟨∅, context⟩, Completion.GrantRecovery.State.empty.reserve candidate.key⟩,
    .pending candidate.call⟩
  let rival : Attempt := (⟨0, 0⟩, 0)
  let busy := { free with authority.reservation.held := {rival} }
  let events : ωSequence Contact := ⟨fun | 0 => .observed | _ => .lost⟩
  let trace : ωSequence (Focus Unit) := ⟨fun
    | 0 => busy
    | 1 => free
    | _ => cycleAt free .lost⟩
  have w : Window trace events candidate 0 1 := by
    refine ⟨rfl, ?_, ⟨1, by decide, le_rfl, by decide +revert, by decide +revert⟩, ?_⟩
    · intro t _ bound
      have small : t = 0 ∨ t = 1 := by omega
      rcases small with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · intro t _ bound _ _
      have small : t = 0 ∨ t = 1 := by omega
      rcases small with rfl | rfl <;> rfl
  obtain ⟨_, _, _, _, _, _, result, _⟩ := w.outcome rfl
  exact ⟨trace, events, candidate, w, rfl, rfl, rfl, rfl, result, rfl⟩

end Hydra.CausalAdmission
