module

public import HydraPlacementLaws.Admission
import all HydraExecutionLaws.CausalAdmission
import all HydraExecutionLaws.CausalAdmission.Recovery
import all HydraExecutionLaws.GrantAuthorization
import all HydraExecutionLaws.SchedulerProgress
import all HydraAuthority.GrantProposal
import all HydraCompletionApi.ReservedGrant

/-! From a recovered receipt to an authoritative decision. Track interference
after the first grant, including a lost reply and restoration of a controller.
The adapter must supply complete event batches. Endpoint equality cannot
exclude an omitted release and reallocation. Result production, attribution
and policy evidence belong to the worker and its adapter. A decision leaves
physical settlement separate. -/

namespace Hydra.CausalAdmission

open Cslib Scheduler SchedulerProgress Completion Filter
open GrantAuthorization (Independent Live)

variable {R : Type} [Fintype R] {c : Candidate}

local notation "applyEvent" => GrantAuthorization.step Context.limit Context.charge authorize eligible
local notation "retryStep" => cycle Context.limit Context.charge authorize eligible

/-- Intervening authority events in one reservation scope. -/
public abbrev Batch := List (GrantAuthorization.Event
  (GrantProposal.Call Nat Nat (ReservedGrant.Placement Attempt Work Work)) Attempt)

/-- The authority accounts for intervening operations in the original
context. Exact retries, grants on other generations and releases disjoint
from the watched allocation may change concurrent load. -/
@[expose] public def Preserves (c : Candidate) (events : Batch) (before after : Scope R) : Prop :=
  (∀ e ∈ events, Independent c.call e) ∧ after = events.foldl applyEvent before

/-- The exact dispatch, charges and receipt survive this batch. -/
public theorem Preserves.live {before after : Scope R} {ctx : Context R} {events : Batch}
    (history : Preserves c events before after) (live : Live ctx c.call 0 before) :
    Live ctx c.call 0 after := by
  obtain ⟨independent, rfl⟩ := history
  exact List.foldlRecOn (motive := Live ctx c.call 0) events _ live fun _ valid event member =>
    GrantAuthorization.step_preserves_live Context.limit Context.charge authorize eligible
      valid event (independent event member)

variable {states : ωSequence (Focus R)} {contacts : ωSequence Contact}

/-- A receipt alone cannot protect a hold. Beginning with the first
recorded comparison, relate each actual post-cycle authority to the next
snapshot, including the handoff to a replacement. -/
@[expose] public def Tracked (states : ωSequence (Focus R)) (contacts : ωSequence Contact)
    (events : ωSequence Batch) (c : Candidate) (last : Nat) : Prop :=
  ∀ t, t ≤ last →
    let after := retryStep (states t) (contacts t)
    after.record c.call ≠ none → Preserves c (events t) after.authority (states (t+1)).authority

private theorem replay_live {state : Focus R} {ctx : Context R} (contact : Contact)
    (accepted : Accepted state c.call 0) (live : Live ctx c.call 0 state.authority) :
    Live ctx c.call 0 (retryStep state contact).authority := by
  obtain ⟨record, pending | settled⟩ := accepted
  · have replay := state.authority.replay Context.limit Context.charge authorize eligible
      c.call.key c.call.operation c.call.request (.granted 0) record
    cases contact <;> simpa [cycle, pending, GrantProposal.State.retry, replay] using live
  · cases contact <;> simpa [cycle, settled, GrantProposal.State.retry] using live

/-- An uninterrupted authority history recovers the original dispatch and
its charge context together with the receipt. This says nothing about
whether a separate single-use launch permission has been consumed. -/
public theorem Retry.live {s : Snapshot} {p : Snapshot.Plan} {x : Snapshot.Selection}
    {events : ωSequence Batch}
    {resume service response : Nat} (retry : Retry s p x c states contacts resume service response)
    (planned : s.plan = .ok p) (chosen : x ∈ p.selected)
    (track : Tracked states contacts events c (resume + service + response)) :
    let last := resume + service + response
    (states (last+1)).caller = .settled c.call (.granted 0) ∧
      ∃ first, first ≤ resume + service ∧ contacts first ≠ .unavailable ∧
        Admitted (states first).authority c ∧
        ∀ k, first < k → k ≤ last+1 →
          Live (states first).authority.reservation.context c.call 0 (states k).authority := by
  intro last
  obtain ⟨first, hi, sent, waiting, _, admitted, known, _⟩ := retry.first_grant planned chosen
  have bound : first ≤ last := by unfold last; omega
  have accepted := (commit retry.steps (Nat.zero_le first) bound sent waiting admitted).1
  refine ⟨known, first, hi, sent, admitted, ?_⟩
  suffices ∀ k, first + 1 ≤ k → k ≤ last+1 →
      Accepted (states k) c.call 0 ∧
      Live (states first).authority.reservation.context c.call 0 (states k).authority from
    fun k lo upper => (this k lo upper).2
  intro k lower
  induction k, lower using Nat.le_induction with
  | base =>
    intro _
    have called : (retryStep (states first) (contacts first)).authority =
        (submit (states first).authority c).2 := by
      cases h : contacts first with
      | unavailable => contradiction
      | lost | observed => simp [cycle, waiting, GrantProposal.State.retry, submit, Candidate.call]
    have kept := track first bound (by rw [← (retry.steps first (Nat.zero_le _) bound).1, accepted.1]; simp)
    exact ⟨accepted, kept.live (called.symm ▸ admitted.2.1)⟩
  | succ k _ ih =>
    intro upper
    obtain ⟨prior, live⟩ := ih (by omega)
    have next := cycle_preserves_acceptance Context.limit Context.charge authorize eligible
      (states k) c.call 0 (contacts k) prior
    have within : k ≤ last := by omega
    have kept := track k within (by rw [next.1]; simp)
    refine ⟨?_, kept.live (replay_live _ prior live)⟩
    obtain ⟨record, caller⟩ := retry.steps k (Nat.zero_le _) within
    unfold Accepted at next ⊢
    rwa [record, caller]

/-- First occurrence at or after a cut, in the clock of the given trace. -/
@[expose] public def FirstSince (cut : Nat) (p : Nat → Prop) (t : Nat) : Prop :=
  cut ≤ t ∧ p t ∧ ∀ u, cut ≤ u → u < t → ¬p u

private theorem firstSince_exists {cut : Nat} {p : Nat → Prop}
    (hit : ∃ t, cut ≤ t ∧ p t) : ∃ t, FirstSince cut p t := by
  classical
  obtain ⟨lo, yes⟩ := Nat.find_spec hit
  exact ⟨Nat.find hit, lo, yes, fun u ge lt ok => Nat.find_min hit lt ⟨ge, ok⟩⟩

open Snapshot in
/-- From a persistent watched realization to a live dispatch. The page
clock counts committed turns of this source. Retry tick zero is the
preparation of the first selected offer, not the start of the page trace.
Service and observation bounds count retry ticks. A lost grant before
restoration is allowed. Only the first serviced retry after restoration
needs a budget check, and only if the receipt is still absent. -/
public theorem paged_live_service {n : Nat} {i : Fin (n+1)} {snapshots : Nat → Snapshot}
    (w : Visits.Watch i snapshots) (key : Key) (work : Work)
    (candidate : Nat → Alternative → Candidate) (events : ωSequence Batch)
    (start window resume service response : Nat)
    (kind : w.kind = .realization)
    (later : start ≤ window)
    (served : ∃ t, resume ≤ t ∧ t ≤ resume + service ∧ contacts t ≠ .unavailable)
    (heard : ∀ u, FirstSince resume (fun k => contacts k ≠ .unavailable) u →
      ∃ t, u ≤ t ∧ t ≤ u + response ∧ contacts t = .observed) :
    let picked := fun t => (w.page t).visits w.rank ∧
      Visits.Selected (snapshots (Visits.slot i t)) ⟨w.id, .realization, w.offers t⟩
    let bound := window + (w.page window).delay w.rank
    (∀ t, window ≤ t → t ≤ bound → (∀ u, start ≤ u → u < t → ¬picked u) →
      Visits.Step w.rank (w.page t) (w.page (t+1)) ∧ w.submitted t ∧
      Visits.Room (snapshots (Visits.slot i t)) (w.offers t) (w.allowance t)) →
    (∀ t, FirstSince start picked t → t ≤ bound →
      ∀ p, (snapshots (Visits.slot i t)).plan = .ok p →
      ∀ a ∈ (w.offers t).toList, Selection.mk w.id .realization a ∈ p.selected →
      let target := candidate t a
      target.key = key ∧ target.work = work ∧
      (states 0).caller = .pending target.call ∧ (states 0).record target.call = none ∧
      ∀ u v, FirstSince resume (fun k => contacts k ≠ .unavailable) u →
        FirstSince u (fun k => contacts k = .observed) v →
        Reconciles states contacts target 0 v ∧ Tracked states contacts events target v ∧
        (∀ k, k ≤ v → (states k).record target.call = none →
          (states k).authority.completion.authority target.key = .pending none) ∧
        ((states u).record target.call = none →
          Covered (snapshots (Visits.slot i t)) p ⟨w.id, .realization, a⟩ (states u).authority target)) →
    ∃ t, FirstSince start picked t ∧ t ≤ bound ∧
      ∃ p, (snapshots (Visits.slot i t)).plan = .ok p ∧
      ∃ a ∈ (w.offers t).toList, Selection.mk w.id .realization a ∈ p.selected ∧
      let target := candidate t a
      target.key = key ∧ target.work = work ∧ (states 0).caller = .pending target.call ∧
      ∃ u v, FirstSince resume (fun k => contacts k ≠ .unavailable) u ∧ u ≤ resume + service ∧
        FirstSince u (fun k => contacts k = .observed) v ∧ v ≤ u + response ∧
        (states (v+1)).caller = .settled target.call (.granted 0) ∧
        ∃ g, g ≤ u ∧ contacts g ≠ .unavailable ∧ Admitted (states g).authority target ∧
          ∀ k, g < k → k ≤ v+1 →
            Live (states g).authority.reservation.context target.call 0 (states k).authority := by
  intro picked bound turns prepare
  have hit : ∃ t, start ≤ t ∧ t ≤ bound ∧ picked t := by
    by_contra miss
    have aligned := fun t (lo : window ≤ t) (hi : t ≤ bound) =>
      turns t lo hi (fun u ge lt yes => miss ⟨u, ge, lt.le.trans hi, yes⟩)
    obtain ⟨t, lo, hi, seen, chosen⟩ := Visits.within w window
      (fun t l h => ⟨(aligned t l h).1, (aligned t l h).2.1⟩)
      (fun t l h => (aligned t l h).2.2)
    rw [kind] at chosen
    exact miss ⟨t, later.trans lo, hi, seen, chosen⟩
  obtain ⟨t, low, ⟨high, selected⟩, earlier⟩ := firstSince_exists hit
  have first : FirstSince start picked t :=
    ⟨low, selected, fun u lo lt yes => earlier u lo lt ⟨lt.le.trans high, yes⟩⟩
  obtain ⟨p, planned, a, offered, chosen⟩ := first.2.1.2
  obtain ⟨gen, job, pending, fresh, history⟩ := prepare t first high p planned a offered chosen
  obtain ⟨m, lo, hi, ok⟩ := served
  obtain ⟨u, send⟩ := firstSince_exists (p := fun k => contacts k ≠ .unavailable) ⟨m, lo, ok⟩
  obtain ⟨j, lower, upper, observed⟩ := heard u send
  obtain ⟨v, recv⟩ := firstSince_exists (p := fun k => contacts k = .observed) ⟨j, lower, observed⟩
  obtain ⟨steps, track, current, budget⟩ := history u v send recv
  have last : u + 0 + (v-u) = v := by have := recv.1; omega
  have retry : Retry (snapshots (Visits.slot i t)) p ⟨w.id, .realization, a⟩
      (candidate t a) states contacts u 0 (v-u) := by
    refine ⟨pending, fresh, last.symm ▸ steps, ?_, ?_, ⟨u, le_rfl, le_rfl, send.2.1⟩,
      ⟨v, recv.1, last.ge, recv.2.1⟩⟩
    · exact fun k h => current k (h.trans last.le)
    · intro k l h
      obtain rfl : k = u := by omega
      exact budget
  rw [← last] at track
  have result := retry.live planned chosen track
  rw [last] at result
  exact ⟨t, first, high, p, planned, a, offered, chosen, gen, job, pending, u, v, send,
    (le_of_not_gt fun h => send.2.2 m lo h ok).trans hi, recv,
    (le_of_not_gt fun h => recv.2.2 j lower h observed).trans upper, result⟩

/-- A report is indexed by the exact candidate. Its attribution to real
work is an adapter obligation. A missing report, missed contact or policy
abstention makes no decision. -/
@[expose] public def attempt (accept : Work → Outcome → Bool) (c : Candidate)
    (s : Scope R) (reached : Bool) (report : Candidate → Option Outcome) :
    Option (Authorized.ResolveResult × Scope R) :=
  if reached then (report c).bind (decideJob accept s c) else none

/-- While the watched dispatch is current, a serviced proposal applies the
guarded authority operation. Between unsuccessful polls the same history
may admit other work. There is no assumption about service after decision. -/
@[expose] public def Polls (accept : Work → Outcome → Bool) (c : Candidate)
    (run : ωSequence (Scope R)) (reached : ωSequence Bool)
    (report : ωSequence (Candidate → Option Outcome)) (events : ωSequence Batch) : Prop :=
  ∀ t, (run t).completion.pendingDispatch c.key =
      some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩ →
    match attempt accept c (run t) (reached t) (report t) with
    | some (_, next) => run (t+1) = next
    | none => Preserves c (events t) (run t) (run (t+1))

variable {run : ωSequence (Scope R)} {reached : ωSequence Bool}
  {intervening : ωSequence Batch}
  {report : ωSequence (Candidate → Option Outcome)} {accept : Work → Outcome → Bool}

private theorem Polls.live_until {ctx : Context R}
    (steps : Polls accept c run reached report intervening)
    (live : Live ctx c.call 0 (run 0)) (t : Nat)
    (missed : ∀ k, k < t → ¬ (reached k = true ∧ ∃ o, report k c = some o ∧ accept c.work o = true)) :
    Live ctx c.call 0 (run t) := by
  induction t with
  | zero => exact live
  | succ k ih =>
    have prev := ih (fun u lt => missed u (by omega))
    have unchanged := steps k prev.2.1
    have skip : attempt accept c (run k) (reached k) (report k) = none := by
      by_cases hit : reached k = true
      · cases got : report k c with
        | none => simp [attempt, got]
        | some o =>
          have denied : accept c.work o ≠ true :=
            fun yes => missed k (Nat.lt_succ_self k) ⟨hit, o, got, yes⟩
          simp [attempt, got, decideJob, denied]
      · simp [attempt, hit]
    rw [skip] at unchanged
    exact Preserves.live unchanged prev

/-- The first simultaneous contact and acceptable observation commits a
decision. The authority still holds the exact allocation after the commit. -/
public theorem Polls.decision {ctx : Context R}
    (steps : Polls accept c run reached report intervening)
    (live : Live ctx c.call 0 (run 0))
    (joint : ∃ t, reached t = true ∧ ∃ o, report t c = some o ∧ accept c.work o = true) :
    ∃ t o, reached t = true ∧ report t c = some o ∧ accept c.work o = true ∧
      Live ctx c.call 0 (run t) ∧
      attempt accept c (run t) (reached t) (report t) = some (.committed, run (t+1)) ∧
      (run (t+1)).completion.authority c.key = .terminal 0 o ∧
      (run (t+1)).reservation = (run t).reservation := by
  classical
  let t := Nat.find joint
  have current := steps.live_until live t (fun _ lt => Nat.find_min joint lt)
  obtain ⟨hit, o, got, ok⟩ := Nat.find_spec joint
  have dispatch : (run t).completion.pendingDispatch c.key =
      some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩ := current.2.1
  have applied := steps t dispatch
  have poll : attempt accept c (run t) (reached t) (report t) = decideJob accept (run t) c o := by
    simp [attempt, t, hit, got]
  rw [poll] at applied
  cases answer : decideJob accept (run t) c o with
  | none => simp [decideJob, ok, dispatch] at answer
  | some result =>
    obtain ⟨status, next⟩ := result
    rw [answer] at applied
    change run (t+1) = next at applied
    subst next
    obtain ⟨_, _, rfl, held, terminal⟩ := decision_safe answer
    exact ⟨t, o, hit, got, ok, current, poll.trans answer, terminal, held⟩

/-- Continuing service is required only for a dispatch that stays current.
An exact report identifies the worker. The policy judges the outcome for
the work and may accept a terminal failure. -/
@[expose] public def Continuing (accept : Work → Outcome → Bool) (c : Candidate)
    (run : ωSequence (Scope R)) (reached : ωSequence Bool)
    (report : ωSequence (Candidate → Option Outcome)) : Prop :=
  (∀ t, (run t).completion.pendingDispatch c.key =
    some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩) →
    (∃ᶠ t in atTop, reached t = true) ∧
    (∀ᶠ t in atTop, ∃ o, report t c = some o ∧ accept c.work o = true)

/-- Continue the recovered operation at its actual final authority. A
perpetually current dispatch would receive arbitrarily late polls and
eventually have acceptable evidence on every turn. No contact is required
after a decision. No deadline, physical launch or drain follows. -/
public theorem Retry.decision {s : Snapshot} {p : Snapshot.Plan} {x : Snapshot.Selection}
    {events : ωSequence Batch} {resume service response : Nat}
    (retry : Retry s p x c states contacts resume service response)
    (planned : s.plan = .ok p) (chosen : x ∈ p.selected)
    (track : Tracked states contacts events c (resume + service + response))
    (handoff : run 0 = (states (resume + service + response + 1)).authority)
    (steps : Polls accept c run reached report intervening)
    (continuing : Continuing accept c run reached report) :
    (states (resume + service + response + 1)).caller = .settled c.call (.granted 0) ∧
    ∃ first, first ≤ resume + service ∧ Admitted (states first).authority c ∧
      Live (states first).authority.reservation.context c.call 0 (run 0) ∧
      ∃ t o, reached t = true ∧ report t c = some o ∧ accept c.work o = true ∧
        Live (states first).authority.reservation.context c.call 0 (run t) ∧
        attempt accept c (run t) (reached t) (report t) = some (.committed, run (t+1)) ∧
        (run (t+1)).completion.authority c.key = .terminal 0 o ∧
        (run (t+1)).reservation = (run t).reservation := by
  obtain ⟨known, first, early, _, admitted, held⟩ := retry.live planned chosen track
  have live : Live (states first).authority.reservation.context c.call 0 (run 0) := by
    rw [handoff]
    exact held _ (by omega) le_rfl
  refine ⟨known, first, early, admitted, live, steps.decision live ?_⟩
  by_contra absent
  obtain ⟨fair, evidence⟩ := continuing fun t =>
    (steps.live_until live t (fun k _ found => absent ⟨k, found⟩)).2.1
  exact absent (fair.and_eventually evidence).exists

/-- Recurring reports can miss every contact. The same live assignment
remains pending forever even though the policy accepts the reported outcome
and the authority services infinitely many polls. -/
public theorem missed_report {scope : Scope R} {ctx : Context R}
    (live : Live ctx c.call 0 scope) (o : Outcome) (ok : accept c.work o = true) :
    ∃ (run : ωSequence (Scope R)) (reached : ωSequence Bool)
        (report : ωSequence (Candidate → Option Outcome)),
      Polls accept c run reached report ⟨fun _ => []⟩ ∧
      (∃ᶠ t in atTop, reached t = true) ∧
      (∃ᶠ t in atTop, report t c = some o ∧ accept c.work o = true) ∧
      ∀ t, Live ctx c.call 0 (run t) ∧
        attempt accept c (run t) (reached t) (report t) = none := by
  let run : ωSequence (Scope R) := ⟨fun _ => scope⟩
  let reached : ωSequence Bool := ⟨fun t => decide (t % 2 = 0)⟩
  let report : ωSequence (Candidate → Option Outcome) :=
    ⟨fun t target => if t % 2 = 1 ∧ target = c then some o else none⟩
  have skip : ∀ t, attempt accept c (run t) (reached t) (report t) = none := by
    intro t
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [attempt, reached, report, h]
  refine ⟨run, reached, report, ?_, ?_, ?_, fun t => ⟨live, skip t⟩⟩
  · intro t _
    rw [skip]
    exact ⟨by simp, rfl⟩
  · apply frequently_atTop.mpr
    intro n
    exact ⟨2*n, by omega, by simp [reached]⟩
  · apply frequently_atTop.mpr
    intro n
    exact ⟨2*n+1, by omega, by simp [report], ok⟩

omit [Fintype R] in
/-- The watched live grant identifies the original request, including
the comparison it made, and the exact current dispatch. -/
public theorem live_binding {ctx : Context R} {s : Scope R} (live : Live ctx c.call 0 s) :
    s.completion.records (c.key, c.operation) = some ⟨c.call.request, .granted 0⟩ ∧
    s.completion.pendingDispatch c.key =
      some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩ :=
  ⟨live.1, live.2.1⟩

end Hydra.CausalAdmission
