module

public import HydraPlacementLaws.Admission
public import Mathlib.Order.Filter.Finite
import all HydraEvaluationLaws.Execution.CausalAdmission
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraAuthorityLaws.Execution.SchedulerProgress
import all HydraAuthority.GrantProposal
import all HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion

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

private theorem live_interval {first last : Nat} {events : ωSequence Batch}
    (steps : Reconciles states contacts c 0 last)
    (track : Tracked states contacts events c last)
    (bound : first ≤ last) (sent : contacts first ≠ .unavailable)
    (waiting : (states first).caller = .pending c.call)
    (admitted : Admitted (states first).authority c) :
    ∀ k, first < k → k ≤ last+1 →
      Live (states first).authority.reservation.context c.call 0 (states k).authority := by
  have accepted := (commit steps (Nat.zero_le first) bound sent waiting admitted).1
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
    have kept := track first bound (by rw [← (steps first (Nat.zero_le _) bound).1, accepted.1]; simp)
    exact ⟨accepted, kept.live (called.symm ▸ admitted.2.1)⟩
  | succ k _ ih =>
    intro upper
    obtain ⟨prior, live⟩ := ih (by omega)
    have next := cycle_preserves_acceptance Context.limit Context.charge authorize eligible
      (states k) c.call 0 (contacts k) prior
    have within : k ≤ last := by omega
    have kept := track k within (by rw [next.1]; simp)
    refine ⟨?_, kept.live (replay_live _ prior live)⟩
    obtain ⟨record, caller⟩ := steps k (Nat.zero_le _) within
    unfold Accepted at next ⊢
    rwa [record, caller]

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
  exact ⟨known, first, hi, sent, admitted, live_interval retry.steps track bound sent waiting admitted⟩

/-- First occurrence at or after a cut, in the clock of the given trace. -/
@[expose] public def FirstSince (cut : Nat) (p : Nat → Prop) (t : Nat) : Prop :=
  cut ≤ t ∧ p t ∧ ∀ u, cut ≤ u → u < t → ¬p u

private theorem firstSince_exists {cut : Nat} {p : Nat → Prop}
    (hit : ∃ t, cut ≤ t ∧ p t) : ∃ t, FirstSince cut p t := by
  classical
  obtain ⟨lo, yes⟩ := Nat.find_spec hit
  exact ⟨Nat.find hit, lo, yes, fun u ge lt ok => Nat.find_min hit lt ⟨ge, ok⟩⟩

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

/-- Polling on one serialized authority. A proposal for a live dispatch
applies the actual guarded transition. Otherwise its receipt, pending
dispatch, charge context and allocations survive to the next cut.
This comparison alone cannot exclude release and reuse between cuts. -/
@[expose] public def FramedPolls (accept : Work → Outcome → Bool) (c : Candidate)
    (run : ωSequence (Scope R)) (reached : ωSequence Bool)
    (report : ωSequence (Candidate → Option Outcome)) : Prop :=
  ∀ t ctx, Live ctx c.call 0 (run t) →
    match attempt accept c (run t) (reached t) (report t) with
    | some (_, next) => run (t+1) = next
    | none => Live ctx c.call 0 (run (t+1))

/-- Complete batches of independent grants and releases supply the frame. -/
private theorem Polls.framed (steps : Polls accept c run reached report intervening) :
    FramedPolls accept c run reached report := by
  intro t ctx live
  have h := steps t live.2.1
  generalize attempt accept c (run t) (reached t) (report t) = result at h ⊢
  cases result with
  | none => exact Preserves.live h live
  | some pair => cases pair; exact h

omit [Fintype R] in
private theorem FramedPolls.live_until {ctx : Context R}
    (steps : FramedPolls accept c run reached report)
    (live : Live ctx c.call 0 (run 0)) (t : Nat)
    (missed : ∀ k, k < t → ¬ (reached k = true ∧ ∃ o, report k c = some o ∧ accept c.work o = true)) :
    Live ctx c.call 0 (run t) := by
  induction t with
  | zero => exact live
  | succ k ih =>
    have unchanged := steps k ctx (ih fun u lt => missed u (by omega))
    have skip : attempt accept c (run k) (reached k) (report k) = none := by
      by_cases hit : reached k = true
      · cases got : report k c with
        | none => simp [attempt, got]
        | some o => simp [attempt, got, decideJob, show accept c.work o ≠ true from fun yes => missed k (Nat.lt_succ_self k) ⟨hit, o, got, yes⟩]
      · simp [attempt, hit]
    rwa [skip] at unchanged

omit [Fintype R] in
/-- The first simultaneous contact and acceptable observation commits a
decision. The authority still holds the exact allocation after the commit. -/
public theorem FramedPolls.decision {ctx : Context R}
    (steps : FramedPolls accept c run reached report)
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
  have applied := steps t ctx current
  have poll : attempt accept c (run t) (reached t) (report t) = decideJob accept (run t) c o := by simp [attempt, t, hit, got]
  rw [poll] at applied
  have dispatch : (run t).completion.pendingDispatch c.key =
      some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩ := current.2.1
  cases answer : decideJob accept (run t) c o with
  | none => simp [decideJob, ok, dispatch] at answer
  | some result =>
    obtain ⟨status, next⟩ := result
    rw [answer] at applied; change run (t+1) = next at applied; subst next
    obtain ⟨_, _, rfl, held, terminal⟩ := decision_safe answer
    exact ⟨t, o, hit, got, ok, current, poll.trans answer, terminal, held⟩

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
      (run (t+1)).reservation = (run t).reservation :=
  steps.framed.decision live joint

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

omit [Fintype R] in
/-- Without a joint observation the dispatch would stay pending, so
continuing service would eventually supply such an observation. -/
public theorem FramedPolls.joint {ctx : Context R}
    (steps : FramedPolls accept c run reached report)
    (live : Live ctx c.call 0 (run 0))
    (continuing : Continuing accept c run reached report) :
    ∃ t, reached t = true ∧ ∃ o, report t c = some o ∧ accept c.work o = true := by
  by_contra absent
  obtain ⟨fair, evidence⟩ := continuing fun t =>
    (steps.live_until live t (fun k _ found => absent ⟨k, found⟩)).2.1
  exact absent (fair.and_eventually evidence).exists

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
  exact ⟨known, first, early, admitted, live,
    steps.decision live (steps.framed.joint live continuing)⟩

omit [Fintype R] in
/-- The watched live grant identifies the original request, including
the comparison it made, and the exact current dispatch. -/
public theorem live_binding {ctx : Context R} {s : Scope R} (live : Live ctx c.call 0 s) :
    s.completion.records (c.key, c.operation) = some ⟨c.call.request, .granted 0⟩ ∧
    s.completion.pendingDispatch c.key =
      some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩ :=
  ⟨live.1, live.2.1⟩

/-- A finite retry prefix either leaves the exact call pending without
any observed grant, or supplies a serviced grant and a subsequent or
simultaneous observation. In the latter case every intervening cut still
holds the charge and the pending dispatch. No later cycle is needed. -/
public theorem Reconciles.pending_or_granted {events : ωSequence Batch} {last : Nat}
    (steps : Reconciles states contacts c 0 last)
    (pending : (states 0).caller = .pending c.call)
    (fresh : (states 0).record c.call = none)
    (tracked : Tracked states contacts events c last)
    (current : ∀ t ≤ last, Opportunity (states t).authority c (contacts t) →
      (states t).record c.call = none → (states t).authority.completion.authority c.key = .pending none) :
    ((states (last+1)).caller = .pending c.call ∧
      ∀ g u, g ≤ u → u ≤ last → Opportunity (states g).authority c (contacts g) →
        contacts u ≠ .observed) ∨
    ∃ g v, FirstSince 0 (fun t => Opportunity (states t).authority c (contacts t)) g ∧
      FirstSince g (fun t => contacts t = .observed) v ∧ v ≤ last ∧
      Admitted (states g).authority c ∧
      (states (last+1)).caller = .settled c.call (.granted 0) ∧
      ∀ k, g < k → k ≤ last+1 →
        Live (states g).authority.reservation.context c.call 0 (states k).authority := by
  by_cases hit : ∃ g, 0 ≤ g ∧ g ≤ last ∧ Opportunity (states g).authority c (contacts g)
  · obtain ⟨g, lo, hi, joint, first, granted, accepted, heard⟩ :=
      (⟨fresh, steps, hit, fun t _ => current t⟩ : Window states contacts c 0 last).outcome pending
    by_cases settled : (states (last+1)).caller = .settled c.call (.granted 0)
    · obtain ⟨v, after, le, seen⟩ := heard.mp settled
      obtain ⟨u, firstSeen⟩ := firstSince_exists (p := fun t => contacts t = .observed) ⟨v, after, seen⟩
      have early : u ≤ v := le_of_not_gt fun later => firstSeen.2.2 v after later seen
      exact .inr ⟨g, u, ⟨lo, joint, first⟩, firstSeen, early.trans le, granted, settled,
        live_interval steps tracked hi joint.1 (wait_until steps pending fresh lo hi first).1 granted⟩
    · exact .inl ⟨accepted.2.resolve_right settled, fun t u before le ok seen =>
        settled (heard.mpr ⟨u, (le_of_not_gt fun lt => first t (Nat.zero_le _) lt ok).trans before, le, seen⟩)⟩
  · refine .inl ⟨?_, fun g _ before le ok => (hit ⟨g, Nat.zero_le _, before.trans le, ok⟩).elim⟩
    obtain ⟨waiting, absent⟩ := wait_until steps pending fresh (Nat.zero_le last) le_rfl (fun t lo lt yes => hit ⟨t, lo, lt.le, yes⟩)
    rw [(steps last (Nat.zero_le _) le_rfl).2]
    by_cases reached : contacts last = .unavailable
    · rwa [reached]
    have refused := (states last).authority.reservation_refusal_unchanged Context.limit Context.charge authorize eligible
      c.key c.operation c.call.request absent (Bool.eq_false_iff.mpr fun fits => hit ⟨last, Nat.zero_le _, le_rfl, reached, fits⟩)
    cases kind : contacts last <;> simp_all [cycle, GrantProposal.State.retry, GrantProposal.State.advance, Candidate.call]

/-- Retry history and conditional service of one exact prepared operation.
An opportunity includes actual authorization and capacity at contact.
No retry tick after the first observed grant is constrained. -/
public structure RecurringRetry (states : ωSequence (Focus R)) (contacts : ωSequence Contact)
    (events : ωSequence Batch) (c : Candidate) : Prop where
  /-- Retry time starts with preparation of this call. -/
  pending : (states 0).caller = .pending c.call
  /-- There is no prior comparison. -/
  fresh : (states 0).record c.call = none
  /-- Keep the projection, independent intervening events and the initial
  comparison through the first observation at or after an opportunity. -/
  history : ∀ last, (∀ g u, g ≤ u → u < last →
    Opportunity (states g).authority c (contacts g) → contacts u ≠ .observed) →
    Reconciles states contacts c 0 last ∧ Tracked states contacts events c last ∧
    ∀ t ≤ last, Opportunity (states t).authority c (contacts t) →
      (states t).record c.call = none → (states t).authority.completion.authority c.key = .pending none
  /-- If no comparison ever arrives, serviced opportunities recur. -/
  service : (∀ t, (states t).caller = .pending c.call ∧ (states t).record c.call = none) →
    ∃ᶠ t in atTop, Opportunity (states t).authority c (contacts t)
  /-- A recorded but unheard grant cannot be cut off from observations forever. -/
  observe : (∀ᶠ t in atTop, (states t).caller = .pending c.call ∧
    (states t).record c.call = some ⟨c.call.request, .granted 0⟩) →
    ∃ᶠ t in atTop, contacts t = .observed

/-- The first joint opportunity grants the call. The first observation
from then on settles it, even after earlier observed refusals or lost
replies. The reservation and dispatch survive through that state. -/
public theorem RecurringRetry.settles {events : ωSequence Batch}
    (retry : RecurringRetry states contacts events c) :
    ∃ g v, FirstSince 0 (fun t => Opportunity (states t).authority c (contacts t)) g ∧
      FirstSince g (fun t => contacts t = .observed) v ∧
      Admitted (states g).authority c ∧
      (states (v+1)).caller = .settled c.call (.granted 0) ∧
      ∀ k, g < k → k ≤ v+1 →
        Live (states g).authority.reservation.context c.call 0 (states k).authority := by
  have hit : ∃ t, 0 ≤ t ∧ Opportunity (states t).authority c (contacts t) := by
    by_contra missing
    exact missing ⟨_, Nat.zero_le _, (retry.service fun t => wait_until
      (retry.history t fun g _ _ _ yes => (missing ⟨g, Nat.zero_le _, yes⟩).elim).1
      retry.pending retry.fresh (Nat.zero_le t) le_rfl fun g lo _ yes => missing ⟨g, lo, yes⟩).exists.choose_spec⟩
  obtain ⟨g, first⟩ := firstSince_exists hit
  have through (last : Nat) (lo : g ≤ last) (notYet : ∀ t, g ≤ t → t < last → contacts t ≠ .observed) :
      Reconciles states contacts c 0 last ∧ Tracked states contacts events c last ∧
      Admitted (states g).authority c ∧ Accepted (states (last+1)) c.call 0 ∧
      ((states (last+1)).caller = .settled c.call (.granted 0) ↔ ∃ t, g ≤ t ∧ t ≤ last ∧ contacts t = .observed) := by
    obtain ⟨steps, track, current⟩ := retry.history last fun i j le lt yes =>
      notYet j (by by_contra! early; exact first.2.2 i (Nat.zero_le _) (by omega) yes) lt
    obtain ⟨t, low, _, ok, earlier, admitted, retained⟩ :=
      (⟨retry.fresh, steps, ⟨g, first.1, lo, first.2.1⟩, fun t _ => current t⟩ : Window states contacts c 0 last).outcome retry.pending
    obtain rfl : t = g := le_antisymm (le_of_not_gt fun lt => earlier g first.1 lt first.2.1) (le_of_not_gt fun lt => first.2.2 t low lt ok)
    exact ⟨steps, track, admitted, retained⟩
  have heard : ∃ v, g ≤ v ∧ contacts v = .observed := by
    by_contra missing
    refine missing (frequently_atTop.mp (retry.observe (eventually_atTop.mpr ⟨g+1, ?_⟩)) g)
    rintro (_ | t) later
    · omega
    obtain ⟨_, _, _, accepted, knows⟩ := through t (by omega) fun u lo _ yes => missing ⟨u, lo, yes⟩
    exact ⟨accepted.2.resolve_right fun h => missing (knows.mp h |>.imp fun _ h => ⟨h.1, h.2.2⟩), accepted.1⟩
  obtain ⟨v, seen⟩ := firstSince_exists heard
  obtain ⟨steps, track, admitted, _, knows⟩ := through v seen.1 seen.2.2
  exact ⟨g, v, first, seen, admitted, knows.mpr ⟨v, seen.1, le_rfl, seen.2.1⟩,
    live_interval steps track seen.1 first.2.1.1 (wait_until steps retry.pending retry.fresh first.1 seen.1 first.2.2).1 admitted⟩

/-- Every member of a fixed finite roster eventually has a past commit.
The cut need not be a simultaneous observation of the terminal entries.
No agreement on service turns or bound on the waiting time is required. -/
public theorem FramedPolls.finite_decisions {R : Type} {run : ωSequence (Scope R)}
    {report : ωSequence (Candidate → Option Outcome)} {accept : Work → Outcome → Bool}
    {ctx : Context R} {roster : Set Candidate} (finite : roster.Finite)
    (calls : Candidate → ωSequence Bool)
    (initial : ∀ c ∈ roster, Live ctx c.call 0 (run 0))
    (steps : ∀ c ∈ roster, FramedPolls accept c run (calls c) report)
    (fair : ∀ c ∈ roster, Continuing accept c run (calls c) report) :
    ∀ᶠ n in atTop, ∀ c ∈ roster, ∃ t < n, ∃ o,
      calls c t = true ∧ report t c = some o ∧ accept c.work o = true ∧
      Live ctx c.call 0 (run t) ∧
      attempt accept c (run t) (calls c t) (report t) = some (.committed, run (t+1)) ∧
      (run (t+1)).completion.authority c.key = .terminal 0 o ∧
      (run (t+1)).reservation = (run t).reservation := by
  apply (eventually_all_finite finite).mpr
  intro c member
  obtain ⟨t, o, committed⟩ := (steps c member).decision (initial c member)
    ((steps c member).joint (initial c member) (fair c member))
  exact (eventually_gt_atTop t).mono fun _ lt => ⟨t, lt, o, committed⟩

end Hydra.CausalAdmission
