module

public import Cslib.Foundations.Data.OmegaSequence.Temporal
public import HydraAuthorityLaws.Execution.SchedulerProgress
import Mathlib.Order.Filter.AtTopBot.Basic
import all HydraAuthority.GrantProposal
import all HydraAuthorityLaws.Execution.SchedulerProgress

/-!
# Service before discovery finishes

Focus on a single candidate for a fresh operation. A visit means the scheduler
considers this candidate. The policy may still defer it. Enabledness records
the evidence and permissions required to prepare the candidate, independently
of producer completion. The grant authority checks readiness at submission.

A scheduler offering this service must justify its observations and visits for
each promised candidate. Arbitrary competing policies, finite executions and
worker start after admission require separate arguments.
-/

namespace Hydra.PrefixService

open Cslib Filter

/-- Observations at the start of a scheduler tick for the watched candidate. -/
public structure Observation where
  /-- The observed evidence and permissions suffice to prepare this candidate. -/
  enabled : Bool
  /-- The scheduler considers this candidate at the current tick. -/
  visited : Bool
  /-- The evaluator has finished discovery for the watched invocation. -/
  finished : Bool

/-- Equal observations through the visit must yield the same decision, even
on two streams whose future observations differ. -/
public structure Policy where
  /-- The policy requests preparation at this tick, subject to an enabled visit. -/
  choose : ωSequence Observation → Nat → Bool
  /-- Observations through this tick determine the decision independently of later events. -/
  causal : ∀ left right tick, (∀ i ≤ tick, left i = right i) →
    choose left tick = choose right tick

/-- Prompt service chooses the candidate on every enabled visit. This is
a policy commitment beyond causality. -/
public def Policy.Prompt (policy : Policy) : Prop :=
  ∀ observations tick, (observations tick).enabled = true → (observations tick).visited = true →
    policy.choose observations tick = true

public def eager : Policy :=
  ⟨fun observations tick => (observations tick).enabled,
    fun _ _ tick same => congrArg Observation.enabled (same tick le_rfl)⟩

public theorem eager_prompt : eager.Prompt :=
  fun _ _ enabled _ => enabled

public def waitForSeal : Policy :=
  ⟨fun observations tick => (observations tick).finished,
    fun _ _ tick same => congrArg Observation.finished (same tick le_rfl)⟩

section

variable {Operation Claimant Descriptor : Type*}
  [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]

local notation "Caller" => GrantProposal.State Operation Claimant Descriptor
local notation "Call" => GrantProposal.Call Operation Claimant Descriptor

/-- Only the transition from an idle caller is specified here. Later steps
can submit and recover this operation under the grant protocol. -/
public def PreparesBy (policy : Policy) (observations : ωSequence Observation)
    (caller : Nat → Caller) (call : Call) : Prop :=
  ∀ tick, caller tick = .unprepared → caller (tick + 1) =
    if (observations tick).enabled && (observations tick).visited && policy.choose observations tick
    then (GrantProposal.State.unprepared).advance (.prepare call)
    else .unprepared

/-- Visits need only recur. Enabledness must persist from an enabled idle
tick until a visit. The result identifies the actual visit and the exact
pending submission on the next tick. No finish event is required. -/
public theorem eventually_pending {policy : Policy} (prompt : policy.Prompt)
    {observations : ωSequence Observation} {caller : Nat → Caller} {call : Call}
    (steps : PreparesBy policy observations caller call)
    (stable : ∀ tick, caller tick = .unprepared → (observations tick).enabled = true →
      (observations tick).visited ≠ true → (observations (tick + 1)).enabled = true)
    (fair : ∃ᶠ tick in atTop, (observations tick).visited = true)
    (start : Nat) (idle : caller start = .unprepared)
    (enabled : (observations start).enabled = true) :
    ∃ tick ≥ start, caller tick = .unprepared ∧ (observations tick).enabled = true ∧
      (observations tick).visited = true ∧ caller (tick + 1) = .pending call := by
  let ticks : ωSequence Nat := ⟨id⟩
  let waiting := {t | caller t = .unprepared ∧ (observations t).enabled = true}
  let visits := {t | (observations t).visited = true}
  have persists : ticks.Step (waiting ∩ visitsᶜ) waiting := by
    rintro tick ⟨⟨unprepared, ready⟩, skipped⟩
    have missed : (observations tick).visited ≠ true := skipped
    exact ⟨(steps tick unprepared).trans (by simp [missed]), stable tick unprepared ready missed⟩
  obtain ⟨tick, later, ⟨unprepared, ready⟩, visit⟩ :=
    ωSequence.until_frequently_leadsTo_and persists fair start ⟨idle, enabled⟩
  have selected := prompt observations tick ready visit
  refine ⟨tick, later, unprepared, ready, visit, (steps tick unprepared).trans ?_⟩
  change (observations tick).enabled = true at ready
  change (observations tick).visited = true at visit
  simp [ready, visit, selected, GrantProposal.State.advance]

/-- The producer stalls after enabling the candidate. Even a visit every
tick allows a causal policy to leave the caller permanently idle. -/
public theorem seal_wait_starves (call : Call) :
    ∃ (observations : ωSequence Observation) (caller : Nat → Caller),
      PreparesBy waitForSeal observations caller call ∧
      (∀ tick, (observations tick).enabled = true ∧ (observations tick).visited = true ∧
        (observations tick).finished = false) ∧
      (∀ tick, caller tick = .unprepared) ∧ ¬ ∃ tick, caller tick = .pending call := by
  refine ⟨⟨fun _ => ⟨true, true, false⟩⟩, fun _ => .unprepared,
    fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, ?_⟩
  simp

end

open SchedulerProgress

section

variable {Allocation Context Operation Claimant Claim Work Resource Quantity : Type*}
  [DecidableEq Allocation] [DecidableEq Operation] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Work]
  [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]

local notation "S" => State Allocation Context Operation Claimant Claim Work
local notation "Call" => GrantProposal.Call Operation Claimant
  (ReservedGrant.Placement Allocation Claim Work)

/-- After the preparation visit, the exact call has a fresh key, retries
follow the focused protocol and the still unrecorded call remains ready
through a serviced contact. A later observed contact suffices for replay. -/
public def RetryWindow (limit : Context → Resource → Quantity)
    (charge : Context → Allocation → Resource → Quantity)
    (authorize eligible :
      Reservation.State Allocation Context → Reservation.Proposal Allocation (Completion.Key × Claimant × Claim) → Prop)
    [DecidableRel authorize] [DecidableRel eligible]
    (states : ωSequence S) (contacts : ωSequence Contact) (call : Call) : Prop :=
  (states 0).record call = none ∧
    Follows limit charge authorize eligible states contacts call ∧
    ∃ service response, service < response ∧ contacts service ≠ .unavailable ∧
      contacts response = .observed ∧
      ∀ tick ≤ service, (states tick).record call = none →
        Ready limit charge authorize eligible (states tick) call

/-- From an enabled idle caller to recovery of the granted receipt.
The grant protocol starts only on the suffix after preparation. The
conclusion does not assert that a worker has started the assignment. -/
public theorem eventually_settled (limit : Context → Resource → Quantity)
    (charge : Context → Allocation → Resource → Quantity)
    (authorize eligible :
      Reservation.State Allocation Context → Reservation.Proposal Allocation (Completion.Key × Claimant × Claim) → Prop)
    [DecidableRel authorize] [DecidableRel eligible]
    {policy : Policy} (prompt : policy.Prompt)
    {observations : ωSequence Observation} {states : ωSequence S}
    {contacts : ωSequence Contact} {call : Call}
    (steps : PreparesBy policy observations (fun t => (states t).caller) call)
    (stable : ∀ tick, (states tick).caller = .unprepared → (observations tick).enabled = true →
      (observations tick).visited ≠ true → (observations (tick + 1)).enabled = true)
    (fair : ∃ᶠ tick in atTop, (observations tick).visited = true)
    (retry : ∀ tick, (states tick).caller = .unprepared → (states (tick + 1)).caller = .pending call →
      RetryWindow limit charge authorize eligible (states.drop (tick + 1)) (contacts.drop (tick + 1)) call)
    (start : Nat) (idle : (states start).caller = .unprepared)
    (enabled : (observations start).enabled = true) :
    ∃ visit ≥ start, (observations visit).visited = true ∧
      (states (visit + 1)).caller = .pending call ∧
      ∃ assignment tick, visit + 1 < tick ∧
        (states tick).caller = .settled call (.granted assignment) ∧
        (states tick).record call = some ⟨call.request, .granted assignment⟩ := by
  obtain ⟨visit, later, unprepared, _, visited, pending⟩ :=
    eventually_pending prompt steps stable fair start idle enabled
  obtain ⟨fresh, follows, service, response, afterService, served, observed, holds⟩ :=
    retry visit unprepared pending
  have initial : (states.drop (visit + 1) 0).caller = .pending call := by
    rw [ωSequence.get_drop, Nat.add_zero]
    exact pending
  obtain ⟨assignment, tick, _, _, settled, record⟩ :=
    settles_within limit charge authorize eligible _ _ call follows 0 service response initial fresh
      (fun i _ upper => holds i (by omega)) ⟨service, by omega, by omega, served⟩
      ⟨response, by omega, by omega, observed⟩
  rw [ωSequence.get_drop] at settled record
  refine ⟨visit, later, visited, pending, assignment, visit + 1 + tick, ?_, settled, record⟩
  by_contra! early
  obtain rfl : tick = 0 := by omega
  rw [Nat.add_zero, pending] at settled
  contradiction

end

open Completion

/-- The evaluator remains open while a single allocation is requested.
Preparation, a lost reply and an observed replay all fit in this run. -/
public theorem eager_recovers_while_open :
    let call : GrantProposal.Call Unit Unit (ReservedGrant.Placement Unit Unit Unit) :=
      ⟨⟨0, 0⟩, (), ⟨(), none, ⟨(), [()], ()⟩⟩⟩
    let limit (_ _ : Unit) : Nat := 1
    let charge (_ _ _ : Unit) : Nat := 1
    let allow (_ : Reservation.State Unit Unit)
        (_ : Reservation.Proposal Unit (Key × Unit × Unit)) := True
    let observations : ωSequence Observation := ⟨fun _ => ⟨true, true, false⟩⟩
    ∃ (states : ωSequence (State Unit Unit Unit Unit Unit Unit)) (contacts : ωSequence Contact),
      PreparesBy eager observations (fun t => (states t).caller) call ∧
      (states 0).caller = .unprepared ∧ (states 1).caller = .pending call ∧
      contacts 1 = .lost ∧ (states 2).caller = .pending call ∧ contacts 2 = .observed ∧
      RetryWindow limit charge allow allow (states.drop 1) (contacts.drop 1) call ∧
      ∃ assignment tick, 1 < tick ∧
        (states tick).caller = .settled call (.granted assignment) ∧
        (states tick).record call = some ⟨call.request, .granted assignment⟩ := by
  intro call limit charge allow observations
  let pending : State Unit Unit Unit Unit Unit Unit :=
    ⟨⟨⟨∅, ()⟩, GrantRecovery.State.empty.reserve call.key⟩, .pending call⟩
  let lost := cycle limit charge allow allow pending .lost
  let heard := cycle limit charge allow allow lost .observed
  let states : ωSequence (State Unit Unit Unit Unit Unit Unit) := ⟨fun
    | 0 => { pending with caller := .unprepared }
    | 1 => pending
    | 2 => lost
    | _ + 3 => heard⟩
  let contacts : ωSequence Contact := ⟨fun
    | 1 => .lost
    | 2 => .observed
    | _ => .unavailable⟩
  have ready : Ready limit charge allow allow pending call := by
    constructor
    · exact (pending.authority.reservation.reserve_succeeds_iff limit charge allow allow _).mp rfl
    · exact ⟨0, rfl⟩
  obtain ⟨assignment, accepted⟩ := ready_cycle_accepts limit charge allow allow pending
    call .lost (by decide) rfl rfl ready
  have delivered : heard.caller = .settled call (.granted assignment) :=
    observed_cycle_settles limit charge allow allow lost call assignment accepted
  have window : RetryWindow limit charge allow allow (states.drop 1) (contacts.drop 1) call := by
    refine ⟨rfl, ?_, 0, 1, by decide, ?_, rfl, ?_⟩
    · intro tick
      match tick with
      | 0 | 1 | _ + 2 => exact ⟨rfl, rfl⟩
    · exact show Contact.lost ≠ .unavailable by decide
    · intro tick le _
      obtain rfl : tick = 0 := by omega
      exact ready
  have onlyIdle : ∀ tick, (states tick).caller = .unprepared → tick = 0 := by
    intro tick idle
    rcases tick with _ | _ | _ | tick
    · rfl
    · contradiction
    · contradiction
    · change heard.caller = .unprepared at idle
      rw [delivered] at idle
      contradiction
  have steps : PreparesBy eager observations (fun t => (states t).caller) call := by
    intro tick idle
    rw [onlyIdle tick idle]
    rfl
  obtain ⟨visit, _, _, _, result, tick, later, settled, record⟩ :=
    eventually_settled limit charge allow allow eager_prompt (contacts := contacts) steps
      (fun _ _ _ _ => rfl) (frequently_atTop.mpr fun t => ⟨t, le_rfl, rfl⟩)
      (fun t idle _ => by rw [onlyIdle t idle]; exact window) 0 rfl rfl
  exact ⟨states, contacts, steps, rfl, rfl, rfl, rfl, rfl, window, result, tick, by omega, settled, record⟩

end Hydra.PrefixService
