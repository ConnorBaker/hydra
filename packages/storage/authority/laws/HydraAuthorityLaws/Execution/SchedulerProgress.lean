module

public import Cslib.Foundations.Data.OmegaSequence.Temporal
public import HydraAuthority.GrantProposal
import Mathlib.Order.Filter.AtTopBot.Basic
import all HydraCompletionApi.Capacity
import all HydraAuthority.GrantProposal
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.ReservedGrant

/-! Progress of one exact prepared grant and service before discovery finishes.
Poll and transport assumptions describe which retries reach the authority and
which answers reach the caller. Feasibility is checked at the effect, and the
exact receipt remains readable after the placement or current assignment changes.
A scheduler offering prefix service must justify its observations and visits for
each promised candidate. Carrying out dispatched work, arbitrary competing
policies, and finite executions require separate arguments. -/

namespace Hydra.SchedulerProgress

open Hydra.Completion

/-- An opportunity to contact the authority in one reconciliation cycle.
An exact retained receipt lookup counts as an observed contact. -/
public inductive Contact where
  /-- No submission reached the authority and no matching receipt was observed.
  An empty lookup followed by policy deferral has this classification. -/
  | unavailable
  /-- The authority handled the submission, but its response was lost. -/
  | lost
  /-- The caller received the result of the exact submission or read its
  matching retained receipt. -/
  | observed
  deriving DecidableEq

/-- Authority and caller observations for one watched grant operation. -/
public structure State (Allocation Context Operation Claimant Claim Work : Type*) where
  /-- The current authoritative reservation and grant state. -/
  authority : ReservedGrant.State Allocation Context Operation Claimant Claim Work
  /-- The caller's recoverable prepared submission and receipt. -/
  caller : GrantProposal.State Operation Claimant (ReservedGrant.Placement Allocation Claim Work)

section
variable {Allocation Context Operation Claimant Claim Work Resource Quantity : Type*}
local notation "S" => State Allocation Context Operation Claimant Claim Work
local notation "Call" => GrantProposal.Call Operation Claimant (ReservedGrant.Placement Allocation Claim Work)

/-- The historical record for the exact request generation and operation key. -/
public def State.record (state : S) (call : Call) :
    Option (GrantRecovery.Record Claimant (ReservedGrant.Placement Allocation Claim Work)) :=
  state.authority.completion.records (call.key, call.operation)

variable [DecidableEq Allocation] [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Claim] [DecidableEq Work]
  [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]
  (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
  (authorize eligible : Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorize] [DecidableRel eligible]

/-- A serviced retry can commit even when the caller receives no response. The
prepared caller advances only on the original recorded result. -/
public def cycle (state : S) (contact : Contact) : S :=
  match contact, state.caller.retry with
  | .unavailable, _ | _, none => state
  | .lost, some call =>
    ⟨(state.authority.reserveGrant limit charge authorize eligible call.key call.operation call.request).2, state.caller.advance (.response call none)⟩
  | .observed, some call =>
    let (result, authority) := state.authority.reserveGrant limit charge authorize eligible call.key call.operation call.request
    ⟨authority, state.caller.advance (.response call (some result))⟩

/-- A fresh operation can proceed when this exact proposal fits and the
expected assignment still matches the pending generation. -/
public def Ready (state : S) (call : Call) : Prop :=
  state.authority.reservation.admissible limit charge authorize eligible (ReservedGrant.State.reservationProposal call.key call.request) ∧
    ∃ assignment, (state.authority.completion.authority.assign call.key call.request.expected).1 = some assignment

/-- A durable successful receipt has the original request. The caller can
still be retrying that exact request when the reply was lost. -/
public def Accepted (state : S) (call : Call) (assignment : Authorized.Assignment) : Prop :=
  state.record call = some ⟨call.request, .granted assignment⟩ ∧
    (state.caller = .pending call ∨ state.caller = .settled call (.granted assignment))

/-- A contact with the authority records the granted receipt when a pending
unrecorded call fits and its assignment comparison succeeds. -/
public theorem ready_cycle_accepts (state : S) (call : Call) (contact : Contact) (reachesAuthority : contact ≠ .unavailable)
    (pending : state.caller = .pending call) (fresh : state.record call = none) (ready : Ready limit charge authorize eligible state call) :
    ∃ assignment, Accepted (cycle limit charge authorize eligible state contact) call assignment := by
  obtain ⟨admissible, assignment, assigned⟩ := ready
  have fits := (state.authority.reservation.reserve_succeeds_iff limit charge authorize eligible _).mpr admissible
  have compared : (state.authority.completion.grant call.key call.operation call.request).1 = .recorded (.granted assignment) := by
    simpa [assigned] using congrArg Prod.fst (state.authority.completion.fresh_grant_refines call.key call.operation call.request fresh)
  have record : (state.authority.completion.grant call.key call.operation call.request).2.records (call.key, call.operation) = some ⟨call.request, .granted assignment⟩ := by
    simpa [assigned] using state.authority.completion.fresh_grant_record call.key call.operation call.request fresh
  have unrecorded : state.authority.completion.records (call.key, call.operation) = none := fresh
  refine ⟨assignment, ?_⟩
  cases contact <;> first | contradiction | simp [cycle, pending, GrantProposal.State.retry, ReservedGrant.State.reserveGrant,
    unrecorded, fits, compared, Accepted, State.record, record, GrantProposal.State.advance]

/-- Once recorded, the receipt survives retries even if capacity and current
assignment have changed. -/
public theorem cycle_preserves_acceptance (state : S) (call : Call) (assignment : Authorized.Assignment) (contact : Contact)
    (accepted : Accepted state call assignment) : Accepted (cycle limit charge authorize eligible state contact) call assignment := by
  obtain ⟨record, pending | settled⟩ := accepted
  · have replay := state.authority.replay limit charge authorize eligible call.key call.operation call.request (.granted assignment) record
    cases contact <;> simpa [cycle, pending, GrantProposal.State.retry, replay, Accepted, State.record,
      GrantProposal.State.advance, GrantProposal.State.recorded_response_settles] using record
  · cases contact <;> simpa [cycle, settled, GrantProposal.State.retry, Accepted] using record

/-- An observed retry delivers the durable receipt of the original grant. -/
public theorem observed_cycle_settles (state : S) (call : Call) (assignment : Authorized.Assignment) (accepted : Accepted state call assignment) :
    (cycle limit charge authorize eligible state .observed).caller = .settled call (.granted assignment) := by
  obtain ⟨record, pending | settled⟩ := accepted
  · have replay := state.authority.replay limit charge authorize eligible call.key call.operation call.request (.granted assignment) record
    simp [cycle, pending, GrantProposal.State.retry, replay, GrantProposal.State.recorded_response_settles]
  · simp [cycle, settled, GrantProposal.State.retry]

/-- An execution follows the focused grant operation. Other effects between
cycles may change capacity, policy and assignment, while preserving this
operation's retained record and the prepared caller state. -/
public def Follows (states : Nat → S) (contacts : Nat → Contact) (call : Call) : Prop :=
  ∀ tick, let after := cycle limit charge authorize eligible (states tick) (contacts tick)
    (states (tick + 1)).record call = after.record call ∧ (states (tick + 1)).caller = after.caller

private theorem accepted_step {states : Nat → S} {contacts : Nat → Contact} {call : Call}
    {limit : Context → Resource → Quantity} {charge : Context → Allocation → Resource → Quantity}
    {authorize eligible : Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop}
    [DecidableRel authorize] [DecidableRel eligible] (follows : Follows limit charge authorize eligible states contacts call)
    {tick : Nat} {assignment : Authorized.Assignment}
    (next : Accepted (cycle limit charge authorize eligible (states tick) (contacts tick)) call assignment) :
    Accepted (states (tick + 1)) call assignment := by
  obtain ⟨record, caller⟩ := follows tick; unfold Accepted at next ⊢; rwa [record, caller]

private theorem accepted_later (states : Nat → S) (contacts : Nat → Contact) (call : Call)
    (follows : Follows limit charge authorize eligible states contacts call)
    (assignment : Authorized.Assignment) {start : Nat} (accepted : Accepted (states start) call assignment) :
    ∀ {later}, start ≤ later → Accepted (states later) call assignment := by
  intro later le; induction later, le using Nat.le_induction with
  | base => exact accepted
  | succ tick _ prev => exact accepted_step follows (cycle_preserves_acceptance limit charge authorize eligible (states tick) call assignment (contacts tick) prev)

private theorem waiting_or_accepted (states : Nat → S) (contacts : Nat → Contact) (call : Call)
    (follows : Follows limit charge authorize eligible states contacts call)
    {start last : Nat} (pending : (states start).caller = .pending call) (fresh : (states start).record call = none)
    (holds : ∀ tick, start ≤ tick → tick ≤ last → (states tick).record call = none → Ready limit charge authorize eligible (states tick) call) :
    ∀ {tick}, start ≤ tick → tick ≤ last + 1 →
      ((states tick).caller = .pending call ∧ (states tick).record call = none) ∨ ∃ assignment, Accepted (states tick) call assignment := by
  intro tick le; induction tick, le using Nat.le_induction with
  | base => exact fun _ => .inl ⟨pending, fresh⟩
  | succ tick started prev =>
    intro bounded; obtain ⟨record, caller⟩ := follows tick
    rcases prev (by omega) with ⟨waiting, unrec⟩ | ⟨assignment, acc⟩
    · by_cases reaches : contacts tick ≠ .unavailable
      · exact .inr ⟨_, accepted_step follows (ready_cycle_accepts limit charge authorize eligible (states tick) call (contacts tick)
          reaches waiting unrec (holds tick started (by omega) unrec)).choose_spec⟩
      · rw [not_ne_iff] at reaches; simp [cycle, reaches] at record caller; exact .inl ⟨caller.trans waiting, record.trans unrec⟩
    · exact .inr ⟨assignment, accepted_step follows (cycle_preserves_acceptance limit charge authorize eligible (states tick) call assignment (contacts tick) acc)⟩

/-- The grant commits by the first serviced reconciliation in a ready window.
The conclusion is about a durable grant receipt, even if that reply is lost. -/
public theorem commit_during_ready_window (states : Nat → S) (contacts : Nat → Contact) (call : Call)
    (follows : Follows limit charge authorize eligible states contacts call) {start tick : Nat} (started : start ≤ tick)
    (pending : (states start).caller = .pending call) (fresh : (states start).record call = none)
    (holds : ∀ i, start ≤ i → i ≤ tick → (states i).record call = none → Ready limit charge authorize eligible (states i) call)
    (reaches : contacts tick ≠ .unavailable) : ∃ assignment, Accepted (states (tick + 1)) call assignment := by
  rcases waiting_or_accepted limit charge authorize eligible states contacts call follows pending fresh holds started (by omega) with
    ⟨waiting, unrec⟩ | ⟨assignment, acc⟩
  · exact ⟨_, accepted_step follows (ready_cycle_accepts limit charge authorize eligible (states tick) call (contacts tick)
      reaches waiting unrec (holds tick started le_rfl unrec)).choose_spec⟩
  · exact ⟨assignment, accepted_later limit charge authorize eligible states contacts call follows assignment acc (by omega)⟩

/-- With one serviced cycle in the readiness window and one observed cycle in
a later response window, the caller knows the exact original grant within the
combined bound on cycles. Readiness after the commit is unnecessary for replay. -/
public theorem settles_within (states : Nat → S) (contacts : Nat → Contact) (call : Call)
    (follows : Follows limit charge authorize eligible states contacts call) (start serviceDelay responseDelay : Nat)
    (pending : (states start).caller = .pending call) (fresh : (states start).record call = none)
    (holds : ∀ tick, start ≤ tick → tick ≤ start + serviceDelay → (states tick).record call = none → Ready limit charge authorize eligible (states tick) call)
    (service : ∃ tick, start ≤ tick ∧ tick ≤ start + serviceDelay ∧ contacts tick ≠ .unavailable)
    (response : ∃ tick, start + serviceDelay + 1 ≤ tick ∧ tick ≤ start + serviceDelay + 1 + responseDelay ∧ contacts tick = .observed) :
    ∃ assignment tick, start ≤ tick ∧ tick ≤ start + serviceDelay + responseDelay + 2 ∧
      (states tick).caller = .settled call (.granted assignment) ∧ (states tick).record call = some ⟨call.request, .granted assignment⟩ := by
  obtain ⟨served, afterStart, beforeService, reaches⟩ := service
  obtain ⟨assignment, committed⟩ := commit_during_ready_window limit charge authorize eligible states contacts call follows
    afterStart pending fresh (fun i lower upper => holds i lower (upper.trans beforeService)) reaches
  obtain ⟨heard, afterService, beforeResponse, observed⟩ := response
  have retained := accepted_later limit charge authorize eligible states contacts call follows assignment committed (later := heard) (by omega)
  refine ⟨assignment, heard + 1, by omega, by omega, ?_,
    (accepted_later limit charge authorize eligible states contacts call follows assignment retained (Nat.le_succ heard)).1⟩
  rw [(follows heard).2, observed]; exact observed_cycle_settles limit charge authorize eligible (states heard) call assignment retained

/-- A lost first reply leaves a prepared caller pending. Withdrawal of the
placement's eligibility still permits the caller to learn the original grant. -/
public theorem replay_after_policy_change :
    let call : GrantProposal.Call Unit Unit (ReservedGrant.Placement Unit Unit Unit) := ⟨⟨0, 0⟩, (), ⟨(), none, ⟨(), [()], ()⟩⟩⟩
    let limit (_ : Bool) (_ : Unit) : Nat := 1; let charge (_ : Bool) (_ _ : Unit) : Nat := 1
    let authorize (_ : Reservation.State Unit Bool) (_ : Reservation.Proposal Unit (Key × Unit × Unit)) := True
    let eligible (state : Reservation.State Unit Bool) (_ : Reservation.Proposal Unit (Key × Unit × Unit)) := state.context = true
    let initial : State Unit Bool Unit Unit Unit Unit := ⟨⟨⟨∅, true⟩, GrantRecovery.State.empty.reserve call.key⟩, .pending call⟩
    let afterLost := cycle limit charge authorize eligible initial .lost
    let withdrawn := { afterLost with authority.reservation.context := false }
    Ready limit charge authorize eligible initial call ∧ afterLost.caller = .pending call ∧
      ¬ Ready limit charge authorize eligible withdrawn call ∧
      ∃ assignment, (cycle limit charge authorize eligible withdrawn .observed).caller = .settled call (.granted assignment) := by
  intro call limit charge authorize eligible initial afterLost withdrawn
  have ready : Ready limit charge authorize eligible initial call :=
    ⟨(initial.authority.reservation.reserve_succeeds_iff limit charge authorize eligible _).mp rfl, 0, rfl⟩
  obtain ⟨assignment, accepted⟩ := ready_cycle_accepts limit charge authorize eligible initial call .lost (by decide) rfl rfl ready
  exact ⟨ready, rfl, fun r => Bool.false_ne_true r.1.2.2.2.1, assignment,
    observed_cycle_settles limit charge authorize eligible withdrawn call assignment accepted⟩

/-- A poll and a free slot can both occur arbitrarily late without ever
coinciding. Separate eventual availability and poll fairness cannot supply
the readiness-window premise. -/
public theorem alternating_opportunities_can_miss :
    (∀ start : Nat, ∃ tick ≥ start, tick % 2 = 0) ∧ (∀ start : Nat, ∃ tick ≥ start, tick % 2 = 1) ∧ (¬ ∃ tick : Nat, tick % 2 = 0 ∧ tick % 2 = 1) :=
  ⟨fun start => ⟨2 * start, by omega, by omega⟩, fun start => ⟨2 * start + 1, by omega, by omega⟩, by rintro ⟨_, _⟩; omega⟩

end

end Hydra.SchedulerProgress

namespace Hydra.PrefixService

open Cslib Filter Hydra.SchedulerProgress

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
  causal : ∀ left right tick, (∀ i ≤ tick, left i = right i) → choose left tick = choose right tick

/-- Prompt service chooses the candidate on every enabled visit. This is
a policy commitment beyond causality. -/
public def Policy.Prompt (policy : Policy) : Prop :=
  ∀ observations tick, (observations tick).enabled = true → (observations tick).visited = true → policy.choose observations tick = true

public def eager : Policy :=
  ⟨fun observations tick => (observations tick).enabled, fun _ _ tick same => congrArg Observation.enabled (same tick le_rfl)⟩

public def waitForSeal : Policy :=
  ⟨fun observations tick => (observations tick).finished, fun _ _ tick same => congrArg Observation.finished (same tick le_rfl)⟩

section
variable {Operation Claimant Descriptor : Type*} [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]
local notation "Caller" => GrantProposal.State Operation Claimant Descriptor
local notation "Call" => GrantProposal.Call Operation Claimant Descriptor

/-- Only the transition from an idle caller is specified here. Later steps
can submit and recover this operation under the grant protocol. -/
public def PreparesBy (policy : Policy) (observations : ωSequence Observation) (caller : Nat → Caller) (call : Call) : Prop :=
  ∀ tick, caller tick = .unprepared → caller (tick + 1) =
    if (observations tick).enabled && (observations tick).visited && policy.choose observations tick
    then (GrantProposal.State.unprepared).advance (.prepare call) else .unprepared

end

section
variable {Allocation Context Operation Claimant Claim Work Resource Quantity : Type*}
  [DecidableEq Allocation] [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Claim] [DecidableEq Work]
  [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]
local notation "S" => State Allocation Context Operation Claimant Claim Work
local notation "Call" => GrantProposal.Call Operation Claimant (ReservedGrant.Placement Allocation Claim Work)

/-- After the preparation visit, the exact call has a fresh key, retries
follow the focused protocol and the still unrecorded call remains ready
through a serviced contact. A later observed contact suffices for replay. -/
public def RetryWindow (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
    (authorize eligible : Reservation.State Allocation Context → Reservation.Proposal Allocation (Completion.Key × Claimant × Claim) → Prop)
    [DecidableRel authorize] [DecidableRel eligible] (states : ωSequence S) (contacts : ωSequence Contact) (call : Call) : Prop :=
  (states 0).record call = none ∧ Follows limit charge authorize eligible states contacts call ∧
    ∃ service response, service < response ∧ contacts service ≠ .unavailable ∧ contacts response = .observed ∧
      ∀ tick ≤ service, (states tick).record call = none → Ready limit charge authorize eligible (states tick) call

end

open Completion

end Hydra.PrefixService
