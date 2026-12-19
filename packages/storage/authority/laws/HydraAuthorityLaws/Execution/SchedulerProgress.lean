module

public import HydraAuthority.GrantProposal
import all HydraCompletionApi.Capacity
import all HydraAuthority.GrantProposal
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.ReservedGrant

/-! Progress of one exact prepared grant. Poll and transport assumptions describe
which retries reach the authority and which answers reach the caller. Feasibility
is checked at the effect, and the exact receipt remains readable after the
placement or current assignment changes. The model concerns admission; carrying
out the dispatched work needs further assumptions. -/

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
local notation "Call" => GrantProposal.Call Operation Claimant
  (ReservedGrant.Placement Allocation Claim Work)

/-- The historical record for the exact request generation and operation key. -/
public def State.record (state : S) (call : Call) :
    Option (GrantRecovery.Record Claimant (ReservedGrant.Placement Allocation Claim Work)) :=
  state.authority.completion.records (call.key, call.operation)

variable [DecidableEq Allocation] [DecidableEq Operation] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Work]
  [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]

variable (limit : Context → Resource → Quantity)
  (charge : Context → Allocation → Resource → Quantity)
  (authorize eligible :
    Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorize] [DecidableRel eligible]

/-- A serviced retry can commit even when the caller receives no response. The
prepared caller advances only on the original recorded result. -/
public def cycle (state : S) (contact : Contact) : S :=
  match contact, state.caller.retry with
  | .unavailable, _ | _, none => state
  | .lost, some call =>
    let (_, authority) := state.authority.reserveGrant limit charge authorize eligible
      call.key call.operation call.request
    ⟨authority, state.caller.advance (.response call none)⟩
  | .observed, some call =>
    let (result, authority) := state.authority.reserveGrant limit charge authorize eligible
      call.key call.operation call.request
    ⟨authority, state.caller.advance (.response call (some result))⟩

/-- A fresh operation can proceed when this exact proposal fits and the
expected assignment still matches the pending generation. -/
public def Ready (state : S) (call : Call) : Prop :=
  state.authority.reservation.admissible limit charge authorize eligible
    (ReservedGrant.State.reservationProposal call.key call.request) ∧
    ∃ assignment, (state.authority.completion.authority.assign
      call.key call.request.expected).1 = some assignment

/-- A durable successful receipt has the original request. The caller can
still be retrying that exact request when the reply was lost. -/
public def Accepted (state : S) (call : Call) (assignment : Authorized.Assignment) : Prop :=
  state.record call = some ⟨call.request, .granted assignment⟩ ∧
    (state.caller = .pending call ∨ state.caller = .settled call (.granted assignment))

/-- A contact with the authority records the granted receipt when a pending
unrecorded call fits and its assignment comparison succeeds. -/
public theorem ready_cycle_accepts (state : S) (call : Call)
    (contact : Contact) (reachesAuthority : contact ≠ .unavailable)
    (pending : state.caller = .pending call) (fresh : state.record call = none)
    (ready : Ready limit charge authorize eligible state call) :
    ∃ assignment, Accepted (cycle limit charge authorize eligible state contact) call assignment := by
  obtain ⟨admissible, assignment, assigned⟩ := ready
  have fits := (state.authority.reservation.reserve_succeeds_iff limit charge authorize eligible
    (ReservedGrant.State.reservationProposal call.key call.request)).mpr admissible
  have compared : (state.authority.completion.grant call.key call.operation call.request).1 =
      .recorded (.granted assignment) := by
    simpa [assigned] using congrArg Prod.fst
      (state.authority.completion.fresh_grant_refines call.key call.operation call.request fresh)
  have committed : state.authority.reserveGrant limit charge authorize eligible
      call.key call.operation call.request =
      (.grant (.recorded (.granted assignment)),
        ⟨(state.authority.reservation.reserve limit charge authorize eligible
            (ReservedGrant.State.reservationProposal call.key call.request)).2,
          (state.authority.completion.grant call.key call.operation call.request).2⟩) := by
    have unrecorded : state.authority.completion.records (call.key, call.operation) = none := fresh
    simp [ReservedGrant.State.reserveGrant, unrecorded, fits, compared]
  have record : (state.authority.completion.grant call.key call.operation call.request).2.records
      (call.key, call.operation) = some ⟨call.request, .granted assignment⟩ := by
    simpa [assigned] using
      state.authority.completion.fresh_grant_record call.key call.operation call.request fresh
  refine ⟨assignment, ?_⟩
  cases contact with
  | unavailable => contradiction
  | lost =>
    exact ⟨by simpa [cycle, pending, GrantProposal.State.retry, committed,
      State.record] using record, by simp [cycle, pending, GrantProposal.State.retry,
        committed, GrantProposal.State.advance]⟩
  | observed =>
    exact ⟨by simpa [cycle, pending, GrantProposal.State.retry, committed,
      State.record] using record, by simp [cycle, pending, GrantProposal.State.retry,
        committed, GrantProposal.State.recorded_response_settles]⟩

/-- Once recorded, the receipt survives retries even if capacity and current
assignment have changed. -/
public theorem cycle_preserves_acceptance (state : S) (call : Call)
    (assignment : Authorized.Assignment) (contact : Contact)
    (accepted : Accepted state call assignment) :
    Accepted (cycle limit charge authorize eligible state contact) call assignment := by
  obtain ⟨record, pending | settled⟩ := accepted
  · have replay := state.authority.replay limit charge authorize eligible
      call.key call.operation call.request (.granted assignment) record
    cases contact
    · exact ⟨record, .inl pending⟩
    · simpa [cycle, pending, GrantProposal.State.retry, replay, Accepted, State.record,
        GrantProposal.State.advance] using record
    · simpa [cycle, pending, GrantProposal.State.retry, replay, Accepted, State.record,
        GrantProposal.State.recorded_response_settles] using record
  · cases contact <;>
      simpa [cycle, settled, GrantProposal.State.retry, Accepted] using record

/-- An observed retry delivers the durable receipt of the original grant. -/
public theorem observed_cycle_settles (state : S) (call : Call)
    (assignment : Authorized.Assignment) (accepted : Accepted state call assignment) :
    (cycle limit charge authorize eligible state .observed).caller =
      .settled call (.granted assignment) := by
  obtain ⟨record, pending | settled⟩ := accepted
  · have replay := state.authority.replay limit charge authorize eligible
      call.key call.operation call.request (.granted assignment) record
    simp [cycle, pending, GrantProposal.State.retry, replay,
      GrantProposal.State.recorded_response_settles]
  · simp [cycle, settled, GrantProposal.State.retry]

/-- An execution follows the focused grant operation. Other effects between
cycles may change capacity, policy and assignment, while preserving this
operation's retained record and the prepared caller state. -/
public def Follows (states : Nat → S) (contacts : Nat → Contact) (call : Call) : Prop :=
  ∀ tick, let after := cycle limit charge authorize eligible (states tick) (contacts tick)
    (states (tick + 1)).record call = after.record call ∧
    (states (tick + 1)).caller = after.caller

private theorem accepted_later (states : Nat → S) (contacts : Nat → Contact) (call : Call)
    (follows : Follows limit charge authorize eligible states contacts call)
    (assignment : Authorized.Assignment) {start : Nat}
    (accepted : Accepted (states start) call assignment) :
    ∀ {later}, start ≤ later → Accepted (states later) call assignment := by
  intro later le
  induction later, le using Nat.le_induction with
  | base => exact accepted
  | succ tick _ previous =>
    obtain ⟨record, caller⟩ := follows tick
    have next := cycle_preserves_acceptance limit charge authorize eligible
      (states tick) call assignment (contacts tick) previous
    unfold Accepted at next ⊢
    rwa [record, caller]

private theorem waiting_or_accepted (states : Nat → S) (contacts : Nat → Contact) (call : Call)
    (follows : Follows limit charge authorize eligible states contacts call)
    {start last : Nat}
    (pending : (states start).caller = .pending call) (fresh : (states start).record call = none)
    (holds : ∀ tick, start ≤ tick → tick ≤ last → (states tick).record call = none →
      Ready limit charge authorize eligible (states tick) call) :
    ∀ {tick}, start ≤ tick → tick ≤ last + 1 →
      ((states tick).caller = .pending call ∧ (states tick).record call = none) ∨
        ∃ assignment, Accepted (states tick) call assignment := by
  intro tick le
  induction tick, le using Nat.le_induction with
  | base => exact fun _ => .inl ⟨pending, fresh⟩
  | succ tick started previous =>
    intro bounded
    have inWindow : tick ≤ last := by omega
    obtain ⟨record, caller⟩ := follows tick
    rcases previous (by omega) with ⟨waiting, unrecorded⟩ | ⟨assignment, accepted⟩
    · by_cases reaches : contacts tick ≠ .unavailable
      · obtain ⟨assignment, next⟩ := ready_cycle_accepts limit charge authorize eligible
          (states tick) call (contacts tick) reaches waiting unrecorded
          (holds tick started inWindow unrecorded)
        refine .inr ⟨assignment, ?_⟩
        unfold Accepted at next ⊢
        rwa [record, caller]
      · rw [not_ne_iff] at reaches
        simp [cycle, reaches] at record caller
        exact .inl ⟨caller.trans waiting, record.trans unrecorded⟩
    · refine .inr ⟨assignment, ?_⟩
      have next := cycle_preserves_acceptance limit charge authorize eligible
        (states tick) call assignment (contacts tick) accepted
      unfold Accepted at next ⊢
      rwa [record, caller]

/-- The grant commits by the first serviced reconciliation in a ready window.
The conclusion is about a durable grant receipt, even if that reply is lost. -/
public theorem commit_during_ready_window (states : Nat → S) (contacts : Nat → Contact) (call : Call)
    (follows : Follows limit charge authorize eligible states contacts call)
    {start tick : Nat} (started : start ≤ tick)
    (pending : (states start).caller = .pending call) (fresh : (states start).record call = none)
    (holds : ∀ i, start ≤ i → i ≤ tick → (states i).record call = none →
      Ready limit charge authorize eligible (states i) call)
    (reaches : contacts tick ≠ .unavailable) :
    ∃ assignment, Accepted (states (tick + 1)) call assignment := by
  have atTick := waiting_or_accepted limit charge authorize eligible states contacts call follows
    pending fresh holds started (by omega)
  rcases atTick with ⟨waiting, unrecorded⟩ | ⟨assignment, accepted⟩
  · obtain ⟨assignment, result⟩ := ready_cycle_accepts limit charge authorize eligible
      (states tick) call (contacts tick) reaches waiting unrecorded (holds tick started le_rfl unrecorded)
    obtain ⟨record, caller⟩ := follows tick
    refine ⟨assignment, ?_⟩
    unfold Accepted at result ⊢
    rwa [record, caller]
  · exact ⟨assignment, accepted_later limit charge authorize eligible states contacts call follows
      assignment accepted (by omega)⟩

/-- With one serviced cycle in the readiness window and one observed cycle in
a later response window, the caller knows the exact original grant within the
combined bound on cycles. Readiness after the commit is unnecessary for replay. -/
public theorem settles_within (states : Nat → S) (contacts : Nat → Contact) (call : Call)
    (follows : Follows limit charge authorize eligible states contacts call)
    (start serviceDelay responseDelay : Nat)
    (pending : (states start).caller = .pending call) (fresh : (states start).record call = none)
    (holds : ∀ tick, start ≤ tick → tick ≤ start + serviceDelay → (states tick).record call = none →
      Ready limit charge authorize eligible (states tick) call)
    (service : ∃ tick, start ≤ tick ∧ tick ≤ start + serviceDelay ∧ contacts tick ≠ .unavailable)
    (response : ∃ tick, start + serviceDelay + 1 ≤ tick ∧
      tick ≤ start + serviceDelay + 1 + responseDelay ∧ contacts tick = .observed) :
    ∃ assignment tick, start ≤ tick ∧ tick ≤ start + serviceDelay + responseDelay + 2 ∧
      (states tick).caller = .settled call (.granted assignment) ∧
      (states tick).record call = some ⟨call.request, .granted assignment⟩ := by
  obtain ⟨served, afterStart, beforeService, reaches⟩ := service
  obtain ⟨assignment, committed⟩ := commit_during_ready_window limit charge authorize eligible
    states contacts call follows afterStart pending fresh
    (fun i lower upper missing => holds i lower (upper.trans beforeService) missing) reaches
  obtain ⟨heard, afterService, beforeResponse, observed⟩ := response
  have retained := accepted_later limit charge authorize eligible states contacts call follows
    assignment committed (later := heard) (by omega)
  obtain ⟨record, caller⟩ := follows heard
  refine ⟨assignment, heard + 1, by omega, by omega, ?_, ?_⟩
  · rw [caller, observed]
    exact observed_cycle_settles limit charge authorize eligible (states heard) call assignment retained
  · exact (accepted_later limit charge authorize eligible states contacts call follows
      assignment retained (Nat.le_succ heard)).1

/-- A lost first reply leaves a prepared caller pending. Withdrawal of the
placement's eligibility still permits the caller to learn the original grant. -/
public theorem replay_after_policy_change :
    let call : GrantProposal.Call Unit Unit (ReservedGrant.Placement Unit Unit Unit) :=
      ⟨⟨0, 0⟩, (), ⟨(), none, ⟨(), [()], ()⟩⟩⟩
    let limit (_ : Bool) (_ : Unit) : Nat := 1
    let charge (_ : Bool) (_ _ : Unit) : Nat := 1
    let authorize (_ : Reservation.State Unit Bool) (_ : Reservation.Proposal Unit (Key × Unit × Unit)) :=
      True
    let eligible (state : Reservation.State Unit Bool)
        (_ : Reservation.Proposal Unit (Key × Unit × Unit)) := state.context = true
    let initial : State Unit Bool Unit Unit Unit Unit :=
      ⟨⟨⟨∅, true⟩, GrantRecovery.State.empty.reserve call.key⟩, .pending call⟩
    let afterLost := cycle limit charge authorize eligible initial .lost
    let withdrawn := { afterLost with authority.reservation.context := false }
    Ready limit charge authorize eligible initial call ∧
      afterLost.caller = .pending call ∧
      ¬ Ready limit charge authorize eligible withdrawn call ∧
      ∃ assignment, (cycle limit charge authorize eligible withdrawn .observed).caller =
        .settled call (.granted assignment) := by
  intro call limit charge authorize eligible initial afterLost withdrawn
  have ready : Ready limit charge authorize eligible initial call := by
    constructor
    · exact (initial.authority.reservation.reserve_succeeds_iff limit charge authorize eligible _).mp rfl
    · refine ⟨0, ?_⟩
      simp [initial, GrantRecovery.State.reserve, GrantRecovery.State.empty, Authorized.State.reserve,
        Authorized.State.empty, Authorized.State.assign, Function.update_self, call]
  obtain ⟨assignment, accepted⟩ := ready_cycle_accepts limit charge authorize eligible initial
    call .lost (by decide) rfl rfl ready
  have pending : afterLost.caller = .pending call := rfl
  have notReady : ¬ Ready limit charge authorize eligible withdrawn call := by
    intro readyAgain
    have admissible := readyAgain.1
    unfold Reservation.State.admissible at admissible
    exact Bool.false_ne_true admissible.2.2.2.1
  have retained : Accepted withdrawn call assignment := accepted
  exact ⟨ready, pending, notReady, assignment,
    observed_cycle_settles limit charge authorize eligible withdrawn call assignment retained⟩

/-- A poll and a free slot can both occur arbitrarily late without ever
coinciding. Separate eventual availability and poll fairness cannot supply
the readiness-window premise. -/
public theorem alternating_opportunities_can_miss :
    (∀ start : Nat, ∃ tick ≥ start, tick % 2 = 0) ∧
    (∀ start : Nat, ∃ tick ≥ start, tick % 2 = 1) ∧
    (¬ ∃ tick : Nat, tick % 2 = 0 ∧ tick % 2 = 1) := by
  refine ⟨fun start => ⟨2 * start, by omega, by omega⟩,
    fun start => ⟨2 * start + 1, by omega, by omega⟩, ?_⟩
  rintro ⟨_, polls, ready⟩
  omega

/-- A pending submission can receive replies arbitrarily late and fit
arbitrarily late without ever receiving a grant. A competing allocation
occupies the sole slot on every observed cycle. -/
public theorem recurring_contacts_without_grant :
    let limit (_ : Unit) (_ : Unit) : Nat := 1
    let charge (_ : Unit) (_ : Bool) (_ : Unit) : Nat := 1
    let permit (_ : Reservation.State Bool Unit)
        (_ : Reservation.Proposal Bool (Key × Unit × Unit)) := True
    let call : GrantProposal.Call Unit Unit (ReservedGrant.Placement Bool Unit Unit) :=
      ⟨⟨7, 2⟩, (), ⟨(), none, ⟨(), [true], ()⟩⟩⟩
    let states (t : Nat) : State Bool Unit Unit Unit Unit Unit :=
      ⟨⟨⟨if t % 2 = 0 then {false} else ∅, ()⟩, GrantRecovery.State.empty.reserve call.key⟩,
        .pending call⟩
    let contacts (t : Nat) : Contact := if t % 2 = 0 then .observed else .unavailable
    Follows limit charge permit permit states contacts call ∧
    (∀ start, ∃ t ≥ start, contacts t = .observed) ∧
    (∀ start, ∃ t ≥ start, Ready limit charge permit permit (states t) call) ∧
    ∀ t, (states t).caller = .pending call ∧ (states t).record call = none := by
  intro limit charge permit call states contacts
  obtain ⟨polls, free, _⟩ := alternating_opportunities_can_miss
  refine ⟨?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
  · intro t
    have unchanged : cycle limit charge permit permit (states t) (contacts t) = states t := by
      by_cases even : t % 2 = 0
      · rw [show states t = states 0 by simp [states, even],
          show contacts t = .observed by simp [contacts, even]]
        rfl
      · rw [show contacts t = .unavailable by simp [contacts, even]]
        rfl
    simp only [unchanged]
    exact ⟨rfl, rfl⟩
  · intro start
    obtain ⟨t, later, poll⟩ := polls start
    exact ⟨t, later, by simp [contacts, poll]⟩
  · intro start
    obtain ⟨t, later, odd⟩ := free start
    refine ⟨t, later, ?_⟩
    rw [show states t = states 1 by simp [states, odd]]
    exact ⟨((states 1).authority.reservation.reserve_succeeds_iff limit charge permit permit _).mp rfl,
      ⟨0, rfl⟩⟩

end

end Hydra.SchedulerProgress
