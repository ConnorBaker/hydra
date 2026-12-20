module

public import HydraAuthorityLaws.Execution.ConcurrentGrants
public import HydraAuthorityLaws.Execution.SchedulerProgress
public import HydraAuthority.WorkerExecution
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.Reservation
import all HydraAuthorityLaws.Execution.SchedulerProgress
import all HydraAuthority.WorkerExecution

/-!
# From fresh placement to permission use

Watch one exact dispatch in a fixed reservation context. Between the grant
and a start an implementation must account for every event affecting this
scope. A history of independent grants, exact retries and unrelated releases
suffices. This deliberately conservative test also rejects harmless operations
such as a refused replacement. The worker phase belongs to the watched
execution identity. Binding that identity, retaining the history and making
the check atomic with the start are adapter obligations.
-/

namespace Hydra.GrantAuthorization

open Completion ReservedGrant WorkerExecution

/-- Authority operations during the watched interval. -/
public inductive Event (Call Allocation : Type*) where
  /-- A grant attempt with its exact arguments, including a possible retry. -/
  | grant (call : Call)
  /-- Remove the listed allocation identities from the counted set. -/
  | release (allocations : Finset Allocation)

variable {Allocation Context Operation Claimant Claim Work Resource Quantity : Type*}
  [DecidableEq Allocation]

local notation "S" => State Allocation Context Operation Claimant Claim Work
local notation "Call" => GrantProposal.Call Operation Claimant (Placement Allocation Claim Work)
local notation "Action" => Event Call Allocation

/-- Full historical binding and current pending dispatch, with every
allocation still held under the original charge context. -/
public def Live (context : Context) (call : Call) (assignment : Authorized.Assignment)
    (state : S) : Prop :=
  state.completion.records (call.key, call.operation) = some ⟨call.request, .granted assignment⟩ ∧
  state.completion.pendingDispatch call.key =
    some ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩ ∧
  state.reservation.context = context ∧
  call.request.descriptor.allocations.toFinset ⊆ state.reservation.held

/-- For each resource the counted load splits into the other allocations
and exactly the original charge vector of the watched placement. -/
public theorem Live.load_eq [AddCommMonoid Quantity]
    (charge : Context → Allocation → Resource → Quantity)
    {context : Context} {call : Call} {assignment : Authorized.Assignment} {s : S}
    (live : Live context call assignment s) (resource : Resource) :
    let watched := call.request.descriptor.allocations.toFinset
    Capacity.load (charge s.reservation.context) s.reservation.held resource =
      Capacity.load (charge context) (s.reservation.held \ watched) resource +
      Capacity.load (charge context) watched resource := by
  rw [live.2.2.1]
  exact (Finset.sum_sdiff (f := fun a => charge context a resource) live.2.2.2).symm

/-- Independent calls may compete for the same resources. Releases must
leave every watched allocation untouched, even if its name is later reused. -/
public def Independent (call : Call) : Action → Prop
  | .grant other => call.key ≠ other.key ∨ other = call
  | .release removed => Disjoint call.request.descriptor.allocations.toFinset removed

variable [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Claim] [DecidableEq Work]

private theorem grant_other_key (s : S) (call other : Call) (different : call.key ≠ other.key) :
    let next := (s.completion.grant other.key other.operation other.request).2
    next.records (call.key, call.operation) = s.completion.records (call.key, call.operation) ∧
    next.pendingDispatch call.key = s.completion.pendingDispatch call.key := by
  have pairs : ∀ op, (call.key, op) ≠ (other.key, other.operation) :=
    fun _ h => different (congrArg Prod.fst h)
  cases fresh : s.completion.records (other.key, other.operation) with
  | some record => simp [GrantRecovery.State.grant, fresh]
  | none =>
    have authority : (s.completion.authority.assign other.key other.request.expected).2 call.key =
        s.completion.authority call.key := by
      unfold Authorized.State.assign
      split
      · split <;> simp [different]
      · rfl
    simp only [GrantRecovery.State.grant, fresh, Prod.map, GrantRecovery.State.remember, id_eq,
      Semantics.WithReceipts.updateKey, pairs, GrantRecovery.State.pendingDispatch, authority,
      GrantRecovery.State.currentRecord, ↓reduceIte]
    simp [ite_apply, different]

variable [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]
  (limit : Context → Resource → Quantity)
  (charge : Context → Allocation → Resource → Quantity)
  (authorized eligible :
    Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorized] [DecidableRel eligible]

/-- A new successful grant cannot charge a watched allocation again.
Receipt replay is intentionally excluded by the freshness premise. -/
public theorem Live.fresh_disjoint {context : Context} {call other : Call}
    {assignment next : Authorized.Assignment} {s : S}
    (live : Live context call assignment s)
    (fresh : s.completion.records (other.key, other.operation) = none)
    (granted : (s.reserveGrant limit charge authorized eligible other.key other.operation other.request).1 =
      .grant (.recorded (.granted next))) :
    Disjoint call.request.descriptor.allocations.toFinset other.request.descriptor.allocations.toFinset := by
  have fits := ((s.fresh_grant_iff limit charge authorized eligible other.key other.operation
    other.request next fresh).mp granted).1
  exact fits.2.1.mono_left live.2.2.2

/-- Apply the actual grant transition, or forget released holds. -/
public def step (s : S) : Action → S
  | .grant other => (s.reserveGrant limit charge authorized eligible other.key other.operation other.request).2
  | .release removed => { s with reservation.held := s.reservation.held \ removed }

private theorem step_preserves_live {context : Context} {call : Call} {assignment : Authorized.Assignment}
    {s : S} (live : Live context call assignment s) (event : Action)
    (independent : Independent call event) :
    Live context call assignment (step limit charge authorized eligible s event) := by
  obtain ⟨record, dispatch, unchanged, held⟩ := live
  cases event with
  | release removed =>
    exact ⟨record, dispatch, unchanged, fun _ member =>
      Finset.mem_sdiff.mpr ⟨held member, Finset.disjoint_left.mp independent member⟩⟩
  | grant other =>
    rcases independent with different | rfl
    · obtain ⟨records, current⟩ := grant_other_key s call other different
      have reserved : ∀ res : Reservation.State Allocation Context,
          res.context = s.reservation.context → s.reservation.held ⊆ res.held →
          Live context call assignment ⟨res, (s.completion.grant other.key other.operation other.request).2⟩ :=
        fun _ same more => ⟨records.trans record, current.trans dispatch, same.trans unchanged, held.trans more⟩
      simp only [step, State.reserveGrant]
      split
      · exact ⟨record, dispatch, unchanged, held⟩
      · split
        · rename_i fits
          split
          · apply reserved <;>
              rw [s.reservation.reserve_state_of_success limit charge authorized eligible _ fits]
            · exact Finset.subset_union_left
          · exact reserved _ rfl (Finset.Subset.refl _)
        · exact ⟨record, dispatch, unchanged, held⟩
    · simp only [step]
      rw [s.replay limit charge authorized eligible _ _ _ _ record]
      exact ⟨record, dispatch, unchanged, held⟩

/-- A fresh comparison installs all requested holds. Independent operations
retain their identities and charge context together with the exact dispatch
and receipt. The same statement applies to every prefix of this history. -/
public theorem live_through_history (s : S) (call : Call) (assignment : Authorized.Assignment)
    (events : List Action)
    (fresh : s.completion.records (call.key, call.operation) = none)
    (granted : (s.reserveGrant limit charge authorized eligible call.key call.operation call.request).1 =
      .grant (.recorded (.granted assignment)))
    (safe : ∀ event ∈ events, Independent call event) :
    Live s.reservation.context call assignment
      (events.foldl (step limit charge authorized eligible)
        (step limit charge authorized eligible s (.grant call))) := by
  obtain ⟨reservation, dispatch⟩ := s.fresh_grant_installs limit charge authorized eligible
    call.key call.operation call.request assignment fresh granted
  have assigned := ((s.fresh_grant_iff limit charge authorized eligible call.key call.operation
    call.request assignment fresh).mp granted).2
  have record := s.completion.fresh_grant_record call.key call.operation call.request fresh
  have retained := (s.reservation.reserve_succeeds_iff limit charge authorized eligible _).mpr
    ((s.fresh_grant_iff limit charge authorized eligible call.key call.operation
      call.request assignment fresh).mp granted).1
  refine List.foldlRecOn (motive := Live s.reservation.context call assignment) events _ ?_ (fun _ live event member =>
    step_preserves_live limit charge authorized eligible live event (safe event member))
  refine ⟨?_, dispatch, ?_, ?_⟩
  · have compared := congrArg Prod.fst
      (s.completion.fresh_grant_refines call.key call.operation call.request fresh)
    dsimp only at compared
    simp [step, State.reserveGrant, fresh, retained, compared, record, assigned]
  · simp only [step]
    rw [reservation]
  · simp only [step]
    rw [reservation]
    exact Finset.subset_union_right

/-- Conservative start check for one execution identity. It consumes a
pending permission only after checking the original fresh grant and the
entire interval. Empty placement lists cannot authorize a charged start. -/
public noncomputable def start (s : S) (call : Call) (assignment : Authorized.Assignment)
    (events : List Action) (phase : Phase) : StartResult × Phase := by
  classical
  exact if s.completion.records (call.key, call.operation) = none ∧
      (s.reserveGrant limit charge authorized eligible call.key call.operation call.request).1 =
        .grant (.recorded (.granted assignment)) ∧
      call.request.descriptor.allocations ≠ [] ∧ ∀ event ∈ events, Independent call event
    then phase.start else (.unavailable, phase)

/-- A physical start consumes the pending permission with every original
allocation still counted and with the same dispatch and charge context. -/
public theorem started_live (s : S) (call : Call) (assignment : Authorized.Assignment)
    (events : List Action) (phase : Phase)
    (started : (start limit charge authorized eligible s call assignment events phase).1 = .started) :
    phase = .pending ∧ call.request.descriptor.allocations ≠ [] ∧
      (start limit charge authorized eligible s call assignment events phase).2 = .active ∧
      Live s.reservation.context call assignment
        (events.foldl (step limit charge authorized eligible)
          (step limit charge authorized eligible s (.grant call))) := by
  unfold start at started ⊢
  split at started
  · rename_i allowed
    rw [ite_eq_left allowed]
    obtain ⟨fresh, granted, charged, safe⟩ := allowed
    have pending : phase = .pending := by cases phase <;> simp_all only [Phase.start, reduceCtorEq]
    subst phase
    exact ⟨rfl, charged, rfl, live_through_history limit charge authorized eligible
      s call assignment events fresh granted safe⟩
  · contradiction

/-- A conflicting release or a different operation on the watched key
blocks this start even if later calls restore the observed held set. -/
public theorem interference_blocks_start (s : S) (call : Call) (assignment : Authorized.Assignment)
    (events : List Action) (phase : Phase) (event : Action)
    (member : event ∈ events) (conflict : ¬ Independent call event) :
    start limit charge authorized eligible s call assignment events phase = (.unavailable, phase) := by
  unfold start
  exact ite_eq_right fun allowed => conflict (allowed.2.2.2 event member)

open SchedulerProgress (Contact Follows Ready cycle)

/-- Even with a successful fresh call, a lost reply, and an observed
exact retry, the focused scheduler relation permits removal of the charge.
Both receipt and dispatch can still match when every hold has disappeared. -/
public theorem replay_without_charge :
    let call : GrantProposal.Call Unit Unit (Placement Unit Unit Unit) :=
      ⟨⟨0, 0⟩, (), ⟨(), none, ⟨(), [()], ()⟩⟩⟩
    let limit (_ _ : Unit) : Nat := 1
    let charge (_ _ _ : Unit) : Nat := 1
    let allow (_ : Reservation.State Unit Unit)
        (_ : Reservation.Proposal Unit (Key × Unit × Unit)) := True
    ∃ (s : Nat → SchedulerProgress.State Unit Unit Unit Unit Unit Unit) (c : Nat → Contact),
      Follows limit charge allow allow s c call ∧
      Ready limit charge allow allow (s 0) call ∧
      (s 0).caller = .pending call ∧ (s 0).record call = none ∧
      c 0 = .lost ∧ c 1 = .observed ∧
      (cycle limit charge allow allow (s 0) .lost).authority.reservation.held = {()} ∧
      (s 2).caller = .settled call (.granted 0) ∧
      (s 2).record call = some ⟨call.request, .granted 0⟩ ∧
      (s 2).authority.completion.pendingDispatch call.key =
        some ⟨call.operation, call.request.claimant, 0, call.request.descriptor⟩ ∧
      (s 2).authority.reservation.held = ∅ ∧ ¬ Live () call 0 (s 2).authority := by
  intro call limit charge allow
  let s0 : SchedulerProgress.State Unit Unit Unit Unit Unit Unit :=
    ⟨⟨⟨∅, ()⟩, GrantRecovery.State.empty.reserve call.key⟩, .pending call⟩
  let s1 := { cycle limit charge allow allow s0 .lost with authority.reservation.held := ∅ }
  let s2 := cycle limit charge allow allow s1 .observed
  let s : Nat → SchedulerProgress.State Unit Unit Unit Unit Unit Unit
    | 0 => s0
    | 1 => s1
    | _ + 2 => s2
  let c : Nat → Contact
    | 0 => .lost
    | 1 => .observed
    | _ + 2 => .unavailable
  refine ⟨s, c, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro tick
    match tick with
    | 0 | 1 | _ + 2 => exact ⟨rfl, rfl⟩
  · exact ⟨(s0.authority.reservation.reserve_succeeds_iff limit charge allow allow _).mp rfl, 0, rfl⟩
  · intro live
    exact Finset.notMem_empty () (live.2.2.2 (by simp [call] : () ∈ call.request.descriptor.allocations.toFinset))

/-- In a two-slot pool, another key can actually acquire a slot, return it
and leave the original start available after a retry. If the original slot
is instead released and reused, even the final live snapshot can look right.
A replacement assignment with the old charge still held also blocks start. -/
public theorem competing_grants :
    let call : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) :=
      ⟨⟨0, 0⟩, false, ⟨false, none, ⟨(), [false], false⟩⟩⟩
    let other : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) :=
      ⟨⟨0, 1⟩, true, ⟨true, none, ⟨(), [true], true⟩⟩⟩
    let reuse := { other with request.descriptor.allocations := [false] }
    let replace := { other with key := call.key, request.expected := some 0 }
    let initial : State Bool Unit Bool Bool Unit Bool :=
      ⟨⟨∅, ()⟩, (GrantRecovery.State.empty.reserve call.key).reserve other.key⟩
    let limit (_ _ : Unit) : Nat := 2
    let charge (_ : Unit) (_ : Bool) (_ : Unit) : Nat := 1
    let allow (_ : Reservation.State Bool Unit)
        (_ : Reservation.Proposal Bool (Key × Bool × Unit)) := True
    let applyEvent := step limit charge allow allow (Operation := Bool) (Work := Bool)
    let held := applyEvent initial (.grant call)
    let launch := fun events => start limit charge allow allow initial call 0 events .pending
    let reused := applyEvent (applyEvent held (.release {false})) (.grant reuse)
    let replaced := applyEvent held (.grant replace)
    (applyEvent held (.grant other)).reservation.held = {false, true} ∧
      launch [.grant other, .release {true}, .grant call] = (.started, .active) ∧
      Live () call 0 reused ∧
      reused.completion.pendingDispatch other.key =
        some ⟨true, true, 0, reuse.request.descriptor⟩ ∧
      launch [.release {false}, .grant reuse] = (.unavailable, .pending) ∧
      replaced.reservation.held = {false, true} ∧
      replaced.completion.pendingDispatch call.key =
        some ⟨true, true, 1, replace.request.descriptor⟩ ∧
      replaced.reserveGrant limit charge allow allow call.key call.operation call.request =
        (.grant (.recorded (.granted 0)), replaced) ∧
      launch [.grant replace] = (.unavailable, .pending) := by
  intro call other reuse replace initial limit charge allow applyEvent held launch reused replaced
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, ?_⟩, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · decide +revert
  · unfold launch start
    apply ite_eq_left
    refine ⟨rfl, rfl, by simp [call], ?_⟩
    simp [Independent, call, other]
  · exact Finset.Subset.refl _
  · apply interference_blocks_start limit charge allow allow _ _ _ _ _ (.release {false})
    · simp
    · simp [Independent, call]
  · decide +revert
  · apply interference_blocks_start limit charge allow allow _ _ _ _ _ (.grant replace)
    · simp
    · simp [Independent, replace, other, call]

end Hydra.GrantAuthorization
