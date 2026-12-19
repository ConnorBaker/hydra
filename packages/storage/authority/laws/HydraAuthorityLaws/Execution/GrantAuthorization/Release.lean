module

public import HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.ReservedGrant

/-! A fresh one-slot grant can distinguish a hidden settlement of an old
attempt even when the visible dispatch and number of charges agree. -/

namespace Hydra.GrantAuthorization

open Completion ReservedGrant

variable {Allocation Context Operation Claimant Claim Work : Type*}
  [DecidableEq Allocation] [DecidableEq Operation] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Work]

local notation "S" => State Allocation Context Operation Claimant Claim Work
local notation "Call" => GrantProposal.Call Operation Claimant (Placement Allocation Claim Work)

variable (slots : Nat)
  (authorized eligible :
    Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorized] [DecidableRel eligible]

local notation "limit" => (fun (_ : Context) (_ : Unit) => slots)
local notation "charge" => (fun (_ : Context) (_ : Allocation) (_ : Unit) => 1 : Context → Allocation → Unit → Nat)

/-- Observe only the grant reply immediately after releasing one allocation.
The release may be a retry. Its own reply and the inventory are hidden. -/
public def afterRelease (s : S) (released : Allocation) (call : Call) : Result :=
  let next := step limit charge authorized eligible s (.release {released})
  (next.reserveGrant limit charge authorized eligible call.key call.operation call.request).1

/-- The pool is full before release. Apart from capacity, the fresh
submission would succeed in the state immediately after the release. -/
public structure ReleaseProbe (s : S) (released : Allocation) (call : Call)
    (assignment : Authorized.Assignment) : Prop where
  /-- No unit of capacity is free before the release. -/
  full : s.reservation.held.card = slots
  /-- The placement asks for exactly one previously unheld allocation. -/
  additional : ∃ a, call.request.descriptor.allocations = [a] ∧ a ∉ s.reservation.held
  /-- No receipt could answer this operation by replay. -/
  fresh : s.completion.records (call.key, call.operation) = none
  /-- The assignment comparison would succeed with this stamp. -/
  assigned : (s.completion.authority.assign call.key call.request.expected).1 = some assignment
  /-- Authorization and eligibility hold after the proposed release. -/
  permitted :
    let r := { s.reservation with held := s.reservation.held.erase released }
    let p := State.reservationProposal call.key call.request
    authorized r p ∧ eligible r p

/-- A fresh grant succeeds exactly when the release frees a slot. -/
public theorem afterRelease_eq (s : S) (released : Allocation) (call : Call)
    (assignment : Authorized.Assignment)
    (probe : ReleaseProbe slots authorized eligible s released call assignment) :
    afterRelease slots authorized eligible s released call =
      if released ∈ s.reservation.held then .grant (.recorded (.granted assignment))
      else .reservationRefused := by
  let next : S := { s with reservation.held := s.reservation.held.erase released }
  have fresh : next.completion.records (call.key, call.operation) = none := probe.fresh
  have fits : next.reservation.admissible limit charge authorized eligible
      (State.reservationProposal call.key call.request) ↔ released ∈ s.reservation.held := by
    obtain ⟨a, alloc, unused⟩ := probe.additional
    have unused' := Finset.notMem_mono (Finset.erase_subset released s.reservation.held) unused
    have size : (s.reservation.held.erase released).card + 1 ≤ slots ↔
        released ∈ s.reservation.held := by
      rw [← probe.full]
      by_cases mem : released ∈ s.reservation.held
      · have := Finset.card_pos.mpr ⟨released, mem⟩
        rw [Finset.card_erase_of_mem mem]
        exact iff_of_true (by omega) mem
      · simp [mem]
    obtain ⟨auth, elig⟩ := probe.permitted
    simp only [Reservation.State.admissible, next, auth, elig, true_and]
    simp [State.reservationProposal, alloc, Finset.disjoint_singleton_right, unused',
      Capacity.withinCapacity, Capacity.load, Finset.union_singleton, size]
  simp only [afterRelease, step, Finset.sdiff_singleton_eq_erase]
  split
  · exact (next.fresh_grant_iff limit charge authorized eligible call.key call.operation
      call.request assignment fresh).mpr ⟨fits.mpr ‹_›, probe.assigned⟩
  · have refused := mt (next.reservation.reserve_succeeds_iff limit charge authorized eligible
      (State.reservationProposal call.key call.request)).mp (mt fits.mp ‹_›)
    exact congrArg Prod.fst (next.reservation_refusal_unchanged limit charge authorized eligible
      call.key call.operation call.request fresh (Bool.eq_false_iff.mpr refused))

/-- On any set of safely releasable identities, these clients recover exactly
the held membership on that set. No release is justified by this test. -/
public theorem afterRelease_eq_iff (before after : S) (scope : Set Allocation)
    (call : Call) (assignment : Authorized.Assignment)
    (left : ∀ a ∈ scope, ReleaseProbe slots authorized eligible before a call assignment)
    (right : ∀ a ∈ scope, ReleaseProbe slots authorized eligible after a call assignment) :
    (∀ a ∈ scope, afterRelease slots authorized eligible before a call =
      afterRelease slots authorized eligible after a call) ↔
    ∀ a ∈ scope, (a ∈ before.reservation.held ↔ a ∈ after.reservation.held) := by
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [afterRelease_eq slots authorized eligible _ _ _ _ (left a ha),
      afterRelease_eq slots authorized eligible _ _ _ _ (right a ha)]
  split <;> split <;> simp_all only [not_true_eq_false, iff_self, reduceCtorEq,
    false_iff, true_iff]

/-- The full authority can refuse the exact pending call repeatedly without
changing the ledger or settling the caller. -/
public theorem ReleaseProbe.blocked {s : S} {released : Allocation} {call : Call}
    {assignment : Authorized.Assignment}
    (probe : ReleaseProbe slots authorized eligible s released call assignment) :
    let result := s.reserveGrant limit charge authorized eligible call.key call.operation call.request
    result = (.reservationRefused, s) ∧
      (GrantProposal.State.pending call).advance (.response call (some result.1)) =
        .pending call := by
  obtain ⟨a, alloc, unused⟩ := probe.additional
  have impossible : ¬ s.reservation.admissible limit charge authorized eligible
      (State.reservationProposal call.key call.request) := by
    simp [Reservation.State.admissible, State.reservationProposal, alloc,
      Capacity.withinCapacity, Capacity.load, Finset.union_singleton, unused, probe.full]
  have refused := mt (s.reservation.reserve_succeeds_iff limit charge authorized eligible
    (State.reservationProposal call.key call.request)).mp impossible
  have same := s.reservation_refusal_unchanged limit charge authorized eligible
    call.key call.operation call.request probe.fresh (Bool.eq_false_iff.mpr refused)
  exact ⟨same, by rw [same]; exact GrantProposal.State.reservation_refusal_keeps_pending call⟩

/-- Follow the pending call across a release and an immediate exact retry.
The freed unit changes hands and an immediate replay adds no charge.
A release on a stale allocation cannot give this observation. -/
public theorem ReleaseProbe.retry {s : S} {released : Allocation} {call : Call}
    {assignment : Authorized.Assignment}
    (probe : ReleaseProbe slots authorized eligible s released call assignment) :
    let refused := s.reserveGrant limit charge authorized eligible call.key call.operation call.request
    let pending := (GrantProposal.State.pending call).advance (.response call (some refused.1))
    let next := step limit charge authorized eligible refused.2 (.release {released})
    let result := next.reserveGrant limit charge authorized eligible call.key call.operation call.request
    pending.retry = some call ∧
    (released ∈ s.reservation.held ↔
      pending.advance (.response call (some result.1)) = .settled call (.granted assignment) ∧
      result.2.reservation.held = s.reservation.held.erase released ∪
        call.request.descriptor.allocations.toFinset ∧
      result.2.completion.pendingDispatch call.key =
        some ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩ ∧
      result.2.reserveGrant limit charge authorized eligible call.key call.operation call.request =
        result) := by
  intro refused pending next result
  obtain ⟨same, kept⟩ := probe.blocked slots authorized eligible
  have preserved : pending = .pending call := kept
  refine ⟨by rw [preserved]; rfl, ?_⟩
  have reply : result.1 = afterRelease slots authorized eligible s released call := by
    simp only [result, next, refused, same, afterRelease]
  rw [afterRelease_eq slots authorized eligible s released call assignment probe] at reply
  by_cases member : released ∈ s.reservation.held
  · rw [ite_eq_left member] at reply
    have fresh : next.completion.records (call.key, call.operation) = none := by
      simp only [next, step, refused, same]
      exact probe.fresh
    obtain ⟨updated, dispatch⟩ := next.fresh_grant_installs limit charge authorized eligible
      call.key call.operation call.request assignment fresh reply
    have admissible := ((next.fresh_grant_iff limit charge authorized eligible
      call.key call.operation call.request assignment fresh).mp reply).1
    have replay := next.retry_after_comparison limit charge authorized eligible call.key
      call.operation call.request fresh ((next.reservation.reserve_succeeds_iff limit charge
        authorized eligible _).mpr admissible)
    refine iff_of_true member ⟨?_, ?_, dispatch, replay⟩
    · rw [preserved, reply]; exact GrantProposal.State.recorded_response_settles _ _
    · exact (congrArg Reservation.State.held updated).trans
        (by simp only [next, step, refused, same, Finset.sdiff_singleton_eq_erase])
  · rw [ite_eq_right member] at reply
    refine iff_of_false member fun success => ?_
    have settled := success.1
    rw [preserved, reply, GrantProposal.State.reservation_refusal_keeps_pending] at settled
    contradiction

end Hydra.GrantAuthorization
