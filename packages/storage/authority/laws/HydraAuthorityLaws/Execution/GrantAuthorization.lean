module

public import HydraAuthority.AuthorityPromotion
public import HydraAuthority.CompletionJournal
public import HydraAuthority.WorkerExecution
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.ConcurrentGrants
public import HydraAuthorityLaws.Execution.SchedulerProgress
public import HydraSemantics.FencedCell
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.List.Induction
import all HydraAuthority.AuthorityPromotion
import all HydraAuthority.CompletionJournal
import all HydraAuthority.GrantProposal
import all HydraAuthority.WorkerExecution
import all HydraAuthorityLaws.Execution.GrantRecovery
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraAuthorityLaws.Execution.SchedulerProgress
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.Completion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.ReservedGrant

/-!
# Withdrawal, handoff, and authorization from fresh placement to recovery

Covers withdrawal and handoff of a journal authority, watching one exact
dispatch in a fixed reservation context across independent operations, and
protected assignment recovery for a shared pool. Binding execution identities,
retaining history, and making the start check atomic are adapter obligations.
-/

namespace Hydra.AuthorityHandoff

open Hydra.Semantics.FencedCell (Cell)

/-- Admission of new routes and operations arriving on previously issued routes. -/
public inductive Admission where
  /-- Issue routes and admit operations for the current epoch. -/
  | serving
  /-- Withhold new routes while cached routes can still admit operations. -/
  | draining
  /-- Neither a new route nor a cached route conveys admission. -/
  | fenced
  deriving DecidableEq

/-- One authority's journal and the availability of its route. -/
public structure State (Entry : Type*) where
  /-- The journal and its protected observation prefix. -/
  authority : AuthorityPromotion.State Entry
  /-- Where admission stands during a handoff. -/
  admission : Admission

namespace State

variable {Entry : Type*}

/-- The epoch available to a caller acquiring a route now. -/
public def route (state : State Entry) : Option Nat :=
  if state.admission = .serving then some state.authority.writer.epoch else none

/-- Admission rechecked at the committing resource for a previously routed
client. Fresh routing and admission of cached routes have distinct conditions. -/
public def CanUse (state : State Entry) (epoch : Nat) : Prop :=
  state.admission ≠ .fenced ∧ epoch = state.authority.writer.epoch

/-- An externally deliverable reply comes from an admitted applied snapshot. -/
public def CanAuthorize (state : State Entry) (epoch : Nat) (snapshot : List Entry) : Prop :=
  state.CanUse epoch ∧ state.authority.CanServe epoch snapshot

/-- Authorize delivery by protecting the observation while its epoch is admitted. -/
public def authorize (state : State Entry) (epoch : Nat) (snapshot : List Entry)
    (allowed : state.CanAuthorize epoch snapshot) : State Entry :=
  { state with authority := state.authority.protect epoch snapshot allowed.2 }

/-- Close the writer's admission and protect the final applied cut together.
The cut also covers earlier protected replies still in flight. -/
public def close (state : State Entry) (cut : List Entry)
    (allowed : state.authority.CanServe state.authority.writer.epoch cut) : State Entry :=
  ⟨state.authority.protect state.authority.writer.epoch cut allowed, .fenced⟩

/-- Open the new authority at the route publication point. -/
public def publish (state : State Entry) (candidate : Cell (List Entry))
    (allowed : state.authority.CanPromote candidate) : State Entry :=
  ⟨state.authority.promote candidate allowed, .serving⟩

/-- Histories of admission and journal effects. Candidate activation can be
private while the candidate has no authority to serve external operations. -/
public inductive Step : State Entry → State Entry → Prop where
  /-- Stop issuing routes before fencing existing clients. -/
  | withdraw (state : State Entry) (openRoute : state.admission = .serving) : Step state { state with admission := .draining }
  /-- Commit an append under the epoch checked at the effect. -/
  | append (state : State Entry) (epoch : Nat) (batch : List Entry) (allowed : state.CanUse epoch) :
      Step state { state with authority := state.authority.append epoch batch }
  /-- Protect an observation before releasing its reply. -/
  | authorize (state : State Entry) (epoch : Nat) (snapshot : List Entry) (allowed : state.CanAuthorize epoch snapshot) :
      Step state (state.authorize epoch snapshot allowed)
  /-- Close existing clients' admission at a cut that protects their replies. -/
  | close (state : State Entry) (draining : state.admission = .draining) (cut : List Entry)
      (allowed : state.authority.CanServe state.authority.writer.epoch cut) : Step state (state.close cut allowed)
  /-- Publish a newer, covering authority after old admission is closed. -/
  | publish (state : State Entry) (closed : state.admission = .fenced)
      (candidate : Cell (List Entry)) (allowed : state.authority.CanPromote candidate) : Step state (state.publish candidate allowed)

private theorem Step.refines {before after : State Entry} (step : Step before after) :
    Relation.ReflTransGen AuthorityPromotion.State.Step before.authority after.authority := by
  cases step with
  | withdraw => exact .refl
  | append e b _ => exact .single (.append _ e b)
  | authorize _ _ a => exact .single (.protect _ _ _ a.2)
  | close _ _ a => exact .single (.protect _ _ _ a)
  | publish _ _ a => exact .single (.promote _ _ a)

private theorem append_epoch (before : State Entry) (epoch : Nat) (batch : List Entry) (allowed : before.CanUse epoch) :
    (before.authority.append epoch batch).writer.epoch = before.authority.writer.epoch := by
  simp [AuthorityPromotion.State.append, Cell.publish, allowed.2]

/-- The epoch changes only in a publication from a fenced state. A
candidate does not acquire authority during private preparation. -/
public theorem Step.epoch_change_requires_publish {before after : State Entry} (step : Step before after)
    (changed : after.authority.writer.epoch ≠ before.authority.writer.epoch) :
    before.admission = .fenced ∧ after.route = some after.authority.writer.epoch := by
  cases step with
  | append epoch batch allowed => exact (changed (append_epoch before epoch batch allowed)).elim
  | publish closed => exact ⟨closed, rfl⟩
  | _ => exact (changed rfl).elim

/-- Forgetting routing admission gives a `MonotoneProjection` onto `AuthorityPromotion.State`. -/
public def projection : AuthorityPromotion.MonotoneProjection (State Entry) Entry where
  project := State.authority
  step := Step
  refines := Step.refines

/-- Forgetting routing admission gives an allowed history of the existing
journal authority. Withdrawal alone leaves that authority unchanged. -/
public theorem refines {before after : State Entry} (history : Relation.ReflTransGen Step before after) :
    Relation.ReflTransGen AuthorityPromotion.State.Step before.authority after.authority :=
  projection.project_steps history

private theorem Step.prior_admission {before after : State Entry} (step : Step before after)
    {epoch : Nat} (old : epoch ≤ before.authority.writer.epoch) (admitted : after.CanUse epoch) : before.CanUse epoch := by
  cases step with
  | withdraw openRoute => simpa [CanUse, openRoute] using admitted.2
  | append epoch' batch allowed => exact ⟨admitted.1, admitted.2.trans (append_epoch before epoch' batch allowed)⟩
  | authorize => exact admitted
  | close => exact False.elim (admitted.1 rfl)
  | publish _ _ allowed => exact (Nat.not_lt_of_ge old (admitted.2.symm ▸ allowed.1)).elim

/-- An epoch that was fenced cannot again commit or authorize replies in any
later handoff state, even though clients may keep its route. -/
public theorem cached_route_fenced {before after : State Entry} (closed : before.admission = .fenced)
    (history : Relation.ReflTransGen Step before after) : ¬ after.CanUse before.authority.writer.epoch := by
  induction history with
  | refl => exact fun admitted => admitted.1 closed
  | tail preceding step ih => exact fun admitted => ih (step.prior_admission (projection.preserves_of_steps preceding).1 admitted)

/-- If each entry up to the served snapshot projects to zero or more
legal transitions, so does the interval between any two of its prefixes. -/
public theorem steps_of_prefix {Model : Type*} {R : Model → Model → Prop} {view : List Entry → Model}
    {xs ys snapshot : List Entry} (valid : ∀ l e, l ++ [e] <+: snapshot → Relation.ReflTransGen R (view l) (view (l ++ [e])))
    (earlier : xs <+: ys) (later : ys <+: snapshot) : Relation.ReflTransGen R (view xs) (view ys) := by
  obtain ⟨rest, rfl⟩ := earlier
  induction rest using List.reverseRecOn with
  | nil => simp; exact .refl
  | append_singleton rest e ih => rw [← List.append_assoc] at later ⊢; exact (ih ((List.prefix_append _ _).trans later)).trans (valid _ e later)

/-- A reply authorized before handoff can arrive later. Every later
authoritative snapshot extends the observation authorized by that reply. -/
public theorem authorized_reply_survives {before after : State Entry} {epoch : Nat} {snapshot : List Entry}
    (allowed : before.CanAuthorize epoch snapshot) (history : Relation.ReflTransGen Step (before.authorize epoch snapshot allowed) after)
    {laterEpoch : Nat} {laterSnapshot : List Entry} (later : after.CanAuthorize laterEpoch laterSnapshot) : snapshot <+: laterSnapshot :=
  projection.served_prefix_of_steps history later.2

end State

private theorem served_prefix_of_handoff {Entry : Type*} {before after : State Entry} {epoch : Nat} {snapshot : List Entry}
    (path : Relation.ReflTransGen State.Step before after) (auth : after.CanAuthorize epoch snapshot) : before.authority.protectedLog <+: snapshot :=
  State.projection.served_prefix_of_steps path auth.2

open Completion GrantRecovery Filter

section Replay

variable {Operation Claimant Descriptor : Type*} [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]
local notation "Writer" => State (Journal.Command Operation Claimant Descriptor)
local notation "Log" => Journal Operation Claimant Descriptor
variable (key : Key) (operation : Operation) (request : Request Claimant Descriptor) (receipt : Receipt)

end Replay
end Hydra.AuthorityHandoff

namespace Hydra.GrantAuthorization

open Completion ReservedGrant WorkerExecution

/-- Authority operations during the watched interval. -/
public inductive Event (Call Allocation : Type*) where
  /-- A grant attempt with its exact arguments, including a possible retry. -/
  | grant (call : Call)
  /-- Remove the listed allocation identities from the counted set. -/
  | release (allocations : Finset Allocation)

variable {Allocation Context Operation Claimant Claim Work Resource Quantity : Type*} [DecidableEq Allocation]
local notation "S" => State Allocation Context Operation Claimant Claim Work
local notation "Call" => GrantProposal.Call Operation Claimant (Placement Allocation Claim Work)
local notation "Action" => Event Call Allocation

/-- Full historical binding and current pending dispatch, with every
allocation still held under the original charge context. -/
public def Live (context : Context) (call : Call) (assignment : Authorized.Assignment) (state : S) : Prop :=
  state.completion.records (call.key, call.operation) = some ⟨call.request, .granted assignment⟩ ∧
  state.completion.pendingDispatch call.key = some ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩ ∧
  state.reservation.context = context ∧ call.request.descriptor.allocations.toFinset ⊆ state.reservation.held

/-- Independent calls may compete for the same resources. Releases must
leave every watched allocation untouched, even if its name is later reused. -/
public def Independent (call : Call) : Action → Prop
  | .grant other => call.key ≠ other.key ∨ other = call
  | .release removed => Disjoint call.request.descriptor.allocations.toFinset removed

variable [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Claim] [DecidableEq Work]

private theorem dispatch_other_key (s : S) (call other : Call) (different : call.key ≠ other.key) :
    (s.completion.grant other.key other.operation other.request).2.pendingDispatch call.key = s.completion.pendingDispatch call.key := by
  cases fresh : s.completion.records (other.key, other.operation) with
  | some _ => simp [GrantRecovery.StateOf.grant, fresh]
  | none =>
    have auth := GrantRecovery.State.authority_assign_entry s.completion.authority other.key call.key other.request.expected
    have pairs : ∀ op, (call.key, op) ≠ (other.key, other.operation) := fun _ h => different (congrArg Prod.fst h)
    simp [GrantRecovery.StateOf.grant, fresh, GrantRecovery.StateOf.remember, Prod.map, GrantRecovery.StateOf.pendingDispatch,
      GrantRecovery.StateOf.currentRecord, auth, Semantics.WithReceipts.updateKey, pairs, ite_apply, different]

section StepLaws

variable [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]
  (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
  (authorized eligible : Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorized] [DecidableRel eligible]

/-- A new successful grant cannot charge a watched allocation again.
Receipt replay is intentionally excluded by the freshness premise. -/
public theorem Live.fresh_disjoint {context : Context} {call other : Call} {assignment next : Authorized.Assignment} {s : S}
    (live : Live context call assignment s) (fresh : s.completion.records (other.key, other.operation) = none)
    (granted : (s.reserveGrant limit charge authorized eligible other.key other.operation other.request).1 = .grant (.recorded (.granted next))) :
    Disjoint call.request.descriptor.allocations.toFinset other.request.descriptor.allocations.toFinset :=
  ((s.fresh_grant_iff limit charge authorized eligible other.key other.operation other.request next fresh).mp granted).1.2.1.mono_left live.2.2.2

/-- Apply the actual grant transition, or forget released holds. -/
public def step (s : S) : Action → S
  | .grant other => (s.reserveGrant limit charge authorized eligible other.key other.operation other.request).2
  | .release removed => { s with reservation.held := s.reservation.held \ removed }

private theorem records_advance (s : S) (other : Call) :
    Relation.ReflTransGen GrantRecovery.State.Step s.completion (step limit charge authorized eligible s (.grant other)).completion := by
  simp only [step, State.reserveGrant]
  split <;> first | exact .refl | (split <;> first | (split <;> exact .single (.grant ..)) | exact .refl)

private theorem step_preserves_live {context : Context} {call : Call} {assignment : Authorized.Assignment} {s : S}
    (live : Live context call assignment s) (event : Action) (independent : Independent call event) :
    Live context call assignment (step limit charge authorized eligible s event) := by
  obtain ⟨record, dispatch, unchanged, held⟩ := live
  cases event with
  | release removed => exact ⟨record, dispatch, unchanged, fun _ m => Finset.mem_sdiff.mpr ⟨held m, Finset.disjoint_left.mp independent m⟩⟩
  | grant other =>
    rcases independent with different | rfl
    · have records := GrantRecovery.State.records_survive_steps (records_advance limit charge authorized eligible s other) record
      have current := (dispatch_other_key s call other different).trans dispatch
      simp only [step, State.reserveGrant] at records ⊢; split
      · exact ⟨record, dispatch, unchanged, held⟩
      · split
        · rename_i fits; split
          · have hres := s.reservation.reserve_state_of_success limit charge authorized eligible _ fits
            exact ⟨by simpa [State.reserveGrant, *] using records, current, by rw [hres]; exact unchanged, by rw [hres]; exact held.trans Finset.subset_union_left⟩
          · exact ⟨by simpa [State.reserveGrant, *] using records, current, unchanged, held⟩
        · exact ⟨record, dispatch, unchanged, held⟩
    · simp only [step]; rw [s.replay limit charge authorized eligible _ _ _ _ record]; exact ⟨record, dispatch, unchanged, held⟩

/-- A fresh comparison installs all requested holds. Independent operations
retain their identities and charge context together with the exact dispatch
and receipt. The same statement applies to every prefix of this history. -/
public theorem live_through_history (s : S) (call : Call) (assignment : Authorized.Assignment) (events : List Action)
    (fresh : s.completion.records (call.key, call.operation) = none)
    (granted : (s.reserveGrant limit charge authorized eligible call.key call.operation call.request).1 = .grant (.recorded (.granted assignment)))
    (safe : ∀ event ∈ events, Independent call event) :
    Live s.reservation.context call assignment (events.foldl (step limit charge authorized eligible) (step limit charge authorized eligible s (.grant call))) := by
  obtain ⟨reservation, dispatch⟩ := s.fresh_grant_installs limit charge authorized eligible call.key call.operation call.request assignment fresh granted
  have fg := (s.fresh_grant_iff limit charge authorized eligible call.key call.operation call.request assignment fresh).mp granted
  have retained := (s.reservation.reserve_succeeds_iff limit charge authorized eligible _).mpr fg.1
  have compared := congrArg Prod.fst (s.completion.fresh_grant_refines call.key call.operation call.request fresh); dsimp only at compared
  refine List.foldlRecOn (motive := Live s.reservation.context call assignment) events _ ?_
    (fun _ live event member => step_preserves_live limit charge authorized eligible live event (safe event member))
  exact ⟨by simp [step, State.reserveGrant, fresh, retained, compared, s.completion.fresh_grant_record call.key call.operation call.request fresh, fg.2],
    dispatch, by simp [step, reservation], by simp only [step, reservation]; exact Finset.subset_union_right⟩

/-- Conservative start check for one execution identity. It consumes a
pending permission only after checking the original fresh grant and the
entire interval. Empty placement lists cannot authorize a charged start. -/
public noncomputable def start (s : S) (call : Call) (assignment : Authorized.Assignment) (events : List Action) (phase : Phase) : StartResult × Phase := by
  classical
  exact if s.completion.records (call.key, call.operation) = none ∧
      (s.reserveGrant limit charge authorized eligible call.key call.operation call.request).1 = .grant (.recorded (.granted assignment)) ∧
      call.request.descriptor.allocations ≠ [] ∧ ∀ event ∈ events, Independent call event
    then phase.start else (.unavailable, phase)

open SchedulerProgress (Contact Follows Ready cycle)

end StepLaws

section History

open ConcurrentGrants

/-- Equal policy context and charges by allocation identity throughout the pool,
and equal current entries and grant lookup answers on the tested generations. -/
public structure Matches (scope : Set Key) (s t : S) : Prop where
  /-- Includes all held allocations, even those of other generations. -/
  pool : s.reservation = t.reservation
  /-- The current completion entry includes the assignment stamp. -/
  entries : ∀ k ∈ scope, s.completion.authority k = t.completion.authority k
  /-- Every supplied request must recover the same answer, including absence. -/
  receipts : ∀ k ∈ scope, ∀ op req, s.completion.lookupGrantReceipt k op req = t.completion.lookupGrantReceipt k op req

variable [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]
  (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
  (authorized eligible : Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorized] [DecidableRel eligible]

/-- A grant uses the atomic comparison and reservation. A settlement releases
exactly one allocation, reporting whether it was held. The caller is responsible
for establishing quiescence before a release. -/
@[expose] public def effect (s : S) : Call ⊕ Allocation → (Result ⊕ Bool) × S
  | .inl call => (grant limit charge authorized eligible s call).map Sum.inl id
  | .inr a => (.inr (decide (a ∈ s.reservation.held)), step limit charge authorized eligible s (.release {a}))

/-- Restrict grant attempts to the covered generations. Settlement always
addresses the common pool by allocation identity. -/
@[expose] public def covered (scope : Set Key) : Call ⊕ Allocation → Prop
  | .inl call => call.key ∈ scope
  | .inr _ => True

local notation "execute" => effect limit charge authorized eligible
local notation "Trace" => List (Invocation (Call ⊕ Allocation) (Result ⊕ Bool))

end History

section ReleaseAndHandoff

variable (slots : Nat) (authorized eligible : Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorized] [DecidableRel eligible]
local notation "limit" => (fun (_ : Context) (_ : Unit) => slots)
local notation "charge" => (fun (_ : Context) (_ : Allocation) (_ : Unit) => 1 : Context → Allocation → Unit → Nat)
local notation "Writer" => AuthorityHandoff.State Action
local notation "applyEvent" => step limit charge authorized eligible

/-- Observe only the grant reply immediately after releasing one allocation.
The release may be a retry. Its own reply and the inventory are hidden. -/
public def afterRelease (s : S) (released : Allocation) (call : Call) : Result :=
  (step limit charge authorized eligible s (.release {released}) |>.reserveGrant limit charge authorized eligible call.key call.operation call.request).1

/-- The pool is full before release. Apart from capacity, the fresh
submission would succeed in the state immediately after the release. -/
public structure ReleaseProbe (s : S) (released : Allocation) (call : Call) (assignment : Authorized.Assignment) : Prop where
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
private theorem afterRelease_eq (s : S) (released : Allocation) (call : Call) (assignment : Authorized.Assignment)
    (probe : ReleaseProbe slots authorized eligible s released call assignment) :
    afterRelease slots authorized eligible s released call =
      if released ∈ s.reservation.held then .grant (.recorded (.granted assignment)) else .reservationRefused := by
  let next : S := { s with reservation.held := s.reservation.held.erase released }
  have fits : next.reservation.admissible limit charge authorized eligible (State.reservationProposal call.key call.request) ↔ released ∈ s.reservation.held := by
    obtain ⟨a, alloc, unused⟩ := probe.additional
    have size : (s.reservation.held.erase released).card + 1 ≤ slots ↔ released ∈ s.reservation.held := by
      rw [← probe.full]; by_cases mem : released ∈ s.reservation.held
      · have := Finset.card_pos.mpr ⟨released, mem⟩; rw [Finset.card_erase_of_mem mem]; exact iff_of_true (by omega) mem
      · simp [mem]
    obtain ⟨auth, elig⟩ := probe.permitted; simp only [Reservation.State.admissible, next, auth, elig, true_and]
    simp [State.reservationProposal, alloc, Finset.disjoint_singleton_right,
      Finset.notMem_mono (Finset.erase_subset released s.reservation.held) unused, Capacity.withinCapacity, Capacity.load, Finset.union_singleton, size]
  simp only [afterRelease, step, Finset.sdiff_singleton_eq_erase]; split
  · exact (next.fresh_grant_iff limit charge authorized eligible call.key call.operation call.request assignment probe.fresh).mpr ⟨fits.mpr ‹_›, probe.assigned⟩
  · have refused := mt (next.reservation.reserve_succeeds_iff limit charge authorized eligible _).mp (mt fits.mp ‹_›)
    exact congrArg Prod.fst (next.reservation_refusal_unchanged limit charge authorized eligible call.key call.operation call.request probe.fresh (Bool.eq_false_iff.mpr refused))

/-- The full authority can refuse the exact pending call repeatedly without
changing the ledger or settling the caller. -/
public theorem ReleaseProbe.blocked {s : S} {released : Allocation} {call : Call} {assignment : Authorized.Assignment}
    (probe : ReleaseProbe slots authorized eligible s released call assignment) :
    let result := s.reserveGrant limit charge authorized eligible call.key call.operation call.request
    result = (.reservationRefused, s) ∧ (GrantProposal.State.pending call).advance (.response call (some result.1)) = .pending call := by
  obtain ⟨a, alloc, unused⟩ := probe.additional
  have impossible : ¬ s.reservation.admissible limit charge authorized eligible (State.reservationProposal call.key call.request) := by
    simp [Reservation.State.admissible, State.reservationProposal, alloc, Capacity.withinCapacity, Capacity.load, Finset.union_singleton, unused, probe.full]
  have same := s.reservation_refusal_unchanged limit charge authorized eligible call.key call.operation call.request
    probe.fresh (Bool.eq_false_iff.mpr (mt (s.reservation.reserve_succeeds_iff limit charge authorized eligible _).mp impossible))
  exact ⟨same, by rw [same]; exact GrantProposal.State.reservation_refusal_keeps_pending call⟩

/-- Follow the pending call across a release and an immediate exact retry.
The freed unit changes hands and an immediate replay adds no charge.
A release on a stale allocation cannot give this observation. -/
public theorem ReleaseProbe.retry {s : S} {released : Allocation} {call : Call} {assignment : Authorized.Assignment}
    (probe : ReleaseProbe slots authorized eligible s released call assignment) :
    let refused := s.reserveGrant limit charge authorized eligible call.key call.operation call.request
    let pending := (GrantProposal.State.pending call).advance (.response call (some refused.1))
    let next := step limit charge authorized eligible refused.2 (.release {released})
    let result := next.reserveGrant limit charge authorized eligible call.key call.operation call.request
    pending.retry = some call ∧
    (released ∈ s.reservation.held ↔ pending.advance (.response call (some result.1)) = .settled call (.granted assignment) ∧
      result.2.reservation.held = s.reservation.held.erase released ∪ call.request.descriptor.allocations.toFinset ∧
      result.2.completion.pendingDispatch call.key = some ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩ ∧
      result.2.reserveGrant limit charge authorized eligible call.key call.operation call.request = result) := by
  intro refused pending next result
  obtain ⟨same, kept⟩ := probe.blocked slots authorized eligible
  have preserved : pending = .pending call := kept
  have reply : result.1 = afterRelease slots authorized eligible s released call := by simp only [result, next, refused, same, afterRelease]
  rw [afterRelease_eq slots authorized eligible s released call assignment probe] at reply
  refine ⟨by rw [preserved]; rfl, ?_⟩
  by_cases member : released ∈ s.reservation.held
  · rw [ite_eq_left member] at reply
    have fresh : next.completion.records (call.key, call.operation) = none := by simp [next, step, refused, same, probe.fresh]
    obtain ⟨updated, dispatch⟩ := next.fresh_grant_installs limit charge authorized eligible call.key call.operation call.request assignment fresh reply
    have admissible := ((next.fresh_grant_iff limit charge authorized eligible call.key call.operation call.request assignment fresh).mp reply).1
    exact iff_of_true member ⟨by rw [preserved, reply]; exact GrantProposal.State.recorded_response_settles _ _,
      (congrArg Reservation.State.held updated).trans (by simp [next, step, refused, same, Finset.sdiff_singleton_eq_erase]),
      dispatch, next.retry_after_comparison limit charge authorized eligible call.key call.operation call.request fresh
        ((next.reservation.reserve_succeeds_iff limit charge authorized eligible _).mpr admissible)⟩
  · rw [ite_eq_right member] at reply
    exact iff_of_false member fun hs => by have h := hs.1; rw [preserved, reply, GrantProposal.State.reservation_refusal_keeps_pending] at h; contradiction

end ReleaseAndHandoff
end Hydra.GrantAuthorization

namespace Hydra.GrantAuthorization.Recovery

open Hydra.Completion Hydra.Completion.GrantRecovery ConcurrentGrants InvocationHistory Relation

public abbrev Call (Op WorkerId Descriptor : Type) := GrantProposal.Call Op WorkerId Descriptor
public abbrev Work (Op WorkerId Descriptor : Type) := Dispatch Op WorkerId Descriptor

/-- Release concerns one generation and assignment. Superseded work can
still hold a slot until the caller has evidence for settlement. -/
public structure Pool (Op WorkerId Descriptor : Type) where
  /-- The immutable comparisons and current decision authority. -/
  ledger : State Op WorkerId Descriptor
  /-- Every outstanding charge, including older generations. -/
  held : Finset (Key × Authorized.Assignment)

/-- Calls sharing one protected history. -/
public inductive Command (Op WorkerId Descriptor : Type) where
  /-- Register a generation without taking a slot. -/
  | reserve (k : Key)
  /-- Attempt an assignment or recover a recorded comparison. -/
  | grant (c : Call Op WorkerId Descriptor)
  /-- Observe the original comparison without submitting it. -/
  | lookup (c : Call Op WorkerId Descriptor)
  /-- Read currently dispatchable work. -/
  | dispatch (k : Key)
  /-- Release one allocation, without revoking its grant record. -/
  | release (k : Key) (a : Authorized.Assignment)
  /-- Guard an outcome by assignment and authenticated worker. -/
  | resolve (k : Key) (who : WorkerId) (a : Authorized.Assignment) (d : Outcome)

/-- Definitive replies. Transport loss is represented by an unanswered invocation. -/
public inductive Answer (Op WorkerId Descriptor : Type) where
  /-- Registration returned. -/
  | reserved
  /-- A reservation refusal or response from the grant comparison. -/
  | grant (r : ReservedGrant.Result)
  /-- The observed receipt, mismatch or absence of a record. -/
  | lookup (r : Option Result)
  /-- The held current assignment, when available. -/
  | dispatch (work : Option (Work Op WorkerId Descriptor))
  /-- Whether this call released a live allocation. -/
  | released (removed : Bool)
  /-- The decision authority’s response to the proposed outcome. -/
  | resolved (r : Authorized.ResolveResult)

section PoolOps

variable {Op WorkerId Descriptor : Type}

/-- A new pool with no registered work or held slots. -/
public def empty : Pool Op WorkerId Descriptor := ⟨.empty, ∅⟩

/-- Join the pending generation to its winning operation. Read the
assignment from that recorded row and check its hold at the same cut.
For a store without capacity filtering take the constantly true test. -/
public def available (ledger : State Op WorkerId Descriptor)
    (held : Key → Authorized.Assignment → Bool) (k : Key) : Option (Dispatch Op WorkerId Descriptor) :=
  match ledger.authority.read k, ledger.currentRecord k with
  | .pending, some (op, ⟨req, .granted a⟩) => if held k a then some ⟨op, req.claimant, a, req.descriptor⟩ else none
  | _, _ => none

/-- In a unit-slot pool the same recovery supplies the held set. -/
public def dispatch (s : Pool Op WorkerId Descriptor) (k : Key) : Option (Work Op WorkerId Descriptor) :=
  available s.ledger (fun key stamp => decide ((key, stamp) ∈ s.held)) k

variable [DecidableEq Op] [DecidableEq WorkerId] [DecidableEq Descriptor]

/-- Check the exact proposal against the stored comparison. -/
public def lookup (s : Pool Op WorkerId Descriptor) (c : Call Op WorkerId Descriptor) :=
  s.ledger.lookupGrantReceipt c.key c.operation c.request

/-- Recover first, including when full. Only an unrecorded operation
competes for a new slot. A refused comparison takes none. -/
public def submit (slots : Nat) (s : Pool Op WorkerId Descriptor) (c : Call Op WorkerId Descriptor) :
    ReservedGrant.Result × Pool Op WorkerId Descriptor :=
  match lookup s c with
  | some r => (.grant r, s)
  | none =>
    if s.held.card < slots then
      let g := s.ledger.grant c.key c.operation c.request
      (.grant g.1, ⟨g.2, match g.1 with | .recorded (.granted a) => insert (c.key, a) s.held | _ => s.held⟩)
    else (.reservationRefused, s)

/-- Atomic effects of the pool interface. -/
public def step (slots : Nat) (s : Pool Op WorkerId Descriptor) :
    Command Op WorkerId Descriptor → Answer Op WorkerId Descriptor × Pool Op WorkerId Descriptor
  | .reserve k => (.reserved, {s with ledger := s.ledger.reserve k})
  | .grant c => (submit slots s c).map .grant id
  | .lookup c => (.lookup (lookup s c), s)
  | .dispatch k => (.dispatch (dispatch s k), s)
  | .release k a => (.released (decide ((k, a) ∈ s.held)), {s with held := s.held.erase (k, a)})
  | .resolve k who a d => (s.ledger.resolve k who a d).map .resolved fun t => {s with ledger := t}

/-- Recover the state from the ordered commands of this pool. -/
public def run (slots : Nat) (log : List (Command Op WorkerId Descriptor)) : Pool Op WorkerId Descriptor :=
  log.foldl (fun s c => (step slots s c).2) empty

variable {slots : Nat} {s : Pool Op WorkerId Descriptor} {c : Call Op WorkerId Descriptor} {r : Receipt}

private theorem advance (s : Pool Op WorkerId Descriptor) (cmd : Command Op WorkerId Descriptor) :
    ReflTransGen State.Step s.ledger (step slots s cmd).2.ledger := by
  cases cmd with
  | reserve => exact .single (.reserve ..)
  | resolve => exact .single (.resolve ..)
  | grant c => simp only [step, submit, Prod.map, id_eq]; split <;> first | exact .refl | (split <;> first | exact .single (.grant ..) | exact .refl)
  | _ => exact .refl

private theorem extends_log (pre post : List (Command Op WorkerId Descriptor)) :
    ReflTransGen State.Step (run slots pre).ledger (run slots (pre ++ post)).ledger := by
  induction post using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton xs cmd ih => simpa only [run, List.foldl_append, List.foldl_cons, List.foldl_nil] using ih.trans (advance (slots := slots) (run slots (pre ++ xs)) cmd)

private theorem reached (slots : Nat) (log : List (Command Op WorkerId Descriptor)) :
    ReflTransGen State.Step .empty (run slots log).ledger :=
  extends_log (slots := slots) [] log

/-- Recover the descriptor of the current assignment, and only while
that exact assignment passes the hold test. -/
private theorem available_iff {ledger : State Op WorkerId Descriptor} (path : ReflTransGen State.Step .empty ledger)
    (held : Key → Authorized.Assignment → Bool) (k : Key) (w : Dispatch Op WorkerId Descriptor) :
    available ledger held k = some w ↔ ledger.pendingDispatch k = some w ∧ held k w.assignment = true := by
  cases authority : ledger.authority k with
  | unknown | terminal => simp [available, Authorized.StateOf.read, Authorized.StateOf.history, HistoryOf.read, authority, Authorized.EntryOf.observe, StateOf.pendingDispatch]
  | pending current =>
    cases row : ledger.currentRecord k with
    | none => simp [available, row, StateOf.pendingDispatch]
    | some pair =>
      obtain ⟨op, req, receipt⟩ := pair
      cases receipt with
      | rejected => cases current <;> simp [available, row, StateOf.pendingDispatch, authority]
      | granted a =>
        have stamp := (State.assigned_iff path k a).mpr (by
          unfold State.currentRecord StateOf.currentRecord at row; split at row
          · contradiction
          · next found => simp at row; obtain ⟨stored, rfl⟩ := row; exact ⟨_, _, found, stored⟩)
        simp [authority, Authorized.EntryOf.assignment] at stamp; subst current
        simp [available, Authorized.StateOf.read, Authorized.StateOf.history, HistoryOf.read, authority, Authorized.EntryOf.observe, row, StateOf.pendingDispatch]
        exact ⟨by rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩, by rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩⟩

/-- Once replaced, a dispatch cannot pass a fresh current-authority check
at any later cut, even if the old worker is still draining and charged. -/
public theorem replaced {before after : State Op WorkerId Descriptor} {k : Key} {old : Dispatch Op WorkerId Descriptor}
    {newer : Authorized.Assignment} (initial : ReflTransGen State.Step .empty before)
    (observed : (before.authority k).assignment = some newer) (advanced : old.assignment < newer)
    (path : ReflTransGen State.Step before after) (held : Key → Authorized.Assignment → Bool) : available after held k ≠ some old := by
  intro returned
  have pending := (available_iff (initial.trans path) held k old).mp returned
  have bound := Authorized.State.assignmentCount_le_of_steps (State.authority_steps path) k
  simp only [Authorized.StateOf.assignmentCount, State.pending_dispatch_authority _ _ pending.1] at bound
  change (before.authority k).assignment.elim 0 Nat.succ ≤ old.assignment + 1 at bound
  rw [observed] at bound; exact Nat.not_le_of_gt advanced (Nat.le_of_succ_le_succ bound)

/-- Exactly the latest pending assignment while its own hold is live.
The authority status and winning record can only be joined this way
because every transition preserves their common assignment. -/
public theorem dispatch_iff {log : List (Command Op WorkerId Descriptor)} {k : Key} {w : Work Op WorkerId Descriptor} :
    let s := run slots log; dispatch s k = some w ↔ s.ledger.pendingDispatch k = some w ∧ (k, w.assignment) ∈ s.held := by
  simpa [dispatch] using available_iff (reached slots log) (fun key stamp => decide ((key, stamp) ∈ (run slots log).held)) k w

/-- A pending stamp suffices to reconstruct its full grant. The unit
pool derives eligibility from all grants and releases through the cut. -/
public theorem current_iff (slots : Nat) (log : List (Command Op WorkerId Descriptor)) (k : Key) :
    let s := run slots log; (dispatch s k).isSome ↔ ∃ a, s.ledger.authority k = .pending (some a) ∧ (k, a) ∈ s.held := by
  dsimp only; rw [Option.isSome_iff_exists]; constructor
  · rintro ⟨w, found⟩; obtain ⟨pending, held⟩ := dispatch_iff.mp found; exact ⟨_, State.pending_dispatch_authority _ _ pending, held⟩
  · rintro ⟨a, assigned, held⟩; obtain ⟨op, req, _, now⟩ := State.pending_dispatch_of_steps (reached slots log) k a assigned
    exact ⟨⟨op, req.claimant, a, req.descriptor⟩, dispatch_iff.mpr ⟨now, held⟩⟩

/-- Only a previously recorded comparison returns a receipt and leaves
the entire state unchanged. Equality of reply values alone is weaker. -/
public theorem replay_iff : submit slots s c = (.grant (.recorded r), s) ↔ lookup s c = some (.recorded r) := by
  unfold submit; split
  · simp_all
  · next absent =>
    split
    · refine ⟨fun eq => ?_, by simp [absent]⟩
      have fresh := (State.lookupGrantReceipt_eq_none_iff ..).mp absent
      have stored := s.ledger.fresh_grant_record c.key c.operation c.request fresh
      have eqL : (s.ledger.grant c.key c.operation c.request).2 = s.ledger :=
        congrArg (fun p : ReservedGrant.Result × Pool Op WorkerId Descriptor => p.2.ledger) eq
      rw [eqL, fresh] at stored; contradiction
    · simp [absent]

public abbrev Visit (Op WorkerId Descriptor : Type) :=
  Invocation (Command Op WorkerId Descriptor) (Answer Op WorkerId Descriptor)

private theorem at_visit {pre post : List (Visit Op WorkerId Descriptor)} {i : Visit Op WorkerId Descriptor}
    (ok : Agrees (step slots) s (pre ++ i :: post)) :
    ∀ reply ∈ i.reply, (step slots ((pre.map Invocation.call).foldl (fun t cmd => (step slots t cmd).2) s) i.call).1 = reply.2 := by
  induction pre generalizing s with | nil => exact ok.1 | cons _ _ ih => exact ih ok.2

omit [DecidableEq Op] in
private theorem exact_record (seen : lookup s c = some (.recorded r)) : s.ledger.records (c.key, c.operation) = some ⟨c.request, r⟩ := by
  unfold lookup State.lookupGrantReceipt StateOf.lookupGrantReceipt Record.classify at seen
  obtain ⟨⟨request, result⟩, stored, h⟩ := Option.map_eq_some_iff.mp seen
  split at h
  · contradiction
  · split at h
    · cases h; simp_all
    · contradiction

local notation "Writer" => AuthorityHandoff.State (Command Op WorkerId Descriptor)

private theorem preserved {pre : List (Command Op WorkerId Descriptor)} (seen : lookup (run slots pre) c = some (.recorded r))
    (post : List (Command Op WorkerId Descriptor)) :
    lookup (run slots (pre ++ post)) c = some (.recorded r) :=
  State.lookupGrantReceipt_survives_steps (extends_log pre post) _ _ _ seen

private theorem preserved_at_handoff {before after : Writer} {epoch : Nat} {snapshot : List (Command Op WorkerId Descriptor)}
    (seen : lookup (run slots before.authority.protectedLog) c = some (.recorded r))
    (path : ReflTransGen AuthorityHandoff.State.Step before after) (auth : after.CanAuthorize epoch snapshot) :
    lookup (run slots snapshot) c = some (.recorded r) := by
  obtain ⟨post, eq⟩ := AuthorityHandoff.served_prefix_of_handoff path auth; rw [← eq]; exact preserved seen post

/-- Locate each answered continuation call in the same explaining
order. At its own position, a replay preserves the entire pool, while a
dispatch read observes the current assignment and hold in that snapshot.
The prefix and suffix may contain unanswered effects. -/
public theorem served {before after : Writer} {epoch : Nat} {snapshot : List (Command Op WorkerId Descriptor)}
    {calls later : List (Visit Op WorkerId Descriptor)}
    (initial : Explains (step slots) empty calls before.authority.protectedLog)
    (path : ReflTransGen AuthorityHandoff.State.Step before after) (auth : after.CanAuthorize epoch snapshot)
    (suffix : Explains (step slots) (run slots before.authority.protectedLog) later (snapshot.drop before.authority.protectedLog.length))
    (distinct : (calls.map Invocation.start).Disjoint (later.map Invocation.start))
    (compatible : ∀ i ∈ calls, ∀ j ∈ later, ∀ reply ∈ j.reply, i.start ≤ reply.1) :
    ∃ first order, Schedule later order ∧ before.authority.protectedLog ++ order.map Invocation.call = snapshot ∧
      first.map Invocation.call = before.authority.protectedLog ∧ Schedule (calls ++ later) (first ++ order) ∧
      Agrees (step slots) empty (first ++ order) ∧
      ∀ i ∈ later, ∀ answer ∈ i.reply, ∃ pre post, order = pre ++ i :: post ∧
        let s := run slots (before.authority.protectedLog ++ pre.map Invocation.call)
        (step slots s i.call).1 = answer.2 ∧
        (∀ c r, i.call = .grant c → lookup (run slots before.authority.protectedLog) c = some (.recorded r) →
          answer.2 = .grant (.grant (.recorded r)) ∧ (step slots s i.call).2 = s) ∧
        (∀ k w, i.call = .dispatch k → (answer.2 = .dispatch (some w) ↔ s.ledger.pendingDispatch k = some w ∧ (k, w.assignment) ∈ s.held)) := by
  obtain ⟨extra, rfl⟩ := AuthorityHandoff.served_prefix_of_handoff path auth
  rw [List.drop_left] at suffix; obtain ⟨order, schedule, agrees, rfl⟩ := suffix; obtain ⟨first, ordered, valid, same⟩ := initial
  refine ⟨first, order, schedule, rfl, same, schedule_append ordered schedule distinct compatible,
    agrees_append valid (by rw [← same, run, List.foldl_map] at agrees; exact agrees), fun i mem answer got => ?_⟩
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem (schedule.occurrences.2.2 i mem (Option.isSome_iff_exists.mpr ⟨answer, got⟩))
  refine ⟨pre, post, rfl, ?_⟩; intro s
  have seen : (step slots s i.call).1 = answer.2 := by simpa only [s, run, List.foldl_append] using at_visit agrees answer got
  refine ⟨seen, fun c r call recorded => ?_, fun k w call => ?_⟩
  · have replay : submit slots s c = (.grant (.recorded r), s) := replay_iff.mpr (preserved recorded _)
    rw [← seen, call]; simp [step, replay]
  · rw [← seen, call]; simp only [step, Answer.dispatch.injEq]; exact dispatch_iff

/-- A different current assignment prevents dispatch of the old work,
even if its original slot remains charged. -/
public theorem superseded {log : List (Command Op WorkerId Descriptor)} {k : Key} {w : Work Op WorkerId Descriptor}
    (replaced : (run slots log).ledger.authority k ≠ .pending (some w.assignment)) : dispatch (run slots log) k ≠ some w :=
  fun sent => replaced (State.pending_dispatch_authority _ _ (dispatch_iff.mp sent).1)

/-- A reservation refusal before the comparison leaves this operation
unrecorded. With room, a fresh comparison creates an immutable result,
including a rejected comparison. Only success adds a hold. -/
public theorem fresh (missing : lookup s c = none) :
    let comparison := (s.ledger.authority.assign c.key c.request.expected).1; let result := submit slots s c
    if s.held.card < slots then
      result.1 = .grant (.recorded (comparison.elim .rejected .granted)) ∧
      lookup result.2 c = some (.recorded (comparison.elim .rejected .granted)) ∧
      result.2.held = comparison.elim s.held (fun a => insert (c.key, a) s.held) ∧
      ∀ a, comparison = some a → result.2.ledger.pendingDispatch c.key = some ⟨c.operation, c.request.claimant, a, c.request.descriptor⟩
    else result = (.reservationRefused, s) := by
  intro comparison result
  have unrecorded := (State.lookupGrantReceipt_eq_none_iff ..).mp missing
  have stored := s.ledger.fresh_grant_record c.key c.operation c.request unrecorded
  have reply : (s.ledger.grant c.key c.operation c.request).1 = .recorded (comparison.elim .rejected .granted) :=
    congrArg Prod.fst (s.ledger.fresh_grant_refines c.key c.operation c.request unrecorded)
  split
  · next room => simp only [result, submit, missing, ite_eq_left room, reply]; exact ⟨trivial, State.lookupGrantReceipt_recorded _ _ _ _ _ stored,
      by cases comparison <;> rfl, fun a eq => s.ledger.fresh_grant_dispatch c.key c.operation c.request a unrecorded eq⟩
  · next full => simp [result, submit, missing, full]

/-- The caller recovers the exact preparation after any unsettled trace.
At a protected serving snapshot it settles with the original comparison.
Reusing the operation under another authenticated claimant or changing
the request cannot recover that receipt, even in a full pool. -/
public theorem caller {before after : Writer} {epoch : Nat} {snapshot : List (Command Op WorkerId Descriptor)}
    (seen : lookup (run slots before.authority.protectedLog) c = some (.recorded r))
    (path : ReflTransGen AuthorityHandoff.State.Step before after) (auth : after.CanAuthorize epoch snapshot)
    (events : List (GrantProposal.Event Op WorkerId Descriptor))
    (unknown : (events.foldl GrantProposal.State.advance (.pending c)).receipt = none) :
    let s := run slots snapshot; let localState := events.foldl GrantProposal.State.advance (.pending c)
    localState.retry = some c ∧ submit slots s c = (.grant (.recorded r), s) ∧
    localState.advance (.response c (some (submit slots s c).1)) = .settled c r ∧
    ∀ request, request ≠ c.request →
      submit slots s {c with request} = (.grant (if request.claimant = c.request.claimant then .conflict else .claimantMismatch), s) := by
  intro s localState
  have kept : lookup s c = some (.recorded r) := preserved_at_handoff seen path auth
  have pending : localState.retry = some c := GrantProposal.State.retry_after_unsettled_history c events unknown
  have replay := (replay_iff (slots := slots)).mpr kept
  refine ⟨pending, replay, ?_, fun request different => ?_⟩
  · have original : localState = .pending c := by cases h : localState <;> simp_all [GrantProposal.State.retry]
    rw [original, replay]; exact GrantProposal.State.recorded_response_settles c r
  · have saved := exact_record kept; by_cases same : request.claimant = c.request.claimant <;>
      simp [submit, lookup, StateOf.lookupGrantReceipt, saved, Record.classify, same, different]

end PoolOps

/-- The very same unanswered call can belong to either history. A later
submission returns assignment zero in both. Only one allocates a new slot. -/
public theorem unanswered :
    let c : Call UInt64 UInt64 String := ⟨⟨7, 1⟩, 10, ⟨21, none, "a"⟩⟩;
    let register : Visit UInt64 UInt64 String := ⟨0, .reserve c.key, some (1, .reserved)⟩
    let request : Visit UInt64 UInt64 String := ⟨2, .grant c, none⟩;
    let start : List (Command UInt64 UInt64 String) := [.reserve c.key]
    let recorded := start ++ [.grant c]; let a := run 1 start; let b := run 1 recorded
    Explains (step 1) empty [register, request] start ∧ Explains (step 1) empty [register, request] recorded ∧
      lookup a c = none ∧ lookup b c = some (.recorded (.granted 0)) ∧ (submit 1 a c).1 = (submit 1 b c).1 ∧
      (c.key, 0) ∉ a.held ∧ (c.key, 0) ∈ (submit 1 a c).2.held ∧ (submit 1 b c).2 = b := by
  intro c register request start recorded a b
  refine ⟨⟨[register], ⟨?_, ?_, ⟨fun _ => false, ?_⟩, ?_⟩, ?_, rfl⟩,
    ⟨[register, request], ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩, ?_, rfl⟩, rfl, rfl, rfl, ?_, ?_, rfl⟩
  all_goals first | decide +revert | simp [register, request, Agrees, step]

section ReservedGrantBridge

variable {Op WorkerId Descriptor : Type}

/-- Unit-slot reservation state backing a `Pool` via `ReservedGrant.State`. -/
public abbrev UnitReservedState (Op WorkerId Descriptor : Type) :=
  ReservedGrant.State (Key × Authorized.Assignment) Nat Op WorkerId Unit Descriptor

/-- Constant slot limit for a unit-slot pool. -/
@[expose] public def unitLimit (slots : Nat) (_ : Unit) : Nat := slots

/-- Unit charge per held `(key, assignment)` allocation. -/
@[expose] public def unitCharge (_ : Nat) (_ : Key × Authorized.Assignment) (_ : Unit) : Nat := 1

/-- Unconditional unit-slot authorization/eligibility predicate. -/
@[expose] public def unitAllowed {WorkerId : Type*}
    (_ : Reservation.State (Key × Authorized.Assignment) Nat)
    (_ : Reservation.Proposal (Key × Authorized.Assignment) (Key × WorkerId × Unit)) : Prop := True

public instance {WorkerId : Type*} : DecidableRel (@unitAllowed WorkerId) := fun _ _ => isTrue trivial

/-- Lift a pool grant request into a unit-slot `ReservedGrant.Placement` whose
allocation identity is the next assignment stamp implied by `req.expected`. -/
@[expose] public def liftRequest {WorkerId Descriptor : Type*} (key : Key)
    (req : GrantRecovery.Request WorkerId Descriptor) :
    GrantRecovery.Request WorkerId (ReservedGrant.Placement (Key × Authorized.Assignment) Unit Descriptor) :=
  ⟨req.claimant, req.expected, ⟨(), [(key, req.expected.elim 0 Nat.succ)], req.descriptor⟩⟩

/-- Direct projection of a `Pool` into `UnitReservedState` at quota `slots`. -/
@[expose] public def Pool.toUnitReservedState (slots : Nat) (s : Pool Op WorkerId Descriptor) :
    UnitReservedState Op WorkerId Descriptor where
  reservation := ⟨s.held, slots⟩
  completion :=
    { authority := s.ledger.authority
      records := fun key =>
        (s.ledger.records key).map fun rec => ⟨liftRequest key.1 rec.request, rec.receipt⟩
      latest := s.ledger.latest }

/-- Embed a `Pool` into `ReservedGrant.State` at quota `slots`. -/
public abbrev Pool.toReservedGrant := @Pool.toUnitReservedState

/-- `Pool.held` respects the configured slot quota across every reachable command log. -/
public theorem held_card_le_slots [DecidableEq Op] [DecidableEq WorkerId] [DecidableEq Descriptor]
    (slots : Nat) (log : List (Command Op WorkerId Descriptor)) :
    (run slots log).held.card ≤ slots := by
  induction log using List.reverseRecOn with
  | nil => simp [run, empty]
  | append_singleton xs cmd ih =>
    simpa only [run, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      (show ((step slots (run slots xs) cmd).2).held.card ≤ slots by
        cases cmd with
        | reserve _ | lookup _ | dispatch _ | resolve _ _ _ _ => exact ih
        | release k a =>
          exact (Finset.card_erase_le (s := (run slots xs).held) (a := (k, a))).trans ih
        | grant c =>
          simp only [step, submit]
          split
          · exact ih
          · split
            · next room =>
              split
              · next a => exact (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt room)
              · exact ih
            · exact ih)

/-- Capacity check on `Pool.toReservedGrant` agrees with `held.card ≤ slots`. -/
public theorem toReservedGrant_withinCapacity_iff (slots : Nat) (s : Pool Op WorkerId Descriptor) :
    Capacity.withinCapacity (unitLimit slots) (unitCharge slots) s.held ↔ s.held.card ≤ slots := by
  simp [Capacity.withinCapacity, Capacity.load, unitLimit, unitCharge]

/-- Any `ReservedGrant.State.reserveGrant` step preserves `Pool.toReservedGrant` capacity. -/
public theorem reserveGrant_step_preserves_capacity [DecidableEq Op] [DecidableEq WorkerId] [DecidableEq Descriptor]
    (slots : Nat) (s : Pool Op WorkerId Descriptor) (c : Call Op WorkerId Descriptor)
    (within : s.held.card ≤ slots) :
    ((s.toReservedGrant slots).reserveGrant unitLimit unitCharge unitAllowed unitAllowed
      c.key c.operation (liftRequest c.key c.request)).2.reservation.held.card ≤ slots := by
  have h := ReservedGrant.State.reserveGrant_preserves_capacity
    unitLimit unitCharge unitAllowed unitAllowed
    (s.toReservedGrant slots) c.key c.operation (liftRequest c.key c.request)
    ((toReservedGrant_withinCapacity_iff slots s).mpr within)
  have hctx :
      ((s.toReservedGrant slots).reserveGrant unitLimit unitCharge unitAllowed unitAllowed
        c.key c.operation (liftRequest c.key c.request)).2.reservation.context = slots := by
    unfold ReservedGrant.State.reserveGrant
    split
    · rfl
    · dsimp only
      split
      · next hacc =>
        have hres := Reservation.State.reserve_state_of_success unitLimit unitCharge unitAllowed
          unitAllowed (s.toReservedGrant slots).reservation _ hacc
        dsimp only [Pool.toReservedGrant, Pool.toUnitReservedState] at hres
        split <;> first | exact congrArg Reservation.State.context hres | rfl
      · rfl
  dsimp only at h
  rw [hctx] at h
  simpa [Capacity.withinCapacity, Capacity.load, unitLimit, unitCharge] using h

end ReservedGrantBridge

end Hydra.GrantAuthorization.Recovery
