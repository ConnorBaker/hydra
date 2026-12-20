module

public import HydraAuthorityLaws.Execution.ConcurrentGrants
public import HydraAuthorityLaws.Execution.SchedulerProgress
public import HydraAuthority.WorkerExecution
public import HydraAuthorityLaws.AuthorityHandoff
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.Reservation
import all HydraAuthorityLaws.Execution.SchedulerProgress
import all HydraAuthority.WorkerExecution
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraAuthorityLaws.AuthorityHandoff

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

private theorem dispatch_other_key (s : S) (call other : Call) (different : call.key ≠ other.key) :
    (s.completion.grant other.key other.operation other.request).2.pendingDispatch call.key =
      s.completion.pendingDispatch call.key := by
  cases fresh : s.completion.records (other.key, other.operation) with
  | some _ => simp [GrantRecovery.State.grant, fresh]
  | none =>
    have auth := GrantRecovery.State.authority_assign_entry
      s.completion.authority other.key call.key other.request.expected
    have pairs : ∀ op, (call.key, op) ≠ (other.key, other.operation) := fun _ h => different (congrArg Prod.fst h)
    simp only [GrantRecovery.State.grant, fresh, GrantRecovery.State.remember, Prod.map, id_eq,
      GrantRecovery.State.pendingDispatch, GrantRecovery.State.currentRecord, auth,
      ite_eq_right different, Semantics.WithReceipts.updateKey, pairs, ↓reduceIte]
    simp [ite_apply, different]

section StepLaws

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

private theorem records_advance (s : S) (other : Call) :
    Relation.ReflTransGen GrantRecovery.State.Step s.completion
      (step limit charge authorized eligible s (.grant other)).completion := by
  simp only [step, State.reserveGrant]
  split
  · exact .refl
  · split
    · split <;> exact .single (.grant ..)
    · exact .refl

private theorem step_preserves_live {context : Context} {call : Call} {assignment : Authorized.Assignment}
    {s : S} (live : Live context call assignment s) (event : Action)
    (independent : Independent call event) :
    Live context call assignment (step limit charge authorized eligible s event) := by
  obtain ⟨record, dispatch, unchanged, held⟩ := live
  cases event with
  | release removed =>
    exact ⟨record, dispatch, unchanged, fun _ m => Finset.mem_sdiff.mpr ⟨held m, Finset.disjoint_left.mp independent m⟩⟩
  | grant other =>
    rcases independent with different | rfl
    · have records := GrantRecovery.State.records_survive_steps
        (records_advance limit charge authorized eligible s other) record
      have current := (dispatch_other_key s call other different).trans dispatch
      simp only [step, State.reserveGrant] at records ⊢
      split
      · exact ⟨record, dispatch, unchanged, held⟩
      · split
        · rename_i fits; split
          · have hres := s.reservation.reserve_state_of_success limit charge authorized eligible _ fits
            exact ⟨by simpa [State.reserveGrant, *] using records, current, by rw [hres]; exact unchanged,
              by rw [hres]; exact held.trans Finset.subset_union_left⟩
          · exact ⟨by simpa [State.reserveGrant, *] using records, current, unchanged, held⟩
        · exact ⟨record, dispatch, unchanged, held⟩
    · simp only [step]; rw [s.replay limit charge authorized eligible _ _ _ _ record]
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
  have fg := (s.fresh_grant_iff limit charge authorized eligible call.key call.operation call.request assignment fresh).mp granted
  have retained := (s.reservation.reserve_succeeds_iff limit charge authorized eligible _).mpr fg.1
  have compared := congrArg Prod.fst (s.completion.fresh_grant_refines call.key call.operation call.request fresh)
  dsimp only at compared
  refine List.foldlRecOn (motive := Live s.reservation.context call assignment) events _ ?_
    (fun _ live event member => step_preserves_live limit charge authorized eligible live event (safe event member))
  exact ⟨by simp [step, State.reserveGrant, fresh, retained, compared,
      s.completion.fresh_grant_record call.key call.operation call.request fresh, fg.2],
    dispatch, by simp [step, reservation], by simp only [step, reservation]; exact Finset.subset_union_right⟩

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
  · rename_i h; rw [ite_eq_left h]
    have pending : phase = .pending := by cases phase <;> simp_all only [Phase.start, reduceCtorEq]
    subst phase; exact ⟨rfl, h.2.2.1, rfl, live_through_history limit charge authorized eligible s call assignment events h.1 h.2.1 h.2.2.2⟩
  · contradiction

/-- A conflicting release or a different operation on the watched key
blocks this start even if later calls restore the observed held set. -/
public theorem interference_blocks_start (s : S) (call : Call) (assignment : Authorized.Assignment)
    (events : List Action) (phase : Phase) (event : Action)
    (member : event ∈ events) (conflict : ¬ Independent call event) :
    start limit charge authorized eligible s call assignment events phase = (.unavailable, phase) :=
  ite_eq_right fun allowed => conflict (allowed.2.2.2 event member)

open SchedulerProgress (Contact Follows Ready cycle)

/-- Even with a successful fresh call, a lost reply, and an observed
exact retry, the focused scheduler relation permits removal of the charge.
Both receipt and dispatch can still match when every hold has disappeared. -/
public theorem replay_without_charge :
    let call : GrantProposal.Call Unit Unit (Placement Unit Unit Unit) := ⟨⟨0, 0⟩, (), ⟨(), none, ⟨(), [()], ()⟩⟩⟩
    let limit (_ _ : Unit) : Nat := 1; let charge (_ _ _ : Unit) : Nat := 1
    let allow (_ : Reservation.State Unit Unit) (_ : Reservation.Proposal Unit (Key × Unit × Unit)) := True
    ∃ (s : Nat → SchedulerProgress.State Unit Unit Unit Unit Unit Unit) (c : Nat → Contact),
      Follows limit charge allow allow s c call ∧ Ready limit charge allow allow (s 0) call ∧
      (s 0).caller = .pending call ∧ (s 0).record call = none ∧ c 0 = .lost ∧ c 1 = .observed ∧
      (cycle limit charge allow allow (s 0) .lost).authority.reservation.held = {()} ∧
      (s 2).caller = .settled call (.granted 0) ∧ (s 2).record call = some ⟨call.request, .granted 0⟩ ∧
      (s 2).authority.completion.pendingDispatch call.key = some ⟨call.operation, call.request.claimant, 0, call.request.descriptor⟩ ∧
      (s 2).authority.reservation.held = ∅ ∧ ¬ Live () call 0 (s 2).authority := by
  intro call limit charge allow
  let s0 : SchedulerProgress.State Unit Unit Unit Unit Unit Unit := ⟨⟨⟨∅, ()⟩, GrantRecovery.State.empty.reserve call.key⟩, .pending call⟩
  let s1 := { cycle limit charge allow allow s0 .lost with authority.reservation.held := ∅ }
  let s2 := cycle limit charge allow allow s1 .observed
  let s : Nat → SchedulerProgress.State Unit Unit Unit Unit Unit Unit | 0 => s0 | 1 => s1 | _ + 2 => s2
  let c : Nat → Contact | 0 => .lost | 1 => .observed | _ + 2 => .unavailable
  exact ⟨s, c, fun tick => by match tick with | 0 | 1 | _ + 2 => exact ⟨rfl, rfl⟩,
    ⟨(s0.authority.reservation.reserve_succeeds_iff limit charge allow allow _).mp rfl, 0, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun live => Finset.notMem_empty () (live.2.2.2 (by simp [call]))⟩

/-- In a two-slot pool, another key can actually acquire a slot, return it
and leave the original start available after a retry. If the original slot
is instead released and reused, even the final live snapshot can look right.
A replacement assignment with the old charge still held also blocks start. -/
public theorem competing_grants :
    let call : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) := ⟨⟨0, 0⟩, false, ⟨false, none, ⟨(), [false], false⟩⟩⟩
    let other : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) := ⟨⟨0, 1⟩, true, ⟨true, none, ⟨(), [true], true⟩⟩⟩
    let reuse := { other with request.descriptor.allocations := [false] }
    let replace := { other with key := call.key, request.expected := some 0 }
    let initial : State Bool Unit Bool Bool Unit Bool := ⟨⟨∅, ()⟩, (GrantRecovery.State.empty.reserve call.key).reserve other.key⟩
    let limit (_ _ : Unit) : Nat := 2; let charge (_ : Unit) (_ : Bool) (_ : Unit) : Nat := 1
    let allow (_ : Reservation.State Bool Unit) (_ : Reservation.Proposal Bool (Key × Bool × Unit)) := True
    let applyEvent := step limit charge allow allow (Operation := Bool) (Work := Bool)
    let held := applyEvent initial (.grant call)
    let launch := fun events => start limit charge allow allow initial call 0 events .pending
    let reused := applyEvent (applyEvent held (.release {false})) (.grant reuse)
    let replaced := applyEvent held (.grant replace)
    (applyEvent held (.grant other)).reservation.held = {false, true} ∧
      launch [.grant other, .release {true}, .grant call] = (.started, .active) ∧ Live () call 0 reused ∧
      reused.completion.pendingDispatch other.key = some ⟨true, true, 0, reuse.request.descriptor⟩ ∧
      launch [.release {false}, .grant reuse] = (.unavailable, .pending) ∧ replaced.reservation.held = {false, true} ∧
      replaced.completion.pendingDispatch call.key = some ⟨true, true, 1, replace.request.descriptor⟩ ∧
      replaced.reserveGrant limit charge allow allow call.key call.operation call.request = (.grant (.recorded (.granted 0)), replaced) ∧
      launch [.grant replace] = (.unavailable, .pending) := by
  intro call other reuse replace initial limit charge allow applyEvent held launch reused replaced
  refine ⟨by decide +revert, ?_, ⟨rfl, rfl, rfl, Finset.Subset.refl _⟩, rfl, ?_, by decide +revert, rfl, rfl, ?_⟩
  · unfold launch start; apply ite_eq_left; refine ⟨rfl, rfl, by simp [call], ?_⟩; simp [Independent, call, other]
  · apply interference_blocks_start limit charge allow allow _ _ _ _ _ (.release {false}) <;> simp [Independent, call]
  · apply interference_blocks_start limit charge allow allow _ _ _ _ _ (.grant replace) <;> simp [Independent, replace, other, call]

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
  receipts : ∀ k ∈ scope, ∀ op req,
    s.completion.lookupGrantReceipt k op req = t.completion.lookupGrantReceipt k op req

private theorem grant_agrees {scope : Set Key} {s t : S}
    (agree : Matches scope s t) (call : Call) (inside : call.key ∈ scope) :
    let a := s.completion.grant call.key call.operation call.request
    let b := t.completion.grant call.key call.operation call.request
    a.1 = b.1 ∧ ∀ r : Reservation.State Allocation Context,
      Matches scope (⟨r, a.2⟩ : S) ⟨r, b.2⟩ := by
  have seen := agree.receipts _ inside call.operation call.request
  cases h : s.completion.lookupGrantReceipt call.key call.operation call.request with
  | some result =>
    simp only [s.completion.lookupGrantReceipt_agrees_with_replay _ _ _ h,
      t.completion.lookupGrantReceipt_agrees_with_replay _ _ _ (seen.symm.trans h)]
    exact ⟨trivial, fun _ => ⟨rfl, agree.entries, agree.receipts⟩⟩
  | none =>
    have l := (s.completion.lookupGrantReceipt_eq_none_iff _ _ _).mp h
    have r := (t.completion.lookupGrantReceipt_eq_none_iff _ _ _).mp (seen.symm.trans h)
    have stamp : (s.completion.authority.assign call.key call.request.expected).1 =
        (t.completion.authority.assign call.key call.request.expected).1 := by
      simp only [Authorized.State.assign, agree.entries _ inside]; split <;> (try split) <;> rfl
    have entries : ∀ k ∈ scope,
        (s.completion.authority.assign call.key call.request.expected).2 k =
        (t.completion.authority.assign call.key call.request.expected).2 k := fun k hk => by
      rw [GrantRecovery.State.authority_assign_entry, GrantRecovery.State.authority_assign_entry, stamp, agree.entries _ hk]
    simp only [GrantRecovery.State.grant, l, r, GrantRecovery.State.remember, Prod.map, id_eq, stamp]
    refine ⟨trivial, fun _ => ⟨rfl, entries, fun k hk op req => ?_⟩⟩
    by_cases same : (k, op) = (call.key, call.operation)
    · simp [GrantRecovery.State.lookupGrantReceipt, Semantics.WithReceipts.updateKey, same]
    · simp only [GrantRecovery.State.lookupGrantReceipt, Semantics.WithReceipts.updateKey, same, ↓reduceIte]
      exact agree.receipts _ hk op req

variable [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]
  (limit : Context → Resource → Quantity)
  (charge : Context → Allocation → Resource → Quantity)
  (authorized eligible :
    Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorized] [DecidableRel eligible]

private theorem reserve_agrees {scope : Set Key} {s t : S}
    (agree : Matches scope s t) (call : Call) (inside : call.key ∈ scope) :
    let a := grant limit charge authorized eligible s call
    let b := grant limit charge authorized eligible t call
    a.1 = b.1 ∧ Matches scope a.2 b.2 := by
  obtain ⟨reply, next⟩ := grant_agrees agree call inside
  have fresh := iff_of_eq (congrArg (· = none) (agree.receipts _ inside call.operation call.request))
  rw [GrantRecovery.State.lookupGrantReceipt_eq_none_iff, GrantRecovery.State.lookupGrantReceipt_eq_none_iff] at fresh
  simp only [grant, State.reserveGrant]
  cases a : s.completion.records (call.key, call.operation) with
  | some record =>
    cases b : t.completion.records (call.key, call.operation) with
    | none => simp [a, b] at fresh
    | some _ => exact ⟨congrArg Result.grant reply, agree⟩
  | none =>
    simp only [fresh.mp a, agree.pool]
    split
    · generalize ls : s.completion.grant call.key call.operation call.request = l at *
      generalize rs : t.completion.grant call.key call.operation call.request = r at *
      obtain ⟨lr, lc⟩ := l; obtain ⟨rr, rc⟩ := r
      change lr = rr at reply; subst rr
      cases lr with | recorded rc => cases rc <;> exact ⟨rfl, next _⟩ | _ => exact ⟨rfl, next _⟩
    · exact ⟨rfl, agree⟩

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

private theorem effect_agrees {scope : Set Key} {s t : S}
    (agree : Matches scope s t) (action : Call ⊕ Allocation) (inside : covered scope action) :
    let a := effect limit charge authorized eligible s action
    let b := effect limit charge authorized eligible t action
    a.1 = b.1 ∧ Matches scope a.2 b.2 := by
  cases action with
  | inl call => obtain ⟨r, n⟩ := reserve_agrees limit charge authorized eligible agree call inside; exact ⟨congrArg Sum.inl r, n⟩
  | inr a => simp only [effect, step, agree.pool]; exact ⟨trivial, rfl, agree.entries, agree.receipts⟩

local notation "execute" => effect limit charge authorized eligible
local notation "Trace" => List (Invocation (Call ⊕ Allocation) (Result ⊕ Bool))

/-- Each serial explanation keeps its observed replies and matching final
views. Operations selected for execution advance both states even when the
caller received no reply. -/
public theorem order_agrees {scope : Set Key} {s t : S}
    (agree : Matches scope s t) (order : Trace)
    (inside : ∀ i ∈ order, covered scope i.call) :
    (Agrees execute s order ↔ Agrees execute t order) ∧
    Matches scope (order.foldl (fun u i => (execute u i.call).2) s)
      (order.foldl (fun u i => (execute u i.call).2) t) := by
  induction order generalizing s t with
  | nil => exact ⟨Iff.rfl, agree⟩
  | cons i rest ih =>
    obtain ⟨reply, next⟩ := effect_agrees limit charge authorized eligible agree i.call (inside _ List.mem_cons_self)
    obtain ⟨tail, final⟩ := ih next (fun j m => inside _ (List.mem_cons_of_mem _ m))
    exact ⟨by simp only [Agrees, reply, tail], final⟩

/-- Every finite concurrent history has the same admissibility, preserving
the order witness and the choice of which unanswered calls took effect.
The final test must depend only on the common reservation and scoped reads. -/
public theorem admits_iff {scope : Set Key} {s t : S}
    (agree : Matches scope s t) (history : Trace)
    (inside : ∀ i ∈ history, covered scope i.call)
    (observed : S → Prop)
    (respects : ∀ a b, Matches scope a b → (observed a ↔ observed b)) :
    Admits execute s history observed ↔ Admits execute t history observed := by
  refine exists_congr fun order => and_congr_right fun schedule => ?_
  obtain ⟨agrees, final⟩ := order_agrees limit charge authorized eligible agree order
    (fun i m => inside i (schedule.occurrences.1 m))
  exact and_congr agrees (respects _ _ final)

end History

section ReleaseAndHandoff

variable (slots : Nat)
  (authorized eligible :
    Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorized] [DecidableRel eligible]

local notation "limit" => (fun (_ : Context) (_ : Unit) => slots)
local notation "charge" => (fun (_ : Context) (_ : Allocation) (_ : Unit) => 1 : Context → Allocation → Unit → Nat)
local notation "Writer" => AuthorityHandoff.State Action
local notation "applyEvent" => step limit charge authorized eligible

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
    have size : (s.reservation.held.erase released).card + 1 ≤ slots ↔ released ∈ s.reservation.held := by
      rw [← probe.full]; by_cases mem : released ∈ s.reservation.held
      · have := Finset.card_pos.mpr ⟨released, mem⟩; rw [Finset.card_erase_of_mem mem]; exact iff_of_true (by omega) mem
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
  split <;> split <;> simp_all only [not_true_eq_false, iff_self, reduceCtorEq, false_iff, true_iff]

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
  have impossible : ¬ s.reservation.admissible limit charge authorized eligible (State.reservationProposal call.key call.request) := by
    simp [Reservation.State.admissible, State.reservationProposal, alloc, Capacity.withinCapacity,
      Capacity.load, Finset.union_singleton, unused, probe.full]
  have refused := mt (s.reservation.reserve_succeeds_iff limit charge authorized eligible _).mp impossible
  have same := s.reservation_refusal_unchanged limit charge authorized eligible
    call.key call.operation call.request probe.fresh (Bool.eq_false_iff.mpr refused)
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
    (released ∈ s.reservation.held ↔
      pending.advance (.response call (some result.1)) = .settled call (.granted assignment) ∧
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
    exact iff_of_false member fun s => by have hs := s.1; rw [preserved, reply, GrantProposal.State.reservation_refusal_keeps_pending] at hs; contradiction

/-- A later authorized snapshot includes the protected grant. Under
independent intervening operations its charge is still present. A release
at this point frees a slot, and exact replay leaves it free. A fresh
one-slot probe then installs its dispatch and fills the pool. Even then,
replaying the old operation leaves the new state intact. -/
public theorem grant_after_handoff (initial : S) (old fresh : Call) (first second : Authorized.Assignment)
    (released : Allocation) (before after : Writer) (epoch : Nat) (prior snapshot : List Action)
    (closed : before.admission = .fenced) (protectedGrant : before.authority.protectedLog = prior ++ [.grant old])
    (history : Relation.ReflTransGen AuthorityHandoff.State.Step before after) (serve : after.CanAuthorize epoch snapshot)
    (issued : let base := prior.foldl applyEvent initial; base.completion.records (old.key, old.operation) = none ∧
      (base.reserveGrant limit charge authorized eligible old.key old.operation old.request).1 = .grant (.recorded (.granted first)))
    (one : old.request.descriptor.allocations = [released])
    (safe : ∀ suffix, snapshot = before.authority.protectedLog ++ suffix → ∀ event ∈ suffix, Independent old event)
    (probe : ReleaseProbe slots authorized eligible (snapshot.foldl applyEvent initial) released fresh second) :
    let current := snapshot.foldl applyEvent initial
    let free := applyEvent current (.release {released})
    let installed := free.reserveGrant limit charge authorized eligible fresh.key fresh.operation fresh.request
    let retry := fun s : S => s.reserveGrant limit charge authorized eligible old.key old.operation old.request
    ¬after.CanUse before.authority.writer.epoch ∧ before.authority.protectedLog <+: snapshot ∧
    Live (prior.foldl applyEvent initial).reservation.context old first current ∧ released ∈ current.reservation.held ∧
    retry current = (.grant (.recorded (.granted first)), current) ∧ free.reservation.held.card + 1 = slots ∧
    retry free = (.grant (.recorded (.granted first)), free) ∧ installed.1 = .grant (.recorded (.granted second)) ∧
    installed.2.completion.pendingDispatch fresh.key = some ⟨fresh.operation, fresh.request.claimant, second, fresh.request.descriptor⟩ ∧
    installed.2.reservation.held.card = slots ∧ released ∉ installed.2.reservation.held ∧
    retry installed.2 = (.grant (.recorded (.granted first)), installed.2) := by
  intro current free installed retry
  obtain ⟨suffix, eq⟩ := AuthorityPromotion.State.served_prefix_of_steps (AuthorityHandoff.State.refines history) serve.2
  have live : Live (prior.foldl applyEvent initial).reservation.context old first current := by
    simpa only [current, ← eq, protectedGrant, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      live_through_history limit charge authorized eligible (prior.foldl applyEvent initial) old first suffix issued.1 issued.2 (safe suffix eq.symm)
  have held : released ∈ current.reservation.held := live.2.2.2 (by simp [one])
  have freed : free.reservation.held = current.reservation.held.erase released := Finset.sdiff_singleton_eq_erase _ _
  have count : free.reservation.held.card + 1 = slots := by
    rw [freed, Finset.card_erase_of_mem held, ← probe.full]; exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨released, held⟩)
  have granted : installed.1 = .grant (.recorded (.granted second)) := by
    have r := afterRelease_eq _ _ _ _ _ _ _ probe; rw [ite_eq_left held] at r; exact r
  have installedState := free.fresh_grant_installs limit charge authorized eligible fresh.key fresh.operation fresh.request second probe.fresh granted
  have record := GrantRecovery.State.records_survive_steps (records_advance limit charge authorized eligible free fresh) live.1
  obtain ⟨a, ha, unused⟩ := probe.additional
  refine ⟨AuthorityHandoff.State.cached_route_fenced closed history, ⟨suffix, eq⟩, live, held,
    current.replay _ _ _ _ _ _ _ _ live.1, count, free.replay _ _ _ _ _ _ _ _ live.1, granted, installedState.2, ?_, ?_,
    installed.2.replay _ _ _ _ _ _ _ _ record⟩
  · have absent : a ∉ free.reservation.held := by rw [freed]; exact Finset.notMem_mono (Finset.erase_subset _ _) unused
    unfold installed; rw [installedState.1]; simpa [ha, Finset.card_insert_of_notMem absent] using count
  · unfold installed; rw [installedState.1]; simp [freed, ha]; exact fun h => unused (h ▸ held)

/-- A writer has applied a release but protected only the preceding grant.
A legal close and publication retain the receipt and pending dispatch
while losing the release. A different request would have succeeded at
the applied state but now encounters a full pool. -/
public theorem unprotected_release :
    let old : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) :=
      ⟨⟨0, 0⟩, false, ⟨false, none, ⟨(), [false], false⟩⟩⟩
    let fresh : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) :=
      ⟨⟨1, 0⟩, true, ⟨true, none, ⟨(), [true], true⟩⟩⟩
    let initial : State Bool Unit Bool Bool Unit Bool :=
      ⟨⟨∅, ()⟩, (GrantRecovery.State.empty.reserve old.key).reserve fresh.key⟩
    let capacity (_ _ : Unit) := (1 : Nat)
    let cost (_ : Unit) (_ : Bool) (_ : Unit) := (1 : Nat)
    let allow (_ : Reservation.State Bool Unit)
        (_ : Reservation.Proposal Bool (Key × Bool × Unit)) := True
    let run := step capacity cost allow allow (Operation := Bool) (Work := Bool)
    let ask := fun s : State Bool Unit Bool Bool Unit Bool =>
      (s.reserveGrant capacity cost allow allow fresh.key fresh.operation fresh.request).1
    ∃ earlier closed later : AuthorityHandoff.State
        (Event (GrantProposal.Call Bool Bool (Placement Bool Unit Bool)) Bool),
      AuthorityHandoff.State.Step earlier closed ∧ AuthorityHandoff.State.Step closed later ∧
      earlier.admission = .draining ∧ closed.admission = .fenced ∧ later.admission = .serving ∧
      earlier.authority.writer.observation = [.grant old, .release {false}] ∧
      earlier.authority.protectedLog = [.grant old] ∧
      later.authority.writer.observation = [.grant old] ∧ later.CanAuthorize 2 [.grant old] ∧
      let applied := earlier.authority.writer.observation.foldl run initial
      let recovered := later.authority.writer.observation.foldl run initial
      applied.completion = recovered.completion ∧
      recovered.completion.records (old.key, old.operation) = some ⟨old.request, .granted 0⟩ ∧
      applied.reservation.held = ∅ ∧ recovered.reservation.held = {false} ∧
      ask applied = .grant (.recorded (.granted 0)) ∧ ask recovered = .reservationRefused := by
  intro old fresh initial capacity cost allow run ask
  let earlier : AuthorityHandoff.State
      (Event (GrantProposal.Call Bool Bool (Placement Bool Unit Bool)) Bool) :=
    ⟨⟨⟨1, [.grant old, .release {false}]⟩, [.grant old], ⟨[.release {false}], rfl⟩⟩, .draining⟩
  let closed := earlier.close [.grant old] ⟨rfl, List.prefix_rfl, earlier.authority.covers⟩
  let later := closed.publish ⟨2, [.grant old]⟩ ⟨by decide, List.prefix_rfl⟩
  exact ⟨earlier, closed, later, .close _ rfl _ _, .publish _ rfl _ _, rfl, rfl, rfl,
    rfl, rfl, rfl,
    ⟨⟨by decide, rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ReleaseAndHandoff

end Hydra.GrantAuthorization
