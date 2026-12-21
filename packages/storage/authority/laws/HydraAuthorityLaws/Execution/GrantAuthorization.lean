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

/-- Forgetting routing admission gives an allowed history of the existing
journal authority. Withdrawal alone leaves that authority unchanged. -/
public theorem refines {before after : State Entry} (history : Relation.ReflTransGen Step before after) :
    Relation.ReflTransGen AuthorityPromotion.State.Step before.authority after.authority :=
  history.trans_induction_on (fun _ => .refl) (fun step => step.refines) (fun _ _ first last => first.trans last)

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
  | tail preceding step ih => exact fun admitted => ih (step.prior_admission (AuthorityPromotion.State.preserves_of_steps (refines preceding)).1 admitted)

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
  AuthorityPromotion.State.served_prefix_of_steps (refines history) later.2

/-- Withdrawal alone cannot fence a cached route. The current epoch can
authorize the protected snapshot both before and after withdrawal. -/
public theorem withdrawal_leaves_cached_route (before : State Entry) (openRoute : before.admission = .serving) :
    ∃ after, Step before after ∧ after.route = none ∧ after.CanAuthorize before.authority.writer.epoch before.authority.protectedLog :=
  ⟨{ before with admission := .draining }, .withdraw before openRoute, rfl, ⟨Admission.noConfusion, rfl⟩, rfl, List.prefix_rfl, before.authority.covers⟩

end State

private theorem minimal_publish {Entry : Type*} (before : State Entry) (closed : before.admission = .fenced) :
    ∃ after, Relation.ReflTransGen State.Step before after ∧ after.CanAuthorize (before.authority.writer.epoch + 1) before.authority.protectedLog :=
  ⟨before.publish ⟨before.authority.writer.epoch + 1, before.authority.protectedLog⟩ ⟨Nat.lt_succ_self _, List.prefix_rfl⟩,
    .single (.publish _ closed _ _), ⟨⟨(by decide : Admission.serving ≠ .fenced), rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩⟩

private theorem served_prefix_of_handoff {Entry : Type*} {before after : State Entry} {epoch : Nat} {snapshot : List Entry}
    (path : Relation.ReflTransGen State.Step before after) (auth : after.CanAuthorize epoch snapshot) : before.authority.protectedLog <+: snapshot :=
  AuthorityPromotion.State.served_prefix_of_steps (State.refines path) auth.2

open Completion GrantRecovery Filter

section Replay

variable {Operation Claimant Descriptor : Type*} [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]
local notation "Writer" => State (Journal.Command Operation Claimant Descriptor)
local notation "Log" => Journal Operation Claimant Descriptor
variable (key : Key) (operation : Operation) (request : Request Claimant Descriptor) (receipt : Receipt)

/-- At a fenced cut the protected journal contains this comparison exactly
when replay at every later authorized snapshot yields the receipt without
changing the recovered state. The minimal successor is a possible history. -/
public theorem protected_replay_iff (before : Writer) (closed : before.admission = .fenced) :
    (Journal.recover before.authority.protectedLog).lookupGrantReceipt key operation request = some (.recorded receipt) ↔
    ∀ (after : Writer) (epoch : Nat) (snapshot : Log),
      Relation.ReflTransGen State.Step before after → after.CanAuthorize epoch snapshot →
      snapshot.recover.grant key operation request = (.recorded receipt, snapshot.recover) := by
  refine ⟨fun saved _ _ _ steps auth => ?_, fun all => ?_⟩
  · obtain ⟨suffix, rfl⟩ := served_prefix_of_handoff steps auth
    exact GrantRecovery.State.lookupGrantReceipt_agrees_with_replay _ _ _ _
      (GrantRecovery.State.lookupGrantReceipt_survives_steps (Journal.steps_of_append _ suffix) key operation request saved)
  · obtain ⟨after, steps, auth⟩ := minimal_publish before closed
    have same := all after _ _ steps auth
    cases found : (Journal.recover before.authority.protectedLog).lookupGrantReceipt key operation request with
    | none =>
      have absent := (GrantRecovery.State.lookupGrantReceipt_eq_none_iff ..).mp found
      have stored := GrantRecovery.State.fresh_grant_record _ _ _ request absent
      rw [same] at stored; exact absurd stored (by simp [absent])
    | some _ => exact congrArg some (Prod.mk.inj (same ▸ GrantRecovery.State.lookupGrantReceipt_agrees_with_replay _ _ _ _ found)).1.symm

/-- A single hypothetical follow-up using another expected assignment
distinguishes a state-preserving replay from a fresh comparison. -/
public theorem replay_iff_changed_expectation (state : GrantRecovery.State Operation Claimant Descriptor)
    (expected : Option Authorized.Assignment) (changed : expected ≠ request.expected) :
    let follow : Journal.Command Operation Claimant Descriptor := .grant key operation { request with expected }
    state.grant key operation request = (.recorded receipt, state) ↔
      Journal.repliesFrom state [.grant key operation request, follow] = .grant (.recorded receipt) :: Journal.repliesFrom state [follow] := by
  intro follow; refine ⟨fun same => by simp only [Journal.repliesFrom, Journal.Command.run, same, Prod.map, id_eq], fun pair => ?_⟩
  have different : { request with expected } ≠ request := fun eq => changed (congrArg Request.expected eq)
  simp only [follow, Journal.repliesFrom, Journal.Command.run, Prod.map, id_eq, List.cons.injEq, Journal.Reply.grant.injEq] at pair
  cases saved : state.records (key, operation) with
  | some _ => exact Prod.ext pair.1 (by simp [GrantRecovery.State.grant, saved])
  | none =>
    have conflict := GrantRecovery.State.conflict _ key operation (request := { request with expected })
      (state.fresh_grant_record key operation request saved) rfl different
    have fresh := congrArg Prod.fst (state.fresh_grant_refines key operation { request with expected } saved)
    simp only at fresh; rw [conflict, fresh] at pair; cases pair.2.1

private theorem replay_iff_replies (state : GrantRecovery.State Operation Claimant Descriptor) :
    state.grant key operation request = (.recorded receipt, state) ↔
    ∀ rest : Log, Journal.repliesFrom state (.grant key operation request :: rest) =
      .grant (.recorded receipt) :: Journal.repliesFrom state rest := by
  refine ⟨fun same rest => by simp only [Journal.repliesFrom, Journal.Command.run, same, Prod.map, id_eq], fun replies => ?_⟩
  let expected := match request.expected with | none => some 0 | some _ => none
  exact (replay_iff_changed_expectation key operation request receipt state expected (by cases h : request.expected <;> simp [expected, h])).mpr (replies _)

/-- Detect a protected comparison using command replies alone. Inserting
the retry before any finite continuation adds exactly the original reply
and leaves the remaining replies unchanged. -/
public theorem protected_replay_replies_iff (before : Writer) (closed : before.admission = .fenced) :
    (Journal.recover before.authority.protectedLog).lookupGrantReceipt key operation request = some (.recorded receipt) ↔
    ∀ (after : Writer) (epoch : Nat) (snapshot : Log),
      Relation.ReflTransGen State.Step before after → after.CanAuthorize epoch snapshot →
      ∀ rest : Log, Journal.repliesFrom snapshot.recover (.grant key operation request :: rest) =
        .grant (.recorded receipt) :: Journal.repliesFrom snapshot.recover rest := by
  rw [protected_replay_iff key operation request receipt before closed]; simp only [replay_iff_replies]

/-- A fresh refusal and its identical retry can both match the original
refusal. Changing the expectation distinguishes a new comparison from
the replay of a retained one. -/
public theorem repeated_refusal_without_record :
    let key : Key := ⟨0, 0⟩; let request : Request Unit Unit := ⟨(), some 0, ()⟩; let cut : Journal Unit Unit Unit := [.reserve key]
    let retry : Journal.Command Unit Unit Unit := .grant key () request
    let changed : Journal.Command Unit Unit Unit := .grant key () { request with expected := none }
    cut.recover.lookupGrantReceipt key () request = none ∧
      Journal.repliesFrom cut.recover [retry, retry, changed] = [.grant (.recorded .rejected), .grant (.recorded .rejected), .grant .conflict] ∧
      Journal.repliesFrom cut.recover [changed] = [.grant (.recorded (.granted 0))] :=
  ⟨rfl, rfl, rfl⟩

/-- Recurring joint opportunities suffice even when epochs change between
attempts. This describes the comparison at the authorized cut. Transport
and eventual delivery of its reply are separate premises. -/
public theorem recurring_replay (run : Nat → Writer) (cut : Nat)
    (history : ∀ i, Relation.ReflTransGen State.Step (run i) (run (i + 1))) (closed : (run cut).admission = .fenced)
    (saved : (Journal.recover (run cut).authority.protectedLog).lookupGrantReceipt key operation request = some (.recorded receipt))
    (attempt : Nat → Nat → Log → Prop)
    (joint : ∃ᶠ i in atTop, ∃ epoch snapshot, attempt i epoch snapshot ∧ (run i).CanAuthorize epoch snapshot) :
    ∃ᶠ i in atTop, ∃ epoch snapshot, attempt i epoch snapshot ∧
      (run i).CanAuthorize epoch snapshot ∧ (run cut).authority.writer.epoch < epoch ∧
      snapshot.recover.grant key operation request = (.recorded receipt, snapshot.recover) := by
  refine (joint.and_eventually (eventually_ge_atTop cut)).mono ?_
  rintro i ⟨⟨epoch, snapshot, tried, served⟩, later⟩
  have steps : Relation.ReflTransGen State.Step (run cut) (run i) :=
    Nat.rel_of_forall_rel_succ_of_le (Relation.ReflTransGen State.Step) history later
  have le := (AuthorityPromotion.State.preserves_of_steps (State.refines steps)).1
  exact ⟨epoch, snapshot, tried, served, Nat.lt_of_le_of_ne (le.trans_eq served.1.2.symm)
    (fun same => State.cached_route_fenced closed steps (same.symm ▸ served.1)),
    (protected_replay_iff key operation request receipt _ closed).mp saved _ _ _ steps served⟩

/-- A successor can repeat the same successful comparison from a shorter
protected prefix. It returns the same assignment but creates a new record. -/
public theorem same_reply_fresh_comparison :
    let key : Key := ⟨0, 0⟩; let request : Request Unit Unit := ⟨(), none, ()⟩; let cut : Journal Unit Unit Unit := [.reserve key]
    let full : Journal Unit Unit Unit := cut ++ [.grant key () request]
    let before : State (Journal.Command Unit Unit Unit) := ⟨⟨⟨1, full⟩, cut, List.prefix_append _ _⟩, .fenced⟩
    let after : State (Journal.Command Unit Unit Unit) := ⟨⟨⟨2, cut⟩, cut, List.prefix_rfl⟩, .serving⟩
    before.Step after ∧ after.CanAuthorize 2 cut ∧ full.recover.lookupGrantReceipt key () request = some (.recorded (.granted 0)) ∧
      cut.recover.lookupGrantReceipt key () request = none ∧ (cut.recover.grant key () request).1 = .recorded (.granted 0) ∧
      (cut.recover.grant key () request).2 ≠ cut.recover := by
  intro key request cut full before after
  refine ⟨.publish before rfl ⟨2, cut⟩ ⟨by decide, List.prefix_rfl⟩, ⟨⟨by decide, rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩, rfl, rfl, rfl, fun same => ?_⟩
  cases (congrArg (fun state => state.lookupGrantReceipt key () request) same : some (.recorded (.granted 0) : Result) = none)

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

/-- For each resource the counted load splits into the other allocations
and exactly the original charge vector of the watched placement. -/
public theorem Live.load_eq [AddCommMonoid Quantity] (charge : Context → Allocation → Resource → Quantity)
    {context : Context} {call : Call} {assignment : Authorized.Assignment} {s : S} (live : Live context call assignment s) (resource : Resource) :
    let watched := call.request.descriptor.allocations.toFinset
    Capacity.load (charge s.reservation.context) s.reservation.held resource =
      Capacity.load (charge context) (s.reservation.held \ watched) resource + Capacity.load (charge context) watched resource := by
  rw [live.2.2.1]; exact (Finset.sum_sdiff (f := fun a => charge context a resource) live.2.2.2).symm

/-- Independent calls may compete for the same resources. Releases must
leave every watched allocation untouched, even if its name is later reused. -/
public def Independent (call : Call) : Action → Prop
  | .grant other => call.key ≠ other.key ∨ other = call
  | .release removed => Disjoint call.request.descriptor.allocations.toFinset removed

variable [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Claim] [DecidableEq Work]

private theorem dispatch_other_key (s : S) (call other : Call) (different : call.key ≠ other.key) :
    (s.completion.grant other.key other.operation other.request).2.pendingDispatch call.key = s.completion.pendingDispatch call.key := by
  cases fresh : s.completion.records (other.key, other.operation) with
  | some _ => simp [GrantRecovery.State.grant, fresh]
  | none =>
    have auth := GrantRecovery.State.authority_assign_entry s.completion.authority other.key call.key other.request.expected
    have pairs : ∀ op, (call.key, op) ≠ (other.key, other.operation) := fun _ h => different (congrArg Prod.fst h)
    simp [GrantRecovery.State.grant, fresh, GrantRecovery.State.remember, Prod.map, GrantRecovery.State.pendingDispatch,
      GrantRecovery.State.currentRecord, auth, Semantics.WithReceipts.updateKey, pairs, ite_apply, different]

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

/-- A physical start consumes the pending permission with every original
allocation still counted and with the same dispatch and charge context. -/
public theorem started_live (s : S) (call : Call) (assignment : Authorized.Assignment) (events : List Action) (phase : Phase)
    (started : (start limit charge authorized eligible s call assignment events phase).1 = .started) :
    phase = .pending ∧ call.request.descriptor.allocations ≠ [] ∧ (start limit charge authorized eligible s call assignment events phase).2 = .active ∧
      Live s.reservation.context call assignment (events.foldl (step limit charge authorized eligible) (step limit charge authorized eligible s (.grant call))) := by
  unfold start at started ⊢; split at started
  · next h =>
    have pending : phase = .pending := by cases phase <;> simp_all only [Phase.start, reduceCtorEq]
    subst phase; rw [ite_eq_left h]; exact ⟨rfl, h.2.2.1, rfl, live_through_history limit charge authorized eligible s call assignment events h.1 h.2.1 h.2.2.2⟩
  · contradiction

/-- A conflicting release or a different operation on the watched key
blocks this start even if later calls restore the observed held set. -/
public theorem interference_blocks_start (s : S) (call : Call) (assignment : Authorized.Assignment) (events : List Action)
    (phase : Phase) (event : Action) (member : event ∈ events) (conflict : ¬ Independent call event) :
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
      (cycle limit charge allow allow (s 0) .lost).authority.reservation.held = {()} ∧ (s 2).caller = .settled call (.granted 0) ∧
      (s 2).record call = some ⟨call.request, .granted 0⟩ ∧
      (s 2).authority.completion.pendingDispatch call.key = some ⟨call.operation, call.request.claimant, 0, call.request.descriptor⟩ ∧
      (s 2).authority.reservation.held = ∅ ∧ ¬ Live () call 0 (s 2).authority := by
  intro call limit charge allow
  let s0 : SchedulerProgress.State Unit Unit Unit Unit Unit Unit := ⟨⟨⟨∅, ()⟩, GrantRecovery.State.empty.reserve call.key⟩, .pending call⟩
  let s1 := { cycle limit charge allow allow s0 .lost with authority.reservation.held := ∅ }
  let s2 := cycle limit charge allow allow s1 .observed
  let s : Nat → SchedulerProgress.State Unit Unit Unit Unit Unit Unit | 0 => s0 | 1 => s1 | _ + 2 => s2
  let c : Nat → Contact | 0 => .lost | 1 => .observed | _ + 2 => .unavailable
  exact ⟨s, c, fun | 0 | 1 | _ + 2 => ⟨rfl, rfl⟩, ⟨(s0.authority.reservation.reserve_succeeds_iff limit charge allow allow _).mp rfl, 0, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun live => Finset.notMem_empty () (live.2.2.2 (by simp [call]))⟩

/-- In a two-slot pool, another key can actually acquire a slot, return it
and leave the original start available after a retry. If the original slot
is instead released and reused, even the final live snapshot can look right.
A replacement assignment with the old charge still held also blocks start. -/
public theorem competing_grants :
    let call : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) := ⟨⟨0, 0⟩, false, ⟨false, none, ⟨(), [false], false⟩⟩⟩
    let other : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) := ⟨⟨0, 1⟩, true, ⟨true, none, ⟨(), [true], true⟩⟩⟩
    let reuse := { other with request.descriptor.allocations := [false] }; let replace := { other with key := call.key, request.expected := some 0 }
    let initial : State Bool Unit Bool Bool Unit Bool := ⟨⟨∅, ()⟩, (GrantRecovery.State.empty.reserve call.key).reserve other.key⟩
    let limit (_ _ : Unit) : Nat := 2; let charge (_ : Unit) (_ : Bool) (_ : Unit) : Nat := 1
    let allow (_ : Reservation.State Bool Unit) (_ : Reservation.Proposal Bool (Key × Bool × Unit)) := True
    let applyEvent := step limit charge allow allow (Operation := Bool) (Work := Bool); let held := applyEvent initial (.grant call)
    let launch := fun events => start limit charge allow allow initial call 0 events .pending
    let reused := applyEvent (applyEvent held (.release {false})) (.grant reuse); let replaced := applyEvent held (.grant replace)
    (applyEvent held (.grant other)).reservation.held = {false, true} ∧ launch [.grant other, .release {true}, .grant call] = (.started, .active) ∧
      Live () call 0 reused ∧ reused.completion.pendingDispatch other.key = some ⟨true, true, 0, reuse.request.descriptor⟩ ∧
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
  receipts : ∀ k ∈ scope, ∀ op req, s.completion.lookupGrantReceipt k op req = t.completion.lookupGrantReceipt k op req

private theorem grant_agrees {scope : Set Key} {s t : S} (agree : Matches scope s t) (call : Call) (inside : call.key ∈ scope) :
    let a := s.completion.grant call.key call.operation call.request; let b := t.completion.grant call.key call.operation call.request
    a.1 = b.1 ∧ ∀ r : Reservation.State Allocation Context, Matches scope (⟨r, a.2⟩ : S) ⟨r, b.2⟩ := by
  have seen := agree.receipts _ inside call.operation call.request
  cases h : s.completion.lookupGrantReceipt call.key call.operation call.request with
  | some _ =>
    simp only [s.completion.lookupGrantReceipt_agrees_with_replay _ _ _ h, t.completion.lookupGrantReceipt_agrees_with_replay _ _ _ (seen.symm.trans h)]
    exact ⟨trivial, fun _ => ⟨rfl, agree.entries, agree.receipts⟩⟩
  | none =>
    have l := (s.completion.lookupGrantReceipt_eq_none_iff _ _ _).mp h; have r := (t.completion.lookupGrantReceipt_eq_none_iff _ _ _).mp (seen.symm.trans h)
    have stamp : (s.completion.authority.assign call.key call.request.expected).1 = (t.completion.authority.assign call.key call.request.expected).1 := by
      simp only [Authorized.State.assign, agree.entries _ inside]; split <;> (try split) <;> rfl
    have entries : ∀ k ∈ scope, (s.completion.authority.assign call.key call.request.expected).2 k =
        (t.completion.authority.assign call.key call.request.expected).2 k := fun k hk => by
      rw [GrantRecovery.State.authority_assign_entry, GrantRecovery.State.authority_assign_entry, stamp, agree.entries _ hk]
    simp only [GrantRecovery.State.grant, l, r, GrantRecovery.State.remember, Prod.map, id_eq, stamp]
    refine ⟨trivial, fun _ => ⟨rfl, entries, fun k hk op req => ?_⟩⟩
    by_cases same : (k, op) = (call.key, call.operation)
    · simp [GrantRecovery.State.lookupGrantReceipt, Semantics.WithReceipts.updateKey, same]
    · simp only [GrantRecovery.State.lookupGrantReceipt, Semantics.WithReceipts.updateKey, same, ↓reduceIte]; exact agree.receipts _ hk op req

variable [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]
  (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
  (authorized eligible : Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorized] [DecidableRel eligible]

private theorem reserve_agrees {scope : Set Key} {s t : S} (agree : Matches scope s t) (call : Call) (inside : call.key ∈ scope) :
    let a := grant limit charge authorized eligible s call; let b := grant limit charge authorized eligible t call
    a.1 = b.1 ∧ Matches scope a.2 b.2 := by
  obtain ⟨reply, next⟩ := grant_agrees agree call inside
  have fresh := iff_of_eq (congrArg (· = none) (agree.receipts _ inside call.operation call.request))
  rw [GrantRecovery.State.lookupGrantReceipt_eq_none_iff, GrantRecovery.State.lookupGrantReceipt_eq_none_iff] at fresh
  simp only [grant, State.reserveGrant]
  cases a : s.completion.records (call.key, call.operation) with
  | some _ => cases b : t.completion.records (call.key, call.operation) with
    | none => simp [a, b] at fresh
    | some _ => exact ⟨congrArg Result.grant reply, agree⟩
  | none =>
    simp only [fresh.mp a, agree.pool]; split
    · generalize ls : s.completion.grant call.key call.operation call.request = l at *
      generalize rs : t.completion.grant call.key call.operation call.request = r at *
      obtain ⟨lr, _⟩ := l; obtain ⟨rr, _⟩ := r; change lr = rr at reply; subst rr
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

private theorem effect_agrees {scope : Set Key} {s t : S} (agree : Matches scope s t) (action : Call ⊕ Allocation) (inside : covered scope action) :
    let a := effect limit charge authorized eligible s action; let b := effect limit charge authorized eligible t action
    a.1 = b.1 ∧ Matches scope a.2 b.2 := by
  cases action with
  | inl call => obtain ⟨r, n⟩ := reserve_agrees limit charge authorized eligible agree call inside; exact ⟨congrArg Sum.inl r, n⟩
  | inr a => simp only [effect, step, agree.pool]; exact ⟨trivial, rfl, agree.entries, agree.receipts⟩

local notation "execute" => effect limit charge authorized eligible
local notation "Trace" => List (Invocation (Call ⊕ Allocation) (Result ⊕ Bool))

/-- Each serial explanation keeps its observed replies and matching final
views. Operations selected for execution advance both states even when the
caller received no reply. -/
public theorem order_agrees {scope : Set Key} {s t : S} (agree : Matches scope s t) (order : Trace) (inside : ∀ i ∈ order, covered scope i.call) :
    (Agrees execute s order ↔ Agrees execute t order) ∧
    Matches scope (order.foldl (fun u i => (execute u i.call).2) s) (order.foldl (fun u i => (execute u i.call).2) t) := by
  induction order generalizing s t with
  | nil => exact ⟨Iff.rfl, agree⟩
  | cons i rest ih =>
    obtain ⟨reply, next⟩ := effect_agrees limit charge authorized eligible agree i.call (inside _ List.mem_cons_self)
    obtain ⟨tail, final⟩ := ih next (fun j m => inside _ (List.mem_cons_of_mem _ m))
    exact ⟨by simp only [Agrees, reply, tail], final⟩

/-- Every finite concurrent history has the same admissibility, preserving
the order witness and the choice of which unanswered calls took effect.
The final test must depend only on the common reservation and scoped reads. -/
public theorem admits_iff {scope : Set Key} {s t : S} (agree : Matches scope s t) (history : Trace)
    (inside : ∀ i ∈ history, covered scope i.call) (observed : S → Prop) (respects : ∀ a b, Matches scope a b → (observed a ↔ observed b)) :
    Admits execute s history observed ↔ Admits execute t history observed := by
  refine exists_congr fun order => and_congr_right fun schedule => ?_
  obtain ⟨agrees, final⟩ := order_agrees limit charge authorized eligible agree order (fun i m => inside i (schedule.occurrences.1 m))
  exact and_congr agrees (respects _ _ final)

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
public theorem afterRelease_eq (s : S) (released : Allocation) (call : Call) (assignment : Authorized.Assignment)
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

/-- On any set of safely releasable identities, these clients recover exactly
the held membership on that set. No release is justified by this test. -/
public theorem afterRelease_eq_iff (before after : S) (scope : Set Allocation) (call : Call) (assignment : Authorized.Assignment)
    (left : ∀ a ∈ scope, ReleaseProbe slots authorized eligible before a call assignment)
    (right : ∀ a ∈ scope, ReleaseProbe slots authorized eligible after a call assignment) :
    (∀ a ∈ scope, afterRelease slots authorized eligible before a call = afterRelease slots authorized eligible after a call) ↔
    ∀ a ∈ scope, (a ∈ before.reservation.held ↔ a ∈ after.reservation.held) := by
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [afterRelease_eq slots authorized eligible _ _ _ _ (left a ha), afterRelease_eq slots authorized eligible _ _ _ _ (right a ha)]
  split <;> split <;> simp_all only [not_true_eq_false, iff_self, reduceCtorEq, false_iff, true_iff]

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
    let current := snapshot.foldl applyEvent initial; let free := applyEvent current (.release {released})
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
  obtain ⟨suffix, eq⟩ := AuthorityHandoff.served_prefix_of_handoff history serve
  have live : Live (prior.foldl applyEvent initial).reservation.context old first current := by
    simpa only [current, ← eq, protectedGrant, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      live_through_history limit charge authorized eligible (prior.foldl applyEvent initial) old first suffix issued.1 issued.2 (safe suffix eq.symm)
  have held : released ∈ current.reservation.held := live.2.2.2 (by simp [one])
  have freed : free.reservation.held = current.reservation.held.erase released := Finset.sdiff_singleton_eq_erase _ _
  have count : free.reservation.held.card + 1 = slots := by
    rw [freed, Finset.card_erase_of_mem held, ← probe.full]; exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨released, held⟩)
  have granted : installed.1 = .grant (.recorded (.granted second)) := by
    have r := afterRelease_eq _ _ _ _ _ _ _ probe; rw [ite_eq_left held] at r; exact r
  have inst := free.fresh_grant_installs limit charge authorized eligible fresh.key fresh.operation fresh.request second probe.fresh granted
  have record := GrantRecovery.State.records_survive_steps (records_advance limit charge authorized eligible free fresh) live.1
  obtain ⟨a, ha, unused⟩ := probe.additional
  refine ⟨AuthorityHandoff.State.cached_route_fenced closed history, ⟨suffix, eq⟩, live, held,
    current.replay _ _ _ _ _ _ _ _ live.1, count, free.replay _ _ _ _ _ _ _ _ live.1, granted, inst.2, ?_, ?_,
    installed.2.replay _ _ _ _ _ _ _ _ record⟩
  · have absent : a ∉ free.reservation.held := by rw [freed]; exact Finset.notMem_mono (Finset.erase_subset _ _) unused
    unfold installed; rw [inst.1]; simpa [ha, Finset.card_insert_of_notMem absent] using count
  · unfold installed; rw [inst.1]; simp [freed, ha]; exact fun h => unused (h ▸ held)

/-- A writer has applied a release but protected only the preceding grant.
A legal close and publication retain the receipt and pending dispatch
while losing the release. A different request would have succeeded at
the applied state but now encounters a full pool. -/
public theorem unprotected_release :
    let old : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) := ⟨⟨0, 0⟩, false, ⟨false, none, ⟨(), [false], false⟩⟩⟩
    let fresh : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) := ⟨⟨1, 0⟩, true, ⟨true, none, ⟨(), [true], true⟩⟩⟩
    let initial : State Bool Unit Bool Bool Unit Bool := ⟨⟨∅, ()⟩, (GrantRecovery.State.empty.reserve old.key).reserve fresh.key⟩
    let capacity (_ _ : Unit) := (1 : Nat); let cost (_ : Unit) (_ : Bool) (_ : Unit) := (1 : Nat)
    let allow (_ : Reservation.State Bool Unit) (_ : Reservation.Proposal Bool (Key × Bool × Unit)) := True
    let run := step capacity cost allow allow (Operation := Bool) (Work := Bool)
    let ask := fun s : State Bool Unit Bool Bool Unit Bool => (s.reserveGrant capacity cost allow allow fresh.key fresh.operation fresh.request).1
    ∃ earlier closed later : AuthorityHandoff.State (Event (GrantProposal.Call Bool Bool (Placement Bool Unit Bool)) Bool),
      AuthorityHandoff.State.Step earlier closed ∧ AuthorityHandoff.State.Step closed later ∧
      earlier.admission = .draining ∧ closed.admission = .fenced ∧ later.admission = .serving ∧
      earlier.authority.writer.observation = [.grant old, .release {false}] ∧ earlier.authority.protectedLog = [.grant old] ∧
      later.authority.writer.observation = [.grant old] ∧ later.CanAuthorize 2 [.grant old] ∧
      let applied := earlier.authority.writer.observation.foldl run initial; let recovered := later.authority.writer.observation.foldl run initial
      applied.completion = recovered.completion ∧ recovered.completion.records (old.key, old.operation) = some ⟨old.request, .granted 0⟩ ∧
      applied.reservation.held = ∅ ∧ recovered.reservation.held = {false} ∧
      ask applied = .grant (.recorded (.granted 0)) ∧ ask recovered = .reservationRefused := by
  intro old fresh initial capacity cost allow run ask
  let earlier : AuthorityHandoff.State (Event (GrantProposal.Call Bool Bool (Placement Bool Unit Bool)) Bool) :=
    ⟨⟨⟨1, [.grant old, .release {false}]⟩, [.grant old], ⟨[.release {false}], rfl⟩⟩, .draining⟩
  let closed := earlier.close [.grant old] ⟨rfl, List.prefix_rfl, earlier.authority.covers⟩
  let later := closed.publish ⟨2, [.grant old]⟩ ⟨by decide, List.prefix_rfl⟩
  exact ⟨earlier, closed, later, .close _ rfl _ _, .publish _ rfl _ _, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨⟨by decide, rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ReleaseAndHandoff
end Hydra.GrantAuthorization

namespace Hydra.GrantAuthorization.Recovery

open Hydra.Completion Hydra.Completion.GrantRecovery ConcurrentGrants InvocationHistory Relation

public abbrev Call := GrantProposal.Call UInt64 UInt64 String
public abbrev Work := Dispatch UInt64 UInt64 String

/-- Release concerns one generation and assignment. Superseded work can
still hold a slot until the caller has evidence for settlement. -/
public structure Pool where
  /-- The immutable comparisons and current decision authority. -/
  ledger : State UInt64 UInt64 String
  /-- Every outstanding charge, including older generations. -/
  held : Finset (Key × Authorized.Assignment)

/-- Calls sharing one protected history. -/
public inductive Command where
  /-- Register a generation without taking a slot. -/
  | reserve (k : Key)
  /-- Attempt an assignment or recover a recorded comparison. -/
  | grant (c : Call)
  /-- Observe the original comparison without submitting it. -/
  | lookup (c : Call)
  /-- Read currently dispatchable work. -/
  | dispatch (k : Key)
  /-- Release one allocation, without revoking its grant record. -/
  | release (k : Key) (a : Authorized.Assignment)
  /-- Guard an outcome by assignment and authenticated worker. -/
  | resolve (k : Key) (who : UInt64) (a : Authorized.Assignment) (d : Outcome)

/-- Definitive replies. Transport loss is represented by an unanswered invocation. -/
public inductive Answer where
  /-- Registration returned. -/
  | reserved
  /-- A reservation refusal or response from the grant comparison. -/
  | grant (r : ReservedGrant.Result)
  /-- The observed receipt, mismatch or absence of a record. -/
  | lookup (r : Option Result)
  /-- The held current assignment, when available. -/
  | dispatch (work : Option Work)
  /-- Whether this call released a live allocation. -/
  | released (removed : Bool)
  /-- The decision authority’s response to the proposed outcome. -/
  | resolved (r : Authorized.ResolveResult)

/-- A new pool with no registered work or held slots. -/
public def empty : Pool := ⟨.empty, ∅⟩

/-- Check the exact proposal against the stored comparison. -/
public def lookup (s : Pool) (c : Call) := s.ledger.lookupGrantReceipt c.key c.operation c.request

/-- Recover first, including when full. Only an unrecorded operation
competes for a new slot. A refused comparison takes none. -/
public def submit (slots : Nat) (s : Pool) (c : Call) : ReservedGrant.Result × Pool :=
  match lookup s c with
  | some r => (.grant r, s)
  | none =>
    if s.held.card < slots then
      let g := s.ledger.grant c.key c.operation c.request
      (.grant g.1, ⟨g.2, match g.1 with | .recorded (.granted a) => insert (c.key, a) s.held | _ => s.held⟩)
    else (.reservationRefused, s)

/-- Join the pending generation to its winning operation. Read the
assignment from that recorded row and check its hold at the same cut.
For a store without capacity filtering take the constantly true test. -/
public def available {Op Worker Descriptor : Type*} (ledger : State Op Worker Descriptor)
    (held : Key → Authorized.Assignment → Bool) (k : Key) : Option (Dispatch Op Worker Descriptor) :=
  match ledger.authority.read k, ledger.currentRecord k with
  | .pending, some (op, ⟨req, .granted a⟩) => if held k a then some ⟨op, req.claimant, a, req.descriptor⟩ else none
  | _, _ => none

/-- In a unit-slot pool the same recovery supplies the held set. -/
public def dispatch (s : Pool) (k : Key) : Option Work :=
  available s.ledger (fun key stamp => decide ((key, stamp) ∈ s.held)) k

/-- Atomic effects of the pool interface. -/
public def step (slots : Nat) (s : Pool) : Command → Answer × Pool
  | .reserve k => (.reserved, {s with ledger := s.ledger.reserve k})
  | .grant c => (submit slots s c).map .grant id
  | .lookup c => (.lookup (lookup s c), s)
  | .dispatch k => (.dispatch (dispatch s k), s)
  | .release k a => (.released (decide ((k, a) ∈ s.held)), {s with held := s.held.erase (k, a)})
  | .resolve k who a d => (s.ledger.resolve k who a d).map .resolved fun t => {s with ledger := t}

/-- Recover the state from the ordered commands of this pool. -/
public def run (slots : Nat) (log : List Command) : Pool := log.foldl (fun s c => (step slots s c).2) empty

variable {slots : Nat} {s : Pool} {c : Call} {r : Receipt}

private theorem advance (s : Pool) (cmd : Command) : ReflTransGen State.Step s.ledger (step slots s cmd).2.ledger := by
  cases cmd with
  | reserve => exact .single (.reserve ..)
  | resolve => exact .single (.resolve ..)
  | grant c => simp only [step, submit, Prod.map, id_eq]; split <;> first | exact .refl | (split <;> first | exact .single (.grant ..) | exact .refl)
  | _ => exact .refl

private theorem extends_log (pre post : List Command) : ReflTransGen State.Step (run slots pre).ledger (run slots (pre ++ post)).ledger := by
  induction post using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton xs cmd ih => simpa only [run, List.foldl_append, List.foldl_cons, List.foldl_nil] using ih.trans (advance (slots := slots) (run slots (pre ++ xs)) cmd)

private theorem reached (slots : Nat) (log : List Command) : ReflTransGen State.Step .empty (run slots log).ledger :=
  extends_log (slots := slots) [] log

section Generic

variable {Op Worker Descriptor : Type*} [DecidableEq Op] [DecidableEq Worker] [DecidableEq Descriptor]

/-- Recover the descriptor of the current assignment, and only while
that exact assignment passes the hold test. -/
public theorem available_iff {ledger : State Op Worker Descriptor} (path : ReflTransGen State.Step .empty ledger)
    (held : Key → Authorized.Assignment → Bool) (k : Key) (w : Dispatch Op Worker Descriptor) :
    available ledger held k = some w ↔ ledger.pendingDispatch k = some w ∧ held k w.assignment = true := by
  cases authority : ledger.authority k with
  | unknown | terminal => simp [available, Authorized.State.read, Authorized.State.history, History.read, authority, Authorized.Entry.observe, State.pendingDispatch]
  | pending current =>
    cases row : ledger.currentRecord k with
    | none => simp [available, row, State.pendingDispatch]
    | some pair =>
      obtain ⟨op, req, receipt⟩ := pair
      cases receipt with
      | rejected => cases current <;> simp [available, row, State.pendingDispatch, authority]
      | granted a =>
        have stamp := (State.assigned_iff path k a).mpr (by
          unfold State.currentRecord at row; split at row
          · contradiction
          · next found => simp at row; obtain ⟨stored, rfl⟩ := row; exact ⟨_, _, found, stored⟩)
        simp [authority, Authorized.Entry.assignment] at stamp; subst current
        simp [available, Authorized.State.read, Authorized.State.history, History.read, authority, Authorized.Entry.observe, row, State.pendingDispatch]
        exact ⟨by rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩, by rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩⟩

/-- At any authorized cut, recover each protected comparison, including a
refusal. At that same cut every pending assignment has an invoked winning
operation. Its exact descriptor is available iff its own hold is current.
Neither the original operation nor the winning one need have received
an answer. The current assignment may belong to a different worker. -/
public theorem serving_history {before after : AuthorityHandoff.State (Journal.Command Op Worker Descriptor)}
    {snapshot : Journal Op Worker Descriptor} {epoch : Nat} {calls later : List (Invocation (Journal.Command Op Worker Descriptor) Journal.Reply)}
    (initial : Explains completion .empty calls before.authority.protectedLog)
    (path : ReflTransGen AuthorityHandoff.State.Step before after) (auth : after.CanAuthorize epoch snapshot)
    (suffix : Explains completion (Journal.recover before.authority.protectedLog) later (snapshot.drop before.authority.protectedLog.length))
    (distinct : (calls.map Invocation.start).Disjoint (later.map Invocation.start))
    (compatible : ∀ i ∈ calls, ∀ j ∈ later, ∀ reply ∈ j.reply, i.start ≤ reply.1) (held : Key → Authorized.Assignment → Bool) :
    Explains completion .empty (calls ++ later) snapshot ∧
    (∀ k op req receipt, (Journal.recover before.authority.protectedLog).lookupGrantReceipt k op req = some (.recorded receipt) →
      (∃ i ∈ calls, i.call = .grant k op req) ∧ snapshot.recover.grant k op req = (.recorded receipt, snapshot.recover)) ∧
    ∀ k a, snapshot.recover.authority k = .pending (some a) →
      ∃ op req, (∃ i ∈ calls ++ later, i.call = .grant k op req) ∧ snapshot.recover.records (k, op) = some ⟨req, .granted a⟩ ∧
        snapshot.recover.pendingDispatch k = some ⟨op, req.claimant, a, req.descriptor⟩ ∧
        available snapshot.recover held k = (if held k a then some ⟨op, req.claimant, a, req.descriptor⟩ else none) := by
  have steps := AuthorityHandoff.State.refines path; have joint := initial.served steps auth.2 suffix distinct compatible
  refine ⟨joint, fun _ _ _ _ h => protected_receipt initial h steps auth.2, fun k a pending => ?_⟩
  obtain ⟨op, req, stored, current⟩ := Journal.pending_dispatch_of_recover snapshot k a pending
  refine ⟨op, req, receipt_invoked joint (snapshot.recover.lookupGrantReceipt_recorded _ _ _ _ stored), stored, current, ?_⟩
  ext w; have av : available snapshot.recover held k = some w ↔ snapshot.recover.pendingDispatch k = some w ∧ held k w.assignment = true :=
    available_iff (Journal.steps_of_replay .empty snapshot) held k w
  rw [av, current]; by_cases live : held k a <;> simp [live] <;> grind

/-- Once replaced, a dispatch cannot pass a fresh current-authority check
at any later cut, even if the old worker is still draining and charged. -/
public theorem replaced {before after : State Op Worker Descriptor} {k : Key} {old : Dispatch Op Worker Descriptor}
    {newer : Authorized.Assignment} (initial : ReflTransGen State.Step .empty before)
    (observed : (before.authority k).assignment = some newer) (advanced : old.assignment < newer)
    (path : ReflTransGen State.Step before after) (held : Key → Authorized.Assignment → Bool) : available after held k ≠ some old := by
  intro returned
  have pending := (available_iff (initial.trans path) held k old).mp returned
  have bound := Authorized.State.assignmentCount_le_of_steps (State.authority_steps path) k
  simp only [Authorized.State.assignmentCount, State.pending_dispatch_authority _ _ pending.1] at bound
  change (before.authority k).assignment.elim 0 Nat.succ ≤ old.assignment + 1 at bound
  rw [observed] at bound; exact Nat.not_le_of_gt advanced (Nat.le_of_succ_le_succ bound)

end Generic

/-- Exactly the latest pending assignment while its own hold is live.
The authority status and winning record can only be joined this way
because every transition preserves their common assignment. -/
public theorem dispatch_iff {log : List Command} {k : Key} {w : Work} :
    let s := run slots log; dispatch s k = some w ↔ s.ledger.pendingDispatch k = some w ∧ (k, w.assignment) ∈ s.held := by
  simpa [dispatch] using available_iff (reached slots log) (fun key stamp => decide ((key, stamp) ∈ (run slots log).held)) k w

/-- A pending stamp suffices to reconstruct its full grant. The unit
pool derives eligibility from all grants and releases through the cut. -/
public theorem current_iff (slots : Nat) (log : List Command) (k : Key) :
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
      have eqL : (s.ledger.grant c.key c.operation c.request).2 = s.ledger := congrArg (fun p : ReservedGrant.Result × Pool => p.2.ledger) eq
      rw [eqL, fresh] at stored; contradiction
    · simp [absent]

private theorem new_entry {cmd : Command} (fresh : s.ledger.records (c.key, c.operation) = none)
    (stored : (step slots s cmd).2.ledger.records (c.key, c.operation) = some ⟨c.request, r⟩) :
    cmd = .grant c ∧ s.held.card < slots ∧ (step slots s cmd).1 = .grant (.grant (.recorded r)) := by
  cases cmd with
  | reserve | release | dispatch | lookup => simp [step, State.reserve, fresh] at stored
  | resolve => simp only [step, State.resolve] at stored; split at stored <;> (try split at stored) <;> simp [fresh] at stored
  | grant submitted =>
    cases old : lookup s submitted with
    | some => simp [step, submit, old, fresh] at stored
    | none =>
      by_cases room : s.held.card < slots; swap; · simp [step, submit, old, room, fresh] at stored
      have missing := (State.lookupGrantReceipt_eq_none_iff ..).mp old
      simp only [step, submit, old, ite_eq_left room, Prod.map, id_eq, State.grant, missing, State.remember, Semantics.WithReceipts.updateKey] at stored
      split at stored; swap; · rw [fresh] at stored; contradiction
      next same =>
        obtain ⟨_, _⟩ := Prod.mk.inj same; obtain ⟨_, value⟩ := Semantics.WithReceipts.Record.mk.inj (Option.some.inj stored)
        have equal : submitted = c := by cases submitted; cases c; simp_all
        subst submitted; exact ⟨rfl, room, by simp [step, submit, old, room, State.grant, fresh, State.remember, value]⟩

public abbrev Visit := Invocation Command Answer

private theorem origin (order : List Visit) (stored : (run slots (order.map Invocation.call)).ledger.records (c.key, c.operation) = some ⟨c.request, r⟩) :
    ∃ pre i post, order = pre ++ i :: post ∧ i.call = .grant c ∧
      let prior := run slots (pre.map Invocation.call)
      prior.ledger.records (c.key, c.operation) = none ∧ prior.held.card < slots ∧ (step slots prior i.call).1 = .grant (.grant (.recorded r)) := by
  induction order using List.reverseRecOn with
  | nil => contradiction
  | append_singleton xs i ih =>
    let s := run slots (xs.map Invocation.call)
    have seen : (step slots s i.call).2.ledger.records (c.key, c.operation) = some ⟨c.request, r⟩ := by
      simpa only [s, run, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil] using stored
    cases earlier : s.ledger.records (c.key, c.operation) with
    | none => obtain ⟨id, room, receipt⟩ := new_entry (c := c) earlier seen; exact ⟨xs, i, [], rfl, id, earlier, room, receipt⟩
    | some _ =>
      have kept := State.records_survive_steps (advance (slots := slots) s i.call) earlier
      obtain ⟨pre, j, post, split, props⟩ := ih (earlier.trans (kept.symm.trans seen))
      exact ⟨pre, j, post ++ [i], by rw [split, List.append_assoc, List.cons_append], props⟩

private theorem at_visit {pre post : List Visit} {i : Visit} (ok : Agrees (step slots) s (pre ++ i :: post)) :
    ∀ reply ∈ i.reply, (step slots ((pre.map Invocation.call).foldl (fun t cmd => (step slots t cmd).2) s) i.call).1 = reply.2 := by
  induction pre generalizing s with | nil => exact ok.1 | cons _ _ ih => exact ih ok.2

private theorem exact_record (seen : lookup s c = some (.recorded r)) : s.ledger.records (c.key, c.operation) = some ⟨c.request, r⟩ := by
  unfold lookup State.lookupGrantReceipt Record.classify at seen
  obtain ⟨⟨request, result⟩, stored, h⟩ := Option.map_eq_some_iff.mp seen
  split at h
  · contradiction
  · split at h
    · cases h; simp_all
    · contradiction

/-- In each explaining order the first recording has an actual call
position. The comparison may be unanswered. A prior reserve or a
reservation refusal alone cannot account for the record. -/
public theorem receipt_origin {calls order : List Visit} (scheduled : Schedule calls order)
    (agrees : Agrees (step slots) empty order) (seen : lookup (run slots (order.map Invocation.call)) c = some (.recorded r)) :
    ∃ pre i post, order = pre ++ i :: post ∧ i ∈ calls ∧ i.call = .grant c ∧ (∀ reply ∈ i.reply, reply.2 = .grant (.grant (.recorded r))) ∧
      let prior := run slots (pre.map Invocation.call)
      lookup prior c = none ∧ prior.held.card < slots ∧ (step slots prior i.call).1 = .grant (.grant (.recorded r)) := by
  obtain ⟨pre, i, post, split, named, fresh, room, result⟩ := origin order (exact_record seen)
  refine ⟨pre, i, post, split, scheduled.occurrences.1 (by simp [split]), named, ?_, (State.lookupGrantReceipt_eq_none_iff ..).mpr fresh, room, result⟩
  rw [split] at agrees; exact fun reply hr => (at_visit agrees reply hr).symm.trans result

local notation "Writer" => AuthorityHandoff.State Command

private theorem preserved {pre : List Command} (seen : lookup (run slots pre) c = some (.recorded r)) (post : List Command) :
    lookup (run slots (pre ++ post)) c = some (.recorded r) :=
  State.lookupGrantReceipt_survives_steps (extends_log pre post) _ _ _ seen

private theorem preserved_at_handoff {before after : Writer} {epoch : Nat} {snapshot : List Command}
    (seen : lookup (run slots before.authority.protectedLog) c = some (.recorded r))
    (path : ReflTransGen AuthorityHandoff.State.Step before after) (auth : after.CanAuthorize epoch snapshot) :
    lookup (run slots snapshot) c = some (.recorded r) := by
  obtain ⟨post, eq⟩ := AuthorityHandoff.served_prefix_of_handoff path auth; rw [← eq]; exact preserved seen post

/-- A protected comparison is necessary and sufficient for exact,
state-preserving replay at every authorized successor. Neither promotion
nor a newly full pool makes a refusal or grant fresh again. -/
public theorem protected_iff (before : Writer) (closed : before.admission = .fenced) :
    lookup (run slots before.authority.protectedLog) c = some (.recorded r) ↔
    ∀ (after : Writer) (epoch : Nat) (snapshot : List Command),
      ReflTransGen AuthorityHandoff.State.Step before after → after.CanAuthorize epoch snapshot →
      submit slots (run slots snapshot) c = (.grant (.recorded r), run slots snapshot) := by
  refine ⟨fun seen _ _ _ path auth => replay_iff.mpr (preserved_at_handoff seen path auth), fun all => ?_⟩
  obtain ⟨after, steps, auth⟩ := AuthorityHandoff.minimal_publish before closed; exact replay_iff.mp (all after _ _ steps auth)

/-- Locate each answered continuation call in the same explaining
order. At its own position, a replay preserves the entire pool, while a
dispatch read observes the current assignment and hold in that snapshot.
The prefix and suffix may contain unanswered effects. -/
public theorem served {before after : Writer} {epoch : Nat} {snapshot : List Command} {calls later : List Visit}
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
public theorem superseded {log : List Command} {k : Key} {w : Work}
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

/-- A protected position distinguishes the two equal grant replies.
A fresh successful comparison installs a new charge. Replaying after
release returns the same receipt while the slot stays free. -/
public theorem same_reply_without_hold :
    let c : Call := ⟨⟨7, 1⟩, 10, ⟨21, none, "a"⟩⟩; let base := run 1 [.reserve c.key]
    let first := submit 1 base c; let free := (step 1 first.2 (.release c.key 0)).2; let retry := submit 1 free c
    lookup base c = none ∧ first.1 = .grant (.recorded (.granted 0)) ∧ (c.key, 0) ∈ first.2.held ∧
      retry.1 = first.1 ∧ (c.key, 0) ∉ retry.2.held ∧ retry.2.ledger.authority c.key = .pending (some 0) ∧
      dispatch retry.2 c.key = none := by decide

/-- While full the next operation remains fresh. With a second slot it
can supersede the original worker without settling that worker. Releasing
the winner alone then leaves a held but superseded grant. -/
public theorem draining_predecessor :
    let c : Call := ⟨⟨7, 1⟩, 10, ⟨21, none, "a"⟩⟩; let next : Call := ⟨c.key, 11, ⟨22, some 0, "b"⟩⟩
    let first := run 1 [.reserve c.key, .grant c]; let full := submit 1 first next
    let both := run 2 [.reserve c.key, .grant c, .grant next]; let old := (step 2 both (.release c.key 1)).2
    full.1 = .reservationRefused ∧ lookup full.2 next = none ∧ lookup both c = some (.recorded (.granted 0)) ∧
      dispatch both c.key = some ⟨11, 22, 1, "b"⟩ ∧ (c.key, 0) ∈ old.held ∧ dispatch old c.key = none := by decide

/-- The caller recovers the exact preparation after any unsettled trace.
At a protected serving snapshot it settles with the original comparison.
Reusing the operation under another authenticated claimant or changing
the request cannot recover that receipt, even in a full pool. -/
public theorem caller {before after : Writer} {epoch : Nat} {snapshot : List Command}
    (seen : lookup (run slots before.authority.protectedLog) c = some (.recorded r))
    (path : ReflTransGen AuthorityHandoff.State.Step before after) (auth : after.CanAuthorize epoch snapshot)
    (events : List (GrantProposal.Event UInt64 UInt64 String))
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
      simp [submit, lookup, State.lookupGrantReceipt, saved, Record.classify, same, different]

/-- The very same unanswered call can belong to either history. A later
submission returns assignment zero in both. Only one allocates a new slot. -/
public theorem unanswered :
    let c : Call := ⟨⟨7, 1⟩, 10, ⟨21, none, "a"⟩⟩; let register : Visit := ⟨0, .reserve c.key, some (1, .reserved)⟩
    let request : Visit := ⟨2, .grant c, none⟩; let start : List Command := [.reserve c.key]
    let recorded := start ++ [.grant c]; let a := run 1 start; let b := run 1 recorded
    Explains (step 1) empty [register, request] start ∧ Explains (step 1) empty [register, request] recorded ∧
      lookup a c = none ∧ lookup b c = some (.recorded (.granted 0)) ∧ (submit 1 a c).1 = (submit 1 b c).1 ∧
      (c.key, 0) ∉ a.held ∧ (c.key, 0) ∈ (submit 1 a c).2.held ∧ (submit 1 b c).2 = b := by
  intro c register request start recorded a b
  refine ⟨⟨[register], ⟨?_, ?_, ⟨fun _ => false, ?_⟩, ?_⟩, ?_, rfl⟩,
    ⟨[register, request], ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩, ?_, rfl⟩, rfl, rfl, rfl, ?_, ?_, rfl⟩
  all_goals first | decide +revert | simp [register, request, Agrees, step]

end Hydra.GrantAuthorization.Recovery
