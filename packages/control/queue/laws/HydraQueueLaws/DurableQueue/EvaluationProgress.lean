module

public import HydraQueueLaws.DurableQueue.HeldDecision
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraPlacementLaws.Planning.Binding
public import HydraQueue.NamedEvaluationConsumer
public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.Settlement
public import HydraEvaluationLaws.PhaseTelemetry
import all HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.Settlement
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraQueue.NamedEvaluationConsumer

/-! A plan can omit work. Even a full plan is not an evaluator Start. -/

namespace Hydra.Scheduler.Snapshot

/-- Scheduled evaluations have one offer each. If the whole ordered batch fits,
the local planner selects it intact, not just the first eligible request. -/
public theorem plan_all_singletons (s : Snapshot) (xs : List Selection)
    (valid : s.check = .ok ())
    (offered : s.requests.toList = xs.map fun x => ⟨x.requestId, x.kind, #[x.alternative]⟩)
    (capacity : s.bounded xs.toArray = true) :
    s.plan = .ok ⟨s.id, xs.toArray⟩ := by
  have scanAll (ys : List Selection) (loads : Loads s) (out : Array Selection)
      (fits : ∀ i : Fin s.resources.size, loads[i.val] +
        (ys.map fun x => s.charge () (some x) i).sum ≤ s.limit () i) :
      ((ys.map fun x => (⟨x.requestId, x.kind, #[x.alternative]⟩ : Request)).foldl
        (place s) (loads, out)).2 = out ++ ys.toArray := by
    induction ys generalizing loads out with
    | nil => simp
    | cons x ys ih =>
      simp only [List.map_cons, List.sum_cons] at fits
      have ok : s.canPlace loads x = true := by
        refine decide_eq_true fun i => ?_
        specialize fits i; omega
      simp only [List.map_cons, List.foldl_cons, place, pick, Array.find?_singleton, ok, ite_true]
      rw [ih]
      · simp
      · intro i; simpa [addLoad, Nat.add_assoc] using fits i
  simp only [plan_eq_fast, planFast, valid, ← Array.foldl_toList, offered]
  rw [bounded_iff, List.toList_toArray] at capacity
  simp [scanAll xs (Vector.ofFn fun i => s.resources[i.val].held) #[]
    (by simpa [limit] using capacity)]

end Hydra.Scheduler.Snapshot

namespace Hydra.Controller.Planning

open Hydra.Scheduler Hydra.WP

/-- Refinement cannot drop a request from a fitting single-offer page. Binding, not equality of public
snapshots, recovers the original calls. -/
public theorem candidates_all_singletons {offers : Offers UInt64 UInt64 String}
    {compare : Option (OfferedRefinement UInt64 UInt64 String)} {s : World} {calls}
    (xs : List Snapshot.Selection)
    (offered : offers.snapshot.requests.toList = xs.map fun x => ⟨x.requestId, x.kind, #[x.alternative]⟩)
    (capacity : offers.snapshot.bounded xs.toArray = true)
    (ok : (candidates offers (fun frame => pure frame.plan) none compare s).val = .ok calls) :
    calls.toList.map (fun c => requestId c.key) = xs.map Snapshot.Selection.requestId := by
  obtain ⟨_, _, _, planned, _, _, bound, same, _⟩ := candidates_bound ok
  have first := (EIO.pure_ok planned).1
  have checked : offers.snapshot.check = .ok () := by
    cases h : offers.snapshot.check with
    | ok _ => rfl
    | error _ => simp [Snapshot.plan_eq_fast, Snapshot.planFast, h] at first
  rw [Snapshot.plan_all_singletons _ _ checked offered capacity] at first
  cases first
  simpa using congrArg Array.toList (bound.keys.trans same)

end Hydra.Controller.Planning

namespace Hydra.Controller.NamedEvaluationConsumer

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork Hydra.WP

variable {id : JournalAuthority.Id} {route : Protected ε id} {call : GrantCall}
  {work : Descriptor} {store : ResourceReservation.Store} {assignment : Authorized.Assignment}
  {decode : ExecutionDecoder} {quiet : Seal → IO Bool} {a u v w t : World}

/-- In the absence of a failover probe, the attributed open observation
completes the visit at the read's world. No second receipt, dispatch,
Start or independent settlement is required, even after a lost reply. -/
public theorem advance_boundOpen
    (same : work.authority = id.val) (decoded : NamedCapacity.interpret call.request.descriptor = .ok work)
    (claimant : call.request.claimant = route.claimant)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request a =
      .ok (some (.recorded (.granted assignment))) v)
    (pending : observeSeal decode (.bound route same) call assignment v = .ok (.ok none) w)
    (quiet : Seal → IO Bool) (fence : Bool) (policy : Option (FailurePolicy call assignment)) :
    advanceWithPolicy decode store (.bound route) call assignment quiet fence policy false a = .ok () w := by
  unfold advanceWithPolicy
  erw [EIO.bind_of_ok _ (NamedCapacity.boundOpen same decoded claimant receipt pending quiet fence policy)]
  exact EIO.pure_eq _ w

/-- The actual consumer reached the dispatch retry path, not a protected
open binding. No assumption about Start delivery, Begin reply or launch. -/
@[expose] public def Opportunity (decode : ExecutionDecoder) (store : ResourceReservation.Store)
    (route : Protected ε id) (call : GrantCall) (work : Descriptor) (assignment : Authorized.Assignment)
    (quiet : Seal → IO Bool) (a w : World) (fence := false) : Prop :=
  NamedCapacity.interpret call.request.descriptor = .ok work ∧ work.authority = id.val ∧
  call.request.claimant = route.claimant ∧ ∃ u v,
    NamedCapacity.settleSupersededWithPolicy decode store (.bound route) call assignment quiet fence none a =
      .ok (.ok .open) u ∧
    store.authority.lookupGrantReceipt call.key call.operation call.request u =
      .ok (some (.recorded (.granted assignment))) v ∧
    store.authority.dispatch call.key v =
      .ok (some ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩) w

/-- Result of the consumer after a typed response. A typed Start failure
reaches the caller as a task failure, even though the call was made. -/
@[expose] public def finish (reply : Except e Profiles.Admission) : IO Unit :=
  match reply with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "could not obtain the original evaluator Start observation")

/-- With the exact dispatch still current, the callback really sends the
attributed Start. The consumer observes failure on a lost reply, even if
the producer began. An existing binding is not a new launch. -/
public theorem Opportunity.start {fence : Bool}
    (ready : Opportunity decode store route call work assignment quiet a w fence)
    {answer : Except ε (JournalAuthority.Receipt id Profiles.Admission)}
    (response : route.start ⟨work.attempt, work.profile⟩ work.profileBinding.toUTF8 work.operation w =
      .ok answer t) :
    ∃ u, NamedCapacity.settleSupersededWithPolicy decode store (.bound route) call assignment quiet fence none a =
      .ok (.ok .open) u ∧ NamedCapacity.Sent store route call work assignment answer u t ∧
      NamedCapacity.begin store (.bound route) call u =
        .ok ((answer.map JournalAuthority.Receipt.value).mapError Error.start) t ∧
      advanceWithPolicy decode store (.bound route) call assignment quiet fence none false a =
        finish (answer.map JournalAuthority.Receipt.value) t := by
  obtain ⟨decoded, same, claimant, u, v, opened, receipt, dispatch⟩ := ready
  have sent : NamedCapacity.begin store (.bound route) call u =
      .ok ((answer.map JournalAuthority.Receipt.value).mapError Error.start) t := by
    unfold NamedCapacity.begin beginUsing
    rw [EIO.bind_of_ok _ (NamedCapacity.checkedReceipt same decoded claimant receipt)]
    dsimp only; rw [EIO.bind_of_ok _ dispatch]
    simp only [Endpoint.claimant, claimant, Checked.start, beq_self_eq_true, Bool.true_and, ↓reduceIte, bind_assoc, pure_bind]
    rw [EIO.bind_of_ok _ response, EIO.pure_eq]
  refine ⟨u, opened, ⟨same, claimant, _, _, receipt, dispatch, response⟩, sent, ?_⟩
  unfold advanceWithPolicy; erw [EIO.bind_of_ok _ opened]; dsimp only; erw [EIO.bind_of_ok _ sent]
  cases answer <;> rfl

/-- A successful held callback need not contain a Start: a concurrent
change of dispatch suffices even when the journal did not know this attempt. -/
public theorem changed_dispatch
    (decoded : NamedCapacity.interpret call.request.descriptor = .ok work)
    (same : work.authority = id.val) (claimant : call.request.claimant = route.claimant)
    (opened : NamedCapacity.settleSupersededWithPolicy decode store (.bound route) call assignment quiet
      false none a = .ok (.ok .open) u)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request u =
      .ok (some (.recorded (.granted assignment))) v)
    (gone : store.authority.dispatch call.key v = .ok none w) :
    NamedCapacity.begin store (.bound route) call u = .ok (.error .notDispatched) w ∧
    advanceWithPolicy decode store (.bound route) call assignment quiet false none false a = .ok () w := by
  have stopped : NamedCapacity.begin store (.bound route) call u = .ok (.error .notDispatched) w := by
    unfold NamedCapacity.begin beginUsing
    rw [EIO.bind_of_ok _ (NamedCapacity.checkedReceipt same decoded claimant receipt)]
    dsimp only; rw [EIO.bind_of_ok _ gone]; exact EIO.pure_eq _ w
  refine ⟨stopped, ?_⟩
  unfold advanceWithPolicy; erw [EIO.bind_of_ok _ opened]; dsimp only; erw [EIO.bind_of_ok _ stopped]
  exact EIO.pure_eq _ w

open Hydra.Semantics.KeysetScan

/-- A held sweep may start in the wrong suffix. Bound *actual* submissions
on the next cut by counting winning calls, not elapsed time. A winning
call covering the target must service it, reaching the dispatch check;
communication may still return an error. -/
public theorem start_within (old fresh : Sweep Nat) (key : Nat)
    (low : fresh.cursor 0 < key) (visible : ∀ i, fresh.cursor i < key → key ∈ fresh.visible i)
    (step : Nat → World)
    (service : ∀ n, old.rows n = [] → (∀ j < n, old.rows j ≠ []) →
      ∀ m, (∀ j < m, fresh.rows j ≠ []) → key ∈ fresh.rows m →
      ∃ w, Opportunity decode store route call work assignment quiet (step (n+m)) w)
    (responds : ∀ w, ∃ reply t, route.start ⟨work.attempt, work.profile⟩ work.profileBinding.toUTF8
      work.operation w = .ok reply t) :
    ∃ i ≤ Hydra.CausalAdmission.Held.budget key old fresh, ∃ u reply t,
      NamedCapacity.Sent store route call work assignment reply u t ∧
      advanceWithPolicy decode store (.bound route) call assignment quiet false none false (step i) =
        finish (reply.map JournalAuthority.Receipt.value) t := by
  obtain ⟨n, m, empty, prior, prefixPages, hit, bound⟩ := old.held_revisit fresh key low visible
  obtain ⟨w, ready⟩ := service n empty prior m prefixPages hit
  obtain ⟨reply, t, response⟩ := responds w
  obtain ⟨u, _, sent, _, done⟩ := ready.start response
  exact ⟨_, bound, u, reply, t, sent, done⟩

end Hydra.Controller.NamedEvaluationConsumer

namespace Hydra.Controller.DurableQueue.PagePosition

/-- Two successful comparisons suffice for an evaluation page on a
one-scope roster, regardless of the preceding page's last request. -/
public theorem evaluation_turn (p : PagePosition) (width : p.after.size = 2)
    (valid : p.nextSource < 2) (last : UInt64) :
    p.nextSource = 0 ∨ (p.advance last).nextSource = 0 := by
  simp only [advance, width]; omega

/-- Negative control for filtering the plan to the current trigger. At
fixed cuts, one turn per trigger and one registration advance per turn,
the second trigger of two and second and fourth of four *never* coincide
with an evaluation page. Both cursors advance, even after many wraps. -/
public theorem even_roster_misses (p : Nat → PagePosition) (last : Nat → UInt64)
    (initial : (p 0).nextSource = 0) (width : ∀ i, (p i).after.size = 2)
    (won : ∀ i, (p (i+1)).nextSource = ((p i).advance (last i)).nextSource) (i : Nat) :
    ((p i).nextSource = 0 ↔ i % 2 = 0) ∧
    ((p i).nextSource = 0 ↔ i % 4 = 0 ∨ i % 4 = 2) := by
  have exactSource : (p i).nextSource = i % 2 := by
    induction i with
    | zero => exact initial
    | succ i ih => simp only [won i, advance, width, ih]; omega
  rw [exactSource]; omega

end Hydra.Controller.DurableQueue.PagePosition
