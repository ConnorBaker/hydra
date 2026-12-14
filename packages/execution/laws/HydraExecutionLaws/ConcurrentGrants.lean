module

public import HydraAuthority.GrantProposal
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.Capacity

/-!
# Concurrent observations of a reservation authority

Consider a finite interval containing grant calls only. Its initial state
includes prior reservations and receipts. Put all resources that interact
in the same capacity vector. One sequential interpretation must account
for every observed reply and every affected resource. The order witnesses
the observations and imposes no scheduling mechanism on independent work.
-/

namespace Hydra.ConcurrentGrants

open Hydra.Completion Hydra.ReservedGrant

/-- A call occurrence, distinct from the operation it may retry. Start
positions identify invocations. The reply, if observed, carries its position
in the same history. Equal endpoint times count as overlap. -/
public structure Invocation (Call : Type*) (Reply : Type := Result) where
  /-- Unique start position in this finite history, independent of wall time. -/
  start : Nat
  /-- The original operation and arguments. -/
  call : Call
  /-- An absent reply leaves the occurrence pending. -/
  reply : Option (Nat × Reply)

variable {Call Model : Type*} {Reply : Type}

/-- Keep every answered call and choose which pending calls took effect.
Each kept invocation occurs once. No reply can precede its own call, and
an earlier reply cannot be moved past a later invocation. -/
public def Schedule (history order : List (Invocation Call Reply)) : Prop :=
  (history.map Invocation.start).Nodup ∧
  (∀ i ∈ history, ∀ r ∈ i.reply, i.start ≤ r.1) ∧
  (∃ keep : Nat → Bool, order.Perm (history.filter fun i => i.reply.isSome || keep i.start)) ∧
  order.Pairwise fun i j => ∀ r ∈ j.reply, i.start ≤ r.1

/-- A witness cannot invent an invocation, repeat an effect for one
invocation, or omit a call that received a reply. -/
public theorem Schedule.occurrences {history order : List (Invocation Call Reply)}
    (valid : Schedule history order) :
    order ⊆ history ∧ (order.map Invocation.start).Nodup ∧
      ∀ i ∈ history, i.reply.isSome → i ∈ order := by
  obtain ⟨unique, _, ⟨_, p⟩, _⟩ := valid
  refine ⟨fun _ h => List.mem_of_mem_filter (p.subset h),
    (p.symm.map _).nodup ((List.filter_sublist.map _).nodup unique), ?_⟩
  intro i member answered
  exact p.mem_iff.mpr (List.mem_filter.mpr ⟨member, by simp [answered]⟩)

/-- Check the exact sequential replies and carry the resulting state
forward even when the caller missed its reply. -/
public def Agrees (step : Model → Call → Reply × Model) :
    Model → List (Invocation Call Reply) → Prop
  | _, [] => True
  | state, i :: rest =>
    let effect := step state i.call
    (∀ r ∈ i.reply, effect.1 = r.2) ∧ Agrees step effect.2 rest

/-- A common order and one interpretation of all charged effects. -/
public def Admits (step : Model → Call → Reply × Model) (initial : Model)
    (history : List (Invocation Call Reply)) (observed : Model → Prop) : Prop :=
  ∃ order, Schedule history order ∧ Agrees step initial order ∧
    observed (order.foldl (fun s i => (step s i.call).2) initial)

variable {Allocation Context OperationId Claimant Claim Descriptor Resource Quantity : Type*}
  [DecidableEq Allocation] [DecidableEq OperationId] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Descriptor]
  [AddCommMonoid Quantity] [LE Quantity] [Fintype Resource] [DecidableLE Quantity]
  (limit : Context → Resource → Quantity)
  (charge : Context → Allocation → Resource → Quantity)
  (authorized eligible :
    Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorized] [DecidableRel eligible]

/-- Interpret each call using the existing atomic reservation and assignment. -/
public def grant (state : State Allocation Context OperationId Claimant Claim Descriptor)
    (call : GrantProposal.Call OperationId Claimant (Placement Allocation Claim Descriptor)) :
    Result × State Allocation Context OperationId Claimant Claim Descriptor :=
  state.reserveGrant limit charge authorized eligible call.key call.operation call.request

/-- Every prefix of any proposed serialization stays within all resource
bounds whenever the initial held set fits. -/
public theorem grants_preserve_capacity
    (initial : State Allocation Context OperationId Claimant Claim Descriptor)
    (order : List (Invocation (GrantProposal.Call OperationId Claimant (Placement Allocation Claim Descriptor))))
    (fits : Capacity.withinCapacity (limit initial.reservation.context)
      (charge initial.reservation.context) initial.reservation.held) :
    let last := order.foldl (fun s i => (grant limit charge authorized eligible s i.call).2) initial
    Capacity.withinCapacity (limit last.reservation.context)
      (charge last.reservation.context) last.reservation.held := by
  induction order generalizing initial with
  | nil => exact fits
  | cons i rest ih =>
    exact ih _ (State.reserveGrant_preserves_capacity limit charge authorized eligible
      initial i.call.key i.call.operation i.call.request fits)

private theorem perm_two {α : Type*} {xs : List α} {a b : α} (p : xs.Perm [a,b]) :
    xs = [a,b] ∨ xs = [b,a] := by
  cases xs with
  | nil => simp at p
  | cons x xs =>
    have h := p.subset (List.mem_cons_self (a := x) (l := xs))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact .inl (by rw [p.cons_inv.eq_singleton])
    · exact .inr (by rw [(p.trans (.swap _ _ [])).cons_inv.eq_singleton])

namespace LastSlot

/-- Two generations use distinct allocation identities in the same pool. -/
public abbrev Pool := State Bool Unit Unit Bool Unit Bool

/-- Each request names a single allocation and a piece of work. -/
public abbrev Request := GrantProposal.Call Unit Bool (Placement Bool Unit Bool)

/-- Both generations use the same operation identifier in their own namespace. -/
public def request (b : Bool) : Request :=
  ⟨⟨0, if b then 1 else 0⟩, (), ⟨false, none, ⟨(), [b], b⟩⟩⟩

/-- Both generations are reserved, with all capacity still free. -/
public def initial : Pool :=
  ⟨⟨∅, ()⟩, (GrantRecovery.State.empty.reserve (request false).key).reserve (request true).key⟩

/-- Every new allocation charges one unit to the same single-slot pool. -/
public def step : Pool → Request → Result × Pool :=
  grant (fun _ (_ : Unit) => (1 : Nat)) (fun _ _ _ => 1) (fun _ _ => True) (fun _ _ => True)

/-- Either generation can receive its first assignment. -/
public def won : Result := .grant (.recorded (.granted 0))

/-- The two invocations overlap at positions one and two. -/
public def answered (b : Bool) (result : Result) : Invocation Request :=
  ⟨if b then 1 else 0, request b, some (if b then 3 else 2, result)⟩

private theorem alone (b : Bool) :
    Admits step initial [answered b won] (fun s => s.reservation.held = {b}) := by
  refine ⟨[answered b won], ?_, ?_, ?_⟩
  · refine ⟨by simp, ?_, ⟨fun _ => false, by simp [answered]⟩, by simp⟩
    cases b <;> simp [answered]
  · cases b <;> simp only [Agrees, answered, Option.mem_def, Option.some.injEq,
      forall_eq', and_true] <;> rfl
  · cases b <;> rfl

/-- Each generation alone can receive the last slot, but both successes
cannot be explained by a single order, even though their calls overlap. -/
public theorem separate_successes_not_joint :
    (∀ b, Admits step initial [answered b won] (fun s => s.reservation.held = {b})) ∧
    ¬ Admits step initial [answered false won, answered true won] (fun _ => True) := by
  refine ⟨alone, ?_⟩
  rintro ⟨order, ⟨_, _, ⟨keep, p⟩, _⟩, agrees, _⟩
  have pair : order.Perm [answered false won, answered true won] := by
    simpa [answered] using p
  rcases perm_two pair with rfl | rfl
  · have h := agrees.2.1 (3, won) rfl
    change Result.reservationRefused = Result.grant _ at h
    contradiction
  · have h := agrees.2.1 (2, won) rfl
    change Result.reservationRefused = Result.grant _ at h
    contradiction

/-- An invocation whose reply was lost. -/
public def pending (start : Nat) : Invocation Request := ⟨start, request false, none⟩

/-- The retry is a distinct invocation of exactly the same operation. -/
public def retry : Invocation Request := ⟨4, request false, some (5, won)⟩

/-- A pending call can explain the refusal of another generation. A later
exact retry then reports the original assignment with just one charge. -/
public theorem lost_reply_and_retry :
    Admits step initial [pending 0, answered true .reservationRefused, retry]
      (fun s => s.reservation.held = {false} ∧
        s.completion.pendingDispatch (request false).key =
          some ⟨(), false, 0, (request false).request.descriptor⟩) := by
  refine ⟨[pending 0, answered true .reservationRefused, retry], ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩ <;> simp [pending, answered, retry]
  · simp [Agrees, pending, answered, retry]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- A pending invocation begun after the refusal was already observed
cannot retrospectively account for that refusal. -/
public theorem later_pending_cannot_explain_refusal :
    ¬ Admits step initial [answered true .reservationRefused, pending 4] (fun _ => True) := by
  rintro ⟨order, ⟨_, _, ⟨keep, p⟩, time⟩, agrees, _⟩
  have impossible : ∀ rest, ¬ Agrees step initial (answered true .reservationRefused :: rest) := by
    intro _ consistent
    have h := consistent.1 (3, .reservationRefused) rfl
    change Result.grant _ = Result.reservationRefused at h
    contradiction
  cases hk : keep 4 with
  | false =>
    have one : order.Perm [answered true .reservationRefused] := by simpa [answered, pending, hk] using p
    exact impossible [] (one.eq_singleton ▸ agrees)
  | true =>
    have two : order.Perm [answered true .reservationRefused, pending 4] := by
      simpa [answered, pending, hk] using p
    rcases perm_two two with rfl | rfl
    · exact impossible _ agrees
    · simp [answered, pending] at time

/-- The first invocation can win with both replies observed. -/
public theorem first_can_win :
    Admits step initial [answered false won, answered true .reservationRefused]
      (fun s => s.reservation.held = {false}) := by
  refine ⟨[answered false won, answered true .reservationRefused], ?_, ?_, rfl⟩
  · refine ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩ <;> simp [answered]
  · simp [Agrees, answered]
    exact ⟨rfl, rfl⟩

/-- With overlapping calls the one invoked second can win. -/
public theorem second_can_win :
    Admits step initial [answered false .reservationRefused, answered true won]
      (fun s => s.reservation.held = {true}) := by
  refine ⟨[answered true won, answered false .reservationRefused], ?_, ?_, rfl⟩
  · refine ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩
    · simp [answered]
    · simp [answered]
    · simpa using List.Perm.swap (answered false .reservationRefused) (answered true won) []
    · simp [answered]
  · simp [Agrees, answered]
    exact ⟨rfl, rfl⟩

/-- Reusing an operation does not let its caller change work or let a
different claimant recover the receipt. Neither variant changes the charge. -/
public theorem mismatched_retries :
    let original := request false
    let held := (step initial original).2
    let altered := { original.request.descriptor with work := true }
    step held { original with request := { original.request with descriptor := altered } } =
      (.grant .conflict, held) ∧
    step held { original with request := { original.request with claimant := true } } =
      (.grant .claimantMismatch, held) := by
  exact ⟨rfl, rfl⟩

/-- Two requests sent to the same pool, with neither reply available. -/
public def unanswered : List (Invocation Request) :=
  [pending 0, ⟨1, request true, none⟩]

/-- The same history admits either generation's charge separately. It does
not admit a simultaneous observation of both charges. Dropping both pending
invocations is also legal when no charge was observed. -/
public theorem separate_observations_not_joint :
    Admits step initial unanswered (fun s => s.reservation.held = ∅) ∧
    (∀ b, Admits step initial unanswered (fun s => b ∈ s.reservation.held)) ∧
    ¬ Admits step initial unanswered (fun s => ∀ b, b ∈ s.reservation.held) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨[], ⟨?_, ?_, ⟨fun _ => false, ?_⟩, ?_⟩, trivial, rfl⟩ <;> simp [unanswered, pending]
  · intro b
    refine ⟨[⟨if b then 1 else 0, request b, none⟩], ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ⟨fun n => n == (if b then 1 else 0), ?_⟩, ?_⟩ <;>
        cases b <;> simp [unanswered, pending]
    · simp [Agrees]
    · cases b <;> change _ ∈ ({_} : Finset Bool) <;> exact Finset.mem_singleton_self _
  · rintro ⟨order, _, _, both⟩
    let last := order.foldl (fun s i => (step s i.call).2) initial
    have full : last.reservation.held = {true, false} := by
      ext b
      cases b <;> simp [show ∀ b, b ∈ last.reservation.held from both]
    have fits := grants_preserve_capacity (fun _ (_ : Unit) => (1 : Nat)) (fun _ _ _ => 1)
      (fun _ _ => True) (fun _ _ => True) initial order (by simp [Capacity.withinCapacity, Capacity.load, initial])
    have bound : Capacity.load (fun (_ : Bool) (_ : Unit) => (1 : Nat)) last.reservation.held () ≤ 1 :=
      fits ()
    simp [full, Capacity.load] at bound

end LastSlot
end Hydra.ConcurrentGrants
