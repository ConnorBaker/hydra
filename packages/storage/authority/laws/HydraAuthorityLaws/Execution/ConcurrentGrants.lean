module

public import HydraAuthority.GrantProposal
public import HydraAuthority.AuthorityPromotion
public import HydraAuthority.CompletionJournal
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.Capacity
import all HydraAuthority.CompletionJournal
import all HydraAuthority.AuthorityPromotion

/-!
# Concurrent observations and invocation history

Consider a finite interval containing grant calls only. Its initial state
includes prior reservations and receipts. Put all resources that interact
in the same capacity vector. One sequential interpretation must account
for every observed reply and every affected resource. The order witnesses
the observations and imposes no scheduling mechanism on independent work.

A protected journal is an observation of calls at one authority. An adapter
supplies the invocations available at each cut. Each committed occurrence has
one logical entry, even if storage coalesces records.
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

private theorem schedule_self {history : List (Invocation Call Reply)}
    (nodup : (history.map Invocation.start).Nodup)
    (causal : ∀ i ∈ history, ∀ r ∈ i.reply, i.start ≤ r.1)
    (ordered : history.Pairwise fun i j => ∀ r ∈ j.reply, i.start ≤ r.1) :
    Schedule history history :=
  ⟨nodup, causal, ⟨fun _ => true, by simp⟩, ordered⟩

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

private theorem perm_two {α : Type*} {xs : List α} {a b : α} (p : xs.Perm [a, b]) :
    xs = [a, b] ∨ xs = [b, a] := by
  cases xs with
  | nil => simp at p
  | cons x xs =>
    rcases List.mem_cons.mp (p.subset (List.mem_cons_self)) with rfl | h
    · exact .inl (by rw [p.cons_inv.eq_singleton])
    · simp only [List.mem_singleton] at h; subst h
      exact .inr (by rw [(p.trans (.swap _ _ [])).cons_inv.eq_singleton])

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
  cases b <;>
    refine ⟨_, schedule_self (by simp) (by simp [answered]) (by simp), by simp [Agrees, answered]; rfl, rfl⟩

/-- Each generation alone can receive the last slot, but both successes
cannot be explained by a single order, even though their calls overlap. -/
public theorem separate_successes_not_joint :
    (∀ b, Admits step initial [answered b won] (fun s => s.reservation.held = {b})) ∧
    ¬ Admits step initial [answered false won, answered true won] (fun _ => True) := by
  refine ⟨alone, fun ⟨order, ⟨_, _, ⟨keep, p⟩, _⟩, agrees, _⟩ => ?_⟩
  rcases perm_two (by simpa [answered] using p) with rfl | rfl <;>
    · have h := agrees.2.1 _ rfl; contradiction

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
          some ⟨(), false, 0, (request false).request.descriptor⟩) :=
  ⟨_, schedule_self (by simp [pending, answered, retry])
      (by simp [pending, answered, retry]) (by simp [pending, answered, retry]),
    by simp [Agrees, pending, answered, retry]; exact ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- A pending invocation begun after the refusal was already observed
cannot retrospectively account for that refusal. -/
public theorem later_pending_cannot_explain_refusal :
    ¬ Admits step initial [answered true .reservationRefused, pending 4] (fun _ => True) := by
  rintro ⟨order, ⟨_, _, ⟨keep, p⟩, time⟩, agrees, _⟩
  have impossible : ∀ rest, ¬ Agrees step initial (answered true .reservationRefused :: rest) :=
    fun _ c => by have h := c.1 (3, .reservationRefused) rfl; contradiction
  cases hk : keep 4
  · exact impossible [] ((by simpa [answered, pending, hk] using p : order.Perm [_]).eq_singleton ▸ agrees)
  · rcases perm_two (by simpa [answered, pending, hk] using p) with rfl | rfl
    · exact impossible _ agrees
    · simp at time

/-- The first invocation can win with both replies observed. -/
public theorem first_can_win :
    Admits step initial [answered false won, answered true .reservationRefused]
      (fun s => s.reservation.held = {false}) :=
  ⟨_, schedule_self (by simp [answered]) (by simp [answered]) (by simp [answered]),
    by simp [Agrees, answered]; exact ⟨rfl, rfl⟩, rfl⟩

/-- With overlapping calls the one invoked second can win. -/
public theorem second_can_win :
    Admits step initial [answered false .reservationRefused, answered true won]
      (fun s => s.reservation.held = {true}) :=
  ⟨[answered true won, answered false .reservationRefused],
    ⟨by simp [answered], by simp [answered],
      ⟨fun _ => true, by simpa using List.Perm.swap (answered false .reservationRefused) (answered true won) []⟩,
      by simp [answered]⟩,
    by simp [Agrees, answered]; exact ⟨rfl, rfl⟩, rfl⟩

/-- Reusing an operation does not let its caller change work or let a
different claimant recover the receipt. Neither variant changes the charge. -/
public theorem mismatched_retries :
    let original := request false
    let held := (step initial original).2
    let altered := { original.request.descriptor with work := true }
    step held { original with request := { original.request with descriptor := altered } } =
      (.grant .conflict, held) ∧
    step held { original with request := { original.request with claimant := true } } =
      (.grant .claimantMismatch, held) :=
  ⟨rfl, rfl⟩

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
  · exact ⟨[], ⟨by simp [unanswered, pending], by simp [unanswered, pending],
      ⟨fun _ => false, by simp [unanswered, pending]⟩, by simp⟩, trivial, rfl⟩
  · intro b
    refine ⟨[⟨if b then 1 else 0, request b, none⟩], ⟨?_, ?_, ⟨fun n => n == (if b then 1 else 0), ?_⟩, ?_⟩,
      by simp [Agrees], ?_⟩ <;> cases b <;> simp [unanswered, pending]
    all_goals (change _ ∈ ({_} : Finset Bool); exact Finset.mem_singleton_self _)
  · rintro ⟨order, _, _, both⟩
    let last := order.foldl (fun s i => (step s i.call).2) initial
    have full : last.reservation.held = {true, false} := by
      ext b; cases b <;> simp [show ∀ b, b ∈ last.reservation.held from both]
    have bound : Capacity.load (fun (_ : Bool) (_ : Unit) => (1 : Nat)) last.reservation.held () ≤ 1 :=
      grants_preserve_capacity (fun _ (_ : Unit) => (1 : Nat)) (fun _ _ _ => 1)
        (fun _ _ => True) (fun _ _ => True) initial order
        (by simp [Capacity.withinCapacity, Capacity.load, initial]) ()
    simp [full, Capacity.load] at bound

end LastSlot
end Hydra.ConcurrentGrants

namespace Hydra.InvocationHistory

open ConcurrentGrants

variable {Call Model : Type*} {Reply : Type}
  {step : Model → Call → Reply × Model} {initial : Model}
  {history later : List (Invocation Call Reply)} {log suffix : List Call}

/-- One common order respects response precedence, produces the observed
replies and accounts for the exact committed sequence. Unanswered calls
may have committed. A retry is a separate occurrence of the same command. -/
public def Explains (step : Model → Call → Reply × Model) (initial : Model)
    (history : List (Invocation Call Reply)) (log : List Call) : Prop :=
  ∃ order, Schedule history order ∧ Agrees step initial order ∧ order.map Invocation.call = log

/-- Count occurrences even when the same command is submitted repeatedly.
Every answered call contributes, and the log never exceeds what was submitted. -/
public theorem Explains.bounds (h : Explains step initial history log) :
    ((history.filter (·.reply.isSome)).map Invocation.call).Subperm log ∧
      log.Subperm (history.map Invocation.call) := by
  obtain ⟨order, ⟨_, _, ⟨keep, perm⟩, _⟩, _, rfl⟩ := h
  have sub : (history.filter (·.reply.isSome)).Sublist
      (history.filter fun i => i.reply.isSome || keep i.start) :=
    List.sublist_filter_iff.mpr ⟨history.filter (·.reply.isSome), List.filter_sublist, by
      rw [List.filter_filter]; exact List.filter_congr fun i _ => by cases i.reply <;> simp⟩
  exact ⟨(sub.map _).subperm.trans (perm.symm.map _).subperm,
    (perm.map _).subperm.trans (List.filter_sublist.map _).subperm⟩

/-- Forgetting the command log recovers the ordinary final-state contract. -/
public theorem Explains.admits (h : Explains step initial history log) :
    Admits step initial history (· = log.foldl (fun s c => (step s c).2) initial) :=
  let ⟨order, sch, ok, eq⟩ := h; ⟨order, sch, ok, by rw [← eq, List.foldl_map]⟩

/-- A surplus of entries in any selected class forces a call without
a reply in every explaining order, even if an identical retry succeeded. -/
public theorem unanswered_of_surplus {order : List (Invocation Call Reply)}
    (schedule : Schedule history order) (p : Call → Bool)
    (more : ((history.filter (·.reply.isSome)).filter (p ∘ Invocation.call)).length <
      ((order.map Invocation.call).filter p).length) :
    ∃ i ∈ order, p i.call ∧ i.reply = none := by
  by_contra absent
  rw [List.filter_map, List.length_map] at more
  have answered : (order.filter (·.reply.isSome)).filter (p ∘ Invocation.call) =
      order.filter (p ∘ Invocation.call) := by
    rw [List.filter_filter]
    refine List.filter_congr fun i hi => ?_
    cases h : i.reply with
    | some _ => simp
    | none => simp [show ¬ p i.call from fun on => absent ⟨i, hi, on, h⟩]
  have kept := ((schedule.2.2.1.choose_spec.subperm.trans List.filter_sublist.subperm).filter
    (·.reply.isSome)).filter (p ∘ Invocation.call)
  rw [answered] at kept
  exact Nat.not_lt_of_le kept.length_le more

/-- Concatenate fixed orders without reassigning the entries of the first
order to later retries. -/
public theorem schedule_append {left right : List (Invocation Call Reply)}
    (first : Schedule history left) (second : Schedule later right)
    (distinct : (history.map Invocation.start).Disjoint (later.map Invocation.start))
    (compatible : ∀ i ∈ history, ∀ j ∈ later, ∀ r ∈ j.reply, i.start ≤ r.1) :
    Schedule (history ++ later) (left ++ right) := by
  have lsub := first.occurrences.1
  have rsub := second.occurrences.1
  obtain ⟨fresh, time, ⟨keep, p⟩, precedence⟩ := first
  obtain ⟨fresh', time', ⟨keep', q⟩, precedence'⟩ := second
  let both := fun n => if n ∈ history.map Invocation.start then keep n else keep' n
  refine ⟨by rw [List.map_append, List.nodup_append]; exact ⟨fresh, fresh', List.disjoint_iff_ne.mp distinct⟩,
    fun i hi => (List.mem_append.mp hi).elim (time i) (time' i), ⟨both, ?_⟩,
    List.pairwise_append.mpr ⟨precedence, precedence', fun i hi j hj => compatible i (lsub hi) j (rsub hj)⟩⟩
  rw [List.filter_append]
  refine (p.trans (List.Perm.of_eq (List.filter_congr fun i hi => by
    simp only [both, ite_eq_left (List.mem_map_of_mem hi)]))).append
    (q.trans (List.Perm.of_eq (List.filter_congr fun i hi => by
      simp only [both, ite_eq_right (List.disjoint_left.mp distinct.symm (List.mem_map_of_mem hi))])))

/-- Preserve each observed reply in the two given orders. -/
public theorem agrees_append {left right : List (Invocation Call Reply)}
    (first : Agrees step initial left)
    (second : Agrees step (left.foldl (fun s i => (step s i.call).2) initial) right) :
    Agrees step initial (left ++ right) := by
  induction left generalizing initial with
  | nil => exact second
  | cons _ _ ih => exact ⟨first.1, ih first.2 second⟩

/-- Continue the same serialization from its interpreted state. The two
cohorts have distinct invocation identities. Overlap is permitted so long
as no response in the second cohort precedes a start in the first. -/
public theorem Explains.append (first : Explains step initial history log)
    (second : Explains step (log.foldl (fun s c => (step s c).2) initial) later suffix)
    (distinct : (history.map Invocation.start).Disjoint (later.map Invocation.start))
    (compatible : ∀ i ∈ history, ∀ j ∈ later, ∀ r ∈ j.reply, i.start ≤ r.1) :
    Explains step initial (history ++ later) (log ++ suffix) := by
  obtain ⟨left, p, a, rfl⟩ := first
  obtain ⟨right, q, b, rfl⟩ := second
  exact ⟨left ++ right, schedule_append p q distinct compatible,
    agrees_append a (by simpa [List.foldl_map] using b), List.map_append⟩

/-- After promotion, only the continuation beyond a protected prefix needs
a new explanation. Its starting state must be the result of that prefix. -/
public theorem Explains.served {before after : AuthorityPromotion.State Call}
    {epoch : Nat} {snapshot : List Call}
    (first : Explains step initial history before.protectedLog)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    (read : after.CanServe epoch snapshot)
    (second : Explains step (before.protectedLog.foldl (fun s c => (step s c).2) initial)
      later (snapshot.drop before.protectedLog.length))
    (distinct : (history.map Invocation.start).Disjoint (later.map Invocation.start))
    (compatible : ∀ i ∈ history, ∀ j ∈ later, ∀ r ∈ j.reply, i.start ≤ r.1) :
    Explains step initial (history ++ later) snapshot := by
  obtain ⟨rest, rfl⟩ := AuthorityPromotion.State.served_prefix_of_steps steps read
  exact first.append (by simpa using second) distinct compatible

section Completion

open Hydra.Completion
open GrantRecovery (Request Receipt State)

variable {Op Worker Work : Type*} [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]
  {key : Key} {op : Op} {req : Request Worker Work} {receipt : Receipt}

/-- Completion commands use the same sequential interpretation as recovery. -/
public abbrev completion (state : State Op Worker Work) (cmd : Journal.Command Op Worker Work) :=
  cmd.run state

private theorem recorded_in_log (journal : Journal Op Worker Work)
    (recorded : journal.recover.records (key, op) = some ⟨req, receipt⟩) :
    Journal.Command.grant key op req ∈ journal := by
  induction journal using List.reverseRecOn with
  | nil => contradiction
  | append_singleton prior cmd ih =>
    have next : (cmd.run (Journal.recover prior)).2.records (key, op) = some ⟨req, receipt⟩ := by
      rw [← Journal.commit_refines]; exact recorded
    rw [List.mem_append]
    cases cmd with
    | reserve => exact .inl (ih next)
    | resolve =>
      refine .inl (ih ?_); simp only [Journal.Command.run, State.resolve] at next
      split at next <;> [exact next; (split at next <;> exact next)]
    | grant k o r =>
      simp only [Journal.Command.run, State.grant] at next
      split at next <;> try exact .inl (ih next)
      simp only [Prod.map, id_eq, GrantRecovery.State.remember, Semantics.WithReceipts.updateKey] at next
      split at next <;> try exact .inl (ih next)
      rename_i same; obtain ⟨rfl, rfl⟩ := Prod.mk.inj same; cases next; exact .inr (List.mem_singleton_self _)

/-- An exact receipt observed in an explained journal identifies an actual
grant invocation with that generation, operation, claimant and descriptor.
Conflicts and claimant mismatches are insufficient. -/
public theorem receipt_invoked
    {calls : List (Invocation (Journal.Command Op Worker Work) Journal.Reply)}
    {journal : Journal Op Worker Work}
    (h : Explains completion .empty calls journal)
    (seen : journal.recover.lookupGrantReceipt key op req = some (.recorded receipt)) :
    ∃ i ∈ calls, i.call = .grant key op req := by
  apply List.mem_map.mp; apply h.bounds.2.subset; apply recorded_in_log (receipt := receipt)
  simp only [State.lookupGrantReceipt, Option.map_eq_some_iff] at seen
  obtain ⟨⟨request, result⟩, stored, classification⟩ := seen
  unfold GrantRecovery.Record.classify at classification
  split at classification
  · contradiction
  · split at classification
    · cases classification; subst req; exact stored
    · contradiction

/-- A protected receipt, including a refusal or a grant whose own reply was
lost, comes from the original calls. Its exact retry at any later serving
snapshot returns the recorded result without changing current authority. -/
public theorem protected_receipt
    {calls : List (Invocation (Journal.Command Op Worker Work) Journal.Reply)}
    {before after : AuthorityPromotion.State (Journal.Command Op Worker Work)}
    (h : Explains completion .empty calls before.protectedLog)
    (seen : (Journal.recover before.protectedLog).lookupGrantReceipt key op req =
      some (.recorded receipt))
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    {epoch : Nat} {snapshot : Journal Op Worker Work}
    (read : after.CanServe epoch snapshot) :
    (∃ i ∈ calls, i.call = .grant key op req) ∧
      snapshot.recover.grant key op req = (.recorded receipt, snapshot.recover) := by
  obtain ⟨rest, rfl⟩ := AuthorityPromotion.State.served_prefix_of_steps steps read
  exact ⟨receipt_invoked h seen, State.lookupGrantReceipt_agrees_with_replay _ _ _ _
    (State.lookupGrantReceipt_survives_steps (Journal.steps_of_append _ rest) _ _ _ seen)⟩

/-- Promotion permits this suffix. The observed grant with a lost reply
has an explanation if it was invoked. The same protected prefix and served
receipt have no explanation from the reservation alone, or with an
unanswered grant naming another expected assignment. -/
public theorem promotion_requires_invocation :
    let key : Key := ⟨1, 0⟩
    let req : Request Unit Unit := ⟨(), none, ()⟩
    let reserve : Invocation (Journal.Command Unit Unit Unit) Journal.Reply :=
      ⟨0, .reserve key, some (1, .reserved)⟩
    let lost : Invocation (Journal.Command Unit Unit Unit) Journal.Reply :=
      ⟨2, .grant key () req, none⟩
    let prefixLog := [reserve.call]
    let snapshot : Journal Unit Unit Unit := prefixLog ++ [lost.call]
    let before : AuthorityPromotion.State _ := ⟨⟨1, prefixLog⟩, prefixLog, List.prefix_rfl⟩
    let after : AuthorityPromotion.State _ := ⟨⟨2, snapshot⟩, prefixLog, List.prefix_append _ _⟩
    Explains completion .empty [reserve] prefixLog ∧
      AuthorityPromotion.State.Step before after ∧ after.CanServe 2 snapshot ∧
      snapshot.recover.lookupGrantReceipt key () req = some (.recorded (.granted 0)) ∧
      Explains completion .empty [reserve, lost] snapshot ∧
      ¬ Explains completion .empty [reserve] snapshot ∧
      ¬ Explains completion .empty [reserve, { lost with call := .grant key () ⟨(), some 0, ()⟩ }]
        snapshot := by
  intro key req reserve lost prefixLog snapshot before after
  have first : Explains completion .empty [reserve] prefixLog :=
    ⟨[reserve], schedule_self (by simp) (by simp [reserve]) (by simp),
      by simp [Agrees, reserve, completion, Journal.Command.run], rfl⟩
  have step : AuthorityPromotion.State.Step before after :=
    .promote before ⟨2, snapshot⟩ ⟨Nat.lt_succ_self 1, List.prefix_append _ _⟩
  have serve : after.CanServe 2 snapshot := ⟨rfl, after.covers, List.prefix_rfl⟩
  refine ⟨first, step, serve, rfl,
    first.served (later := [lost]) (.single step) serve
      ⟨[lost], schedule_self (by simp) (by simp [lost]) (by simp), by simp [Agrees, lost], rfl⟩
      (by simp [reserve, lost]) (by simp [lost]),
    fun invented => by have bad := invented.bounds.2.length_le; simp [snapshot, prefixLog] at bad,
    fun substituted => by
      have bad := receipt_invoked (key := key) (op := ()) (req := req) (receipt := .granted 0) substituted rfl
      simp [reserve, req] at bad⟩

end Completion
end Hydra.InvocationHistory
