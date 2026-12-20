module

public import HydraAuthorityLaws.Execution.InvocationHistory
public import HydraAuthorityLaws.Execution.GrantRecovery.Assignment
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.AuthorizedCompletion
public import HydraAuthorityLaws.AuthorityHandoff
public import HydraAuthority.CompletionJournal
public import Mathlib.Order.Filter.AtTopBot.Basic
import all HydraAuthorityLaws.Execution.InvocationHistory
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all HydraAuthorityLaws.AuthorityHandoff
import all HydraAuthority.AuthorityPromotion
import all HydraAuthority.GrantProposal
import all HydraAuthority.CompletionJournal
import all HydraAuthorityLaws.CompletionJournal

/-!
# Protected assignment recovery

One history per pool. A command already carries the authenticated
claimant. The adapter must justify that binding, retained history and
the placement of each transaction, including unanswered effects.
-/

namespace Hydra.GrantAuthorization.Recovery

open Hydra.Completion Hydra.Completion.GrantRecovery
open ConcurrentGrants InvocationHistory Relation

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
public def lookup (s : Pool) (c : Call) :=
  s.ledger.lookupGrantReceipt c.key c.operation c.request

/-- Recover first, including when full. Only an unrecorded operation
competes for a new slot. A refused comparison takes none. -/
public def submit (slots : Nat) (s : Pool) (c : Call) : ReservedGrant.Result × Pool :=
  match lookup s c with
  | some r => (.grant r, s)
  | none =>
    if s.held.card < slots then
      let g := s.ledger.grant c.key c.operation c.request
      let held := match g.1 with
        | .recorded (.granted a) => insert (c.key, a) s.held
        | _ => s.held
      (.grant g.1, ⟨g.2, held⟩)
    else (.reservationRefused, s)

/-- Join the pending generation to its winning operation. Read the
assignment from that recorded row and check its hold at the same cut.
For a store without capacity filtering take the constantly true test. -/
public def available {Op Worker Descriptor : Type*} (ledger : State Op Worker Descriptor)
    (held : Key → Authorized.Assignment → Bool) (k : Key) : Option (Dispatch Op Worker Descriptor) :=
  match ledger.authority.read k, ledger.currentRecord k with
  | .pending, some (op, ⟨req, .granted a⟩) =>
    if held k a then some ⟨op, req.claimant, a, req.descriptor⟩ else none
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
public def run (slots : Nat) (log : List Command) : Pool :=
  log.foldl (fun s c => (step slots s c).2) empty

variable {slots : Nat} {s : Pool} {c : Call} {r : Receipt}

private theorem advance (s : Pool) (cmd : Command) :
    ReflTransGen State.Step s.ledger (step slots s cmd).2.ledger := by
  cases cmd with
  | reserve => exact .single (.reserve ..)
  | resolve => exact .single (.resolve ..)
  | grant c =>
    simp only [step, submit, Prod.map, id_eq]
    split <;> first | exact .refl | (split <;> first | exact .single (.grant ..) | exact .refl)
  | _ => exact .refl

private theorem extends_log (pre post : List Command) :
    ReflTransGen State.Step (run slots pre).ledger (run slots (pre ++ post)).ledger := by
  induction post using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton xs cmd ih =>
    simpa only [run, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      ih.trans (advance (slots := slots) (run slots (pre ++ xs)) cmd)

private theorem reached (slots : Nat) (log : List Command) :
    ReflTransGen State.Step .empty (run slots log).ledger :=
  extends_log (slots := slots) [] log

section Generic

variable {Op Worker Descriptor : Type*}
  [DecidableEq Op] [DecidableEq Worker] [DecidableEq Descriptor]

/-- Recover the descriptor of the current assignment, and only while
that exact assignment passes the hold test. -/
public theorem available_iff {ledger : State Op Worker Descriptor}
    (path : ReflTransGen State.Step .empty ledger)
    (held : Key → Authorized.Assignment → Bool) (k : Key) (w : Dispatch Op Worker Descriptor) :
    available ledger held k = some w ↔
      ledger.pendingDispatch k = some w ∧ held k w.assignment = true := by
  cases authority : ledger.authority k with
  | unknown | terminal =>
    simp [available, Authorized.State.read, Authorized.State.history, History.read, authority,
      Authorized.Entry.observe, State.pendingDispatch]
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
        simp [available, Authorized.State.read, Authorized.State.history, History.read,
          authority, Authorized.Entry.observe, row, State.pendingDispatch]
        exact ⟨by rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩, by rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩⟩

/-- At any authorized cut, recover each protected comparison, including a
refusal. At that same cut every pending assignment has an invoked winning
operation. Its exact descriptor is available iff its own hold is current.
Neither the original operation nor the winning one need have received
an answer. The current assignment may belong to a different worker. -/
public theorem serving_history
    {before after : AuthorityHandoff.State (Journal.Command Op Worker Descriptor)}
    {snapshot : Journal Op Worker Descriptor} {epoch : Nat}
    {calls later : List (Invocation (Journal.Command Op Worker Descriptor) Journal.Reply)}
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
    (path : ReflTransGen State.Step before after) (held : Key → Authorized.Assignment → Bool) :
    available after held k ≠ some old := by
  intro returned
  have pending := (available_iff (initial.trans path) held k old).mp returned
  have current := State.pending_dispatch_authority _ _ pending.1
  have bound := Authorized.State.assignmentCount_le_of_steps (State.authority_steps path) k
  simp only [Authorized.State.assignmentCount, current] at bound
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
        obtain ⟨_, _⟩ := Prod.mk.inj same
        obtain ⟨_, value⟩ := Semantics.WithReceipts.Record.mk.inj (Option.some.inj stored)
        have equal : submitted = c := by cases submitted; cases c; simp_all
        subst submitted
        exact ⟨rfl, room, by simp [step, submit, old, room, State.grant, fresh, State.remember, value]⟩

public abbrev Visit := Invocation Command Answer

private theorem origin (order : List Visit)
    (stored : (run slots (order.map Invocation.call)).ledger.records (c.key, c.operation) =
      some ⟨c.request, r⟩) :
    ∃ pre i post, order = pre ++ i :: post ∧ i.call = .grant c ∧
      let prior := run slots (pre.map Invocation.call)
      prior.ledger.records (c.key, c.operation) = none ∧ prior.held.card < slots ∧
      (step slots prior i.call).1 = .grant (.grant (.recorded r)) := by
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

private theorem at_visit {pre post : List Visit} {i : Visit}
    (ok : Agrees (step slots) s (pre ++ i :: post)) :
    ∀ reply ∈ i.reply,
      (step slots ((pre.map Invocation.call).foldl (fun t cmd => (step slots t cmd).2) s)
        i.call).1 = reply.2 := by
  induction pre generalizing s with
  | nil => exact ok.1
  | cons _ _ ih => exact ih ok.2

private theorem exact_record (seen : lookup s c = some (.recorded r)) :
    s.ledger.records (c.key, c.operation) = some ⟨c.request, r⟩ := by
  unfold lookup State.lookupGrantReceipt at seen
  obtain ⟨⟨request, result⟩, stored, classification⟩ := Option.map_eq_some_iff.mp seen
  unfold Record.classify at classification
  split at classification; · contradiction
  split at classification
  · next same => cases classification; rw [same]; exact stored
  · contradiction

/-- In each explaining order the first recording has an actual call
position. The comparison may be unanswered. A prior reserve or a
reservation refusal alone cannot account for the record. -/
public theorem receipt_origin {calls order : List Visit}
    (scheduled : Schedule calls order)
    (agrees : Agrees (step slots) empty order)
    (seen : lookup (run slots (order.map Invocation.call)) c = some (.recorded r)) :
    ∃ pre i post, order = pre ++ i :: post ∧ i ∈ calls ∧ i.call = .grant c ∧
      (∀ reply ∈ i.reply, reply.2 = .grant (.grant (.recorded r))) ∧
      let prior := run slots (pre.map Invocation.call)
      lookup prior c = none ∧ prior.held.card < slots ∧
      (step slots prior i.call).1 = .grant (.grant (.recorded r)) := by
  obtain ⟨pre, i, post, split, named, fresh, room, result⟩ := origin order (exact_record seen)
  refine ⟨pre, i, post, split, scheduled.occurrences.1 (by simp [split]), named,
    ?_, (State.lookupGrantReceipt_eq_none_iff ..).mpr fresh, room, result⟩
  rw [split] at agrees; exact fun reply hr => (at_visit agrees reply hr).symm.trans result

local notation "Writer" => AuthorityHandoff.State Command

private theorem preserved {pre : List Command}
    (seen : lookup (run slots pre) c = some (.recorded r)) (post : List Command) :
    lookup (run slots (pre ++ post)) c = some (.recorded r) :=
  State.lookupGrantReceipt_survives_steps (extends_log pre post) _ _ _ seen

/-- A protected comparison is necessary and sufficient for exact,
state-preserving replay at every authorized successor. Neither promotion
nor a newly full pool makes a refusal or grant fresh again. -/
public theorem protected_iff (before : Writer) (closed : before.admission = .fenced) :
    lookup (run slots before.authority.protectedLog) c = some (.recorded r) ↔
    ∀ (after : Writer) (epoch : Nat) (snapshot : List Command),
      ReflTransGen AuthorityHandoff.State.Step before after →
      after.CanAuthorize epoch snapshot →
      submit slots (run slots snapshot) c =
        (.grant (.recorded r), run slots snapshot) := by
  constructor
  · intro seen after epoch snapshot path auth
    obtain ⟨post, rfl⟩ := AuthorityPromotion.State.served_prefix_of_steps (AuthorityHandoff.State.refines path) auth.2
    exact replay_iff.mpr (preserved seen post)
  · intro all
    let epoch := before.authority.writer.epoch + 1
    let snapshot := before.authority.protectedLog
    exact replay_iff.mp (all (before.publish ⟨epoch, snapshot⟩ ⟨Nat.lt_succ_self _, List.prefix_rfl⟩)
      epoch snapshot (.single (.publish _ closed _ _))
      ⟨⟨(by decide : AuthorityHandoff.Admission.serving ≠ .fenced), rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩)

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
  obtain ⟨extra, rfl⟩ := AuthorityPromotion.State.served_prefix_of_steps (AuthorityHandoff.State.refines path) auth.2
  rw [List.drop_left] at suffix; obtain ⟨order, schedule, agrees, rfl⟩ := suffix; obtain ⟨first, ordered, valid, same⟩ := initial
  have both := agrees_append valid (by rw [← same, run, List.foldl_map] at agrees; exact agrees)
  refine ⟨first, order, schedule, rfl, same, schedule_append ordered schedule distinct compatible, both, fun i mem answer got => ?_⟩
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
  obtain ⟨post, eq⟩ := AuthorityPromotion.State.served_prefix_of_steps (AuthorityHandoff.State.refines path) auth.2
  have kept : lookup s c = some (.recorded r) := by unfold s; rw [← eq]; exact preserved seen post
  have pending : localState.retry = some c := GrantProposal.State.retry_after_unsettled_history c events unknown
  have replay := (replay_iff (slots := slots)).mpr kept
  refine ⟨pending, replay, ?_, fun request different => ?_⟩
  · have original : localState = .pending c := by cases h : localState <;> simp [h, GrantProposal.State.retry] at pending ⊢; exact pending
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

namespace Hydra.AuthorityHandoff

open Completion GrantRecovery Filter

section Replay

variable {Operation Claimant Descriptor : Type*}
  [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]

local notation "Writer" => Hydra.AuthorityHandoff.State (Journal.Command Operation Claimant Descriptor)
local notation "Log" => Journal Operation Claimant Descriptor

variable (key : Key) (operation : Operation) (request : Request Claimant Descriptor) (receipt : Receipt)

/-- At a fenced cut the protected journal contains this comparison exactly
when replay at every later authorized snapshot yields the receipt without
changing the recovered state. The minimal successor is a possible history. -/
public theorem protected_replay_iff (before : Writer) (closed : before.admission = .fenced) :
    (Journal.recover before.authority.protectedLog).lookupGrantReceipt key operation request = some (.recorded receipt) ↔
    ∀ (after : Writer) (epoch : Nat) (snapshot : Log),
      Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step before after →
      after.CanAuthorize epoch snapshot →
      snapshot.recover.grant key operation request = (.recorded receipt, snapshot.recover) := by
  constructor
  · intro saved after epoch snapshot steps auth
    obtain ⟨suffix, rfl⟩ := AuthorityPromotion.State.served_prefix_of_steps (Hydra.AuthorityHandoff.State.refines steps) auth.2
    exact GrantRecovery.State.lookupGrantReceipt_agrees_with_replay _ _ _ _
      (GrantRecovery.State.lookupGrantReceipt_survives_steps (Journal.steps_of_append _ suffix) key operation request saved)
  · intro all
    let snapshot : Log := before.authority.protectedLog; let epoch := before.authority.writer.epoch + 1
    have same := all (before.publish ⟨epoch, snapshot⟩ ⟨Nat.lt_succ_self _, List.prefix_rfl⟩)
      epoch snapshot (.single (.publish _ closed _ _)) ⟨⟨(by decide : Admission.serving ≠ .fenced), rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩
    cases found : snapshot.recover.lookupGrantReceipt key operation request with
    | none =>
      have absent := (GrantRecovery.State.lookupGrantReceipt_eq_none_iff ..).mp found
      have stored := GrantRecovery.State.fresh_grant_record _ _ _ request absent
      rw [same] at stored; exact absurd stored (by simp [absent])
    | some result => exact congrArg some (Prod.mk.inj (same ▸ GrantRecovery.State.lookupGrantReceipt_agrees_with_replay _ _ _ _ found)).1.symm

/-- A single hypothetical follow-up using another expected assignment
distinguishes a state-preserving replay from a fresh comparison. -/
public theorem replay_iff_changed_expectation
    (state : GrantRecovery.State Operation Claimant Descriptor)
    (expected : Option Authorized.Assignment) (changed : expected ≠ request.expected) :
    let follow : Journal.Command Operation Claimant Descriptor :=
      .grant key operation { request with expected }
    state.grant key operation request = (.recorded receipt, state) ↔
      Journal.repliesFrom state [.grant key operation request, follow] =
        .grant (.recorded receipt) :: Journal.repliesFrom state [follow] := by
  intro follow; constructor
  · intro same; simp only [Journal.repliesFrom, Journal.Command.run, same, Prod.map, id_eq]
  · intro pair
    have different : { request with expected } ≠ request := fun eq => changed (congrArg Request.expected eq)
    unfold follow at pair
    simp only [Journal.repliesFrom, Journal.Command.run, Prod.map, id_eq, List.cons.injEq, Journal.Reply.grant.injEq] at pair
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
  constructor
  · intro same rest; simp only [Journal.repliesFrom, Journal.Command.run, same, Prod.map, id_eq]
  · intro replies
    let expected := match request.expected with | none => some 0 | some _ => none
    exact (replay_iff_changed_expectation key operation request receipt state expected
      (by cases h : request.expected <;> simp [expected, h])).mpr (replies _)

/-- Detect a protected comparison using command replies alone. Inserting
the retry before any finite continuation adds exactly the original reply
and leaves the remaining replies unchanged. -/
public theorem protected_replay_replies_iff (before : Writer) (closed : before.admission = .fenced) :
    (Journal.recover before.authority.protectedLog).lookupGrantReceipt key operation request =
      some (.recorded receipt) ↔
    ∀ (after : Writer) (epoch : Nat) (snapshot : Log),
      Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step before after →
      after.CanAuthorize epoch snapshot →
      ∀ rest : Log, Journal.repliesFrom snapshot.recover (.grant key operation request :: rest) =
        .grant (.recorded receipt) :: Journal.repliesFrom snapshot.recover rest := by
  rw [protected_replay_iff key operation request receipt before closed]; simp only [replay_iff_replies]

/-- A fresh refusal and its identical retry can both match the original
refusal. Changing the expectation distinguishes a new comparison from
the replay of a retained one. -/
public theorem repeated_refusal_without_record :
    let key : Key := ⟨0, 0⟩
    let request : Request Unit Unit := ⟨(), some 0, ()⟩
    let cut : Journal Unit Unit Unit := [.reserve key]
    let retry : Journal.Command Unit Unit Unit := .grant key () request
    let changed : Journal.Command Unit Unit Unit := .grant key () { request with expected := none }
    cut.recover.lookupGrantReceipt key () request = none ∧
      Journal.repliesFrom cut.recover [retry, retry, changed] =
        [.grant (.recorded .rejected), .grant (.recorded .rejected), .grant .conflict] ∧
      Journal.repliesFrom cut.recover [changed] = [.grant (.recorded (.granted 0))] :=
  ⟨rfl, rfl, rfl⟩

/-- Recurring joint opportunities suffice even when epochs change between
attempts. This describes the comparison at the authorized cut. Transport
and eventual delivery of its reply are separate premises. -/
public theorem recurring_replay (run : Nat → Writer) (cut : Nat)
    (history : ∀ i, Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step (run i) (run (i + 1)))
    (closed : (run cut).admission = .fenced)
    (saved : (Journal.recover (run cut).authority.protectedLog).lookupGrantReceipt key operation request =
      some (.recorded receipt))
    (attempt : Nat → Nat → Log → Prop)
    (joint : ∃ᶠ i in atTop, ∃ epoch snapshot, attempt i epoch snapshot ∧
      (run i).CanAuthorize epoch snapshot) :
    ∃ᶠ i in atTop, ∃ epoch snapshot, attempt i epoch snapshot ∧
      (run i).CanAuthorize epoch snapshot ∧ (run cut).authority.writer.epoch < epoch ∧
      snapshot.recover.grant key operation request = (.recorded receipt, snapshot.recover) := by
  refine (joint.and_eventually (eventually_ge_atTop cut)).mono ?_
  rintro i ⟨⟨epoch, snapshot, tried, served⟩, later⟩
  have steps : Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step (run cut) (run i) :=
    Nat.rel_of_forall_rel_succ_of_le (Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step) history later
  have le := (AuthorityPromotion.State.preserves_of_steps (Hydra.AuthorityHandoff.State.refines steps)).1
  exact ⟨epoch, snapshot, tried, served, Nat.lt_of_le_of_ne (le.trans_eq served.1.2.symm)
    (fun same => Hydra.AuthorityHandoff.State.cached_route_fenced closed steps (same.symm ▸ served.1)),
    (protected_replay_iff key operation request receipt _ closed).mp saved _ _ _ steps served⟩

/-- A successor can repeat the same successful comparison from a shorter
protected prefix. It returns the same assignment but creates a new record. -/
public theorem same_reply_fresh_comparison :
    let key : Key := ⟨0, 0⟩
    let request : Request Unit Unit := ⟨(), none, ()⟩
    let cut : Journal Unit Unit Unit := [.reserve key]
    let full : Journal Unit Unit Unit := cut ++ [.grant key () request]
    let before : Hydra.AuthorityHandoff.State (Journal.Command Unit Unit Unit) :=
      ⟨⟨⟨1, full⟩, cut, List.prefix_append _ _⟩, .fenced⟩
    let after : Hydra.AuthorityHandoff.State (Journal.Command Unit Unit Unit) :=
      ⟨⟨⟨2, cut⟩, cut, List.prefix_rfl⟩, .serving⟩
    before.Step after ∧ after.CanAuthorize 2 cut ∧
      full.recover.lookupGrantReceipt key () request = some (.recorded (.granted 0)) ∧
      cut.recover.lookupGrantReceipt key () request = none ∧
      (cut.recover.grant key () request).1 = .recorded (.granted 0) ∧
      (cut.recover.grant key () request).2 ≠ cut.recover := by
  intro key request cut full before after
  refine ⟨.publish before rfl ⟨2, cut⟩ ⟨by decide, List.prefix_rfl⟩,
    ⟨⟨by decide, rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩, rfl, rfl, rfl, fun same => ?_⟩
  cases (congrArg (fun state => state.lookupGrantReceipt key () request) same :
    some (.recorded (.granted 0) : Result) = none)

end Replay

end Hydra.AuthorityHandoff
