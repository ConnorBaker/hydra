module

public import HydraFoundationProof.WP

public import HydraWebGatewayLaws.Jobsets.NotificationBackend
public import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import all HydraWebGatewayLaws.Jobsets.NotificationBackend
import all HydraWebGatewayLaws.Jobsets.NotificationRecovery
import all HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import all HydraNotifications.Notifications
public import HydraNotificationsLaws.Notifications
import all HydraNotifications.Notifications.BuildDecisions
public import HydraNotificationsLaws.Notifications.BuildDecisions
import all HydraNotifications.Notifications.Subscribers
public import HydraNotificationsLaws.Notifications.Subscribers

/-! Finite concurrent histories of returned writes at a fixed pair of
notification journals. A caller observes its own ordered replies. -/

namespace Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving

open Hydra.Controller.Notifications BuildDecisions JournalJson Hydra.Semantics
open BuildDecisions.V1 (outboxScope inboxScope)
open scoped Hydra.Controller.Notifications.OccurrenceJson
open Backend Recovery Hydra.BackendSubstitution.Refinement

open Hydra.WP
local notation "History" => State (Event × Subscriber) Subscriber Payload Row

/-- The two writes made during delivery. Each targets a different journal. -/
public inductive Operation where
  /-- Submit the occurrence to the inbox. -/
  | deposit
  /-- Acknowledge the occurrence with its own verified receipt. -/
  | submit

/-- One caller can make several attempts against the same slot. -/
public structure Call where
  /-- Worker identity within this interval. -/
  caller : Nat
  /-- Which journal is being written. -/
  operation : Operation
  /-- Exact occurrence, including its binding. -/
  row : Row

/-- Keep the entire call with its answer, including the proposed binding. -/
public abbrev Answer := Call × WriteResult

/-- Replay writes at their linearization points. This computes the journal
effects, independently of whether a worker was authorized to issue them. -/
public def write (c : Cut) (a : Call) : Answer × Cut :=
  match a.operation with
  | .deposit =>
    let p := c.inbox.record a.row.id a.row.binding
    ((a, p.1), {c with inbox := p.2})
  | .submit =>
    let p := c.sender.acknowledge a.row.id a.row.binding a.row
    ((a, p.1), {c with sender := p.2})

/-- Scope and client selection stay fixed for this comparison. Each
caller uses its own pair of reopened handles at the same two histories. -/
public structure Route where
  /-- Publisher history used in the outbox scope. -/
  history : String
  /-- Subscriber name and generation. -/
  subscriber : Subscriber
  /-- Handles for the continuing outbox. -/
  publisher : Nat → Client
  /-- Handles for the continuing inbox. -/
  recipient : Nat → Client

/-- Evidence for one answered SQL write. At a submission the receipt
must have been verified against the continuing inbox. The environment
supplies the order, the protected histories and the untouched frame. -/
public inductive Returned (route : Route) (a b : Snapshot) (call : Call) (reply : WriteResult) : Prop where
  /-- The inbox answered and the outbox did not change. -/
  | deposit {s t : World} (op : call.operation = .deposit)
      (sql : Record (route.recipient call.caller) inboxScope a.tables.inbox b.tables.inbox
        a.cut.inbox call.row s t)
      (answer : ((route.recipient call.caller).store inboxScope).record call.row s = .ok reply t)
      (frame : b.tables.outbox = a.tables.outbox)
  /-- The outbox answered a verified submission and the inbox stayed fixed during the write. -/
  | submit {s t u : World} {prior : Raw} {view : History}
      (op : call.operation = .submit)
      (rep : Represents prior view)
      (read : Lookup (route.recipient call.caller) inboxScope prior view call.row.id s t)
      (verified : (BuildDecisions.receiver route.history route.subscriber
        ((route.recipient call.caller).store inboxScope)).verify call.row call.row s = .ok true t)
      (since : Relation.ReflTransGen Incoming prior a.tables.inbox)
      (sql : Acknowledge (route.publisher call.caller) (outboxScope route.history route.subscriber)
        a.tables.outbox b.tables.outbox a.cut.sender call.row t u)
      (answer : ((route.publisher call.caller).store (outboxScope route.history route.subscriber)).acknowledge
        call.row call.row t = .ok reply u)
      (frame : b.tables.inbox = a.tables.inbox)

variable {route : Route} {a b : Snapshot} {call : Call} {reply : WriteResult}

private theorem sameCut (fmt : Format) {db : Tables} {x y : Cut}
    (l : Models db x) (r : Models db y) : x = y := by
  have left := l.sender.unique r.sender fmt.destination fmt.payload fmt.receipt
  have right := l.recipient.unique r.recipient fmt.destination fmt.payload fmt.receipt
  cases x; cases y
  exact congrArg₂ Cut.mk left right

private theorem Returned.step (fmt : Format)
    (history : call.row.id.1.history = route.history) (sub : call.row.id.2 = route.subscriber)
    (h : Returned route a b call reply) :
    write a.cut call = ((call, reply), b.cut) ∧ Commit a.tables b.tables := by
  cases h with
  | deposit op sql answer frame =>
    rw [sql.answer] at answer
    cases answer
    have effect := sql.effect
    have db : b.tables = {a.tables with inbox := (a.tables.inbox.record (encodeRow call.row).id (encodeRow call.row).binding).2} := by
      exact congrArg₂ Tables.mk frame effect
    refine ⟨?_, db.symm ▸ Commit.recipient a.tables _ (.deposit _ call.row)⟩
    simp only [write, op, Prod.mk.injEq, true_and]
    apply sameCut fmt _ b.model
    constructor
    · rw [frame]; exact a.model.sender
    · rw [effect]; exact (a.model.recipient.record fmt.key fmt.destination fmt.payload call.row).2
  | submit op rep read verified since sql answer frame =>
    rw [sql.answer] at answer
    cases answer
    have effect := sql.effect
    rw [← history, ← sub] at verified
    have db : b.tables = {a.tables with outbox :=
        (a.tables.outbox.acknowledge (encodeRow call.row).id (encodeRow call.row).binding (encode call.row)).2} := by
      exact congrArg₂ Tables.mk effect frame
    refine ⟨?_, db.symm ▸ Commit.submit a.tables call.row call.row rep read verified since⟩
    simp only [write, op, Prod.mk.injEq, true_and]
    apply sameCut fmt _ b.model
    constructor
    · rw [effect]
      exact (a.model.sender.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt call.row call.row).2
    · rw [frame]; exact a.model.recipient

/-- One supplied order of returned writes. The same snapshots explain
every caller. The deployment must exclude hidden or other intervening writes. -/
public inductive Trace (route : Route) : Snapshot → List Answer → Snapshot → Prop where
  /-- No returned writes and no change. -/
  | nil (a : Snapshot) : Trace route a [] a
  /-- Prepend one scoped callback at the first cut of the remaining history. -/
  | cons {a b c : Snapshot} {call : Call} {reply : WriteResult} {rest : List Answer}
      (history : call.row.id.1.history = route.history) (sub : call.row.id.2 = route.subscriber)
      (one : Returned route a b call reply) (more : Trace route b rest c) :
      Trace route a ((call, reply) :: rest) c

/-- Refine the joint order before projecting individual callers. -/
public theorem Trace.refines (fmt : Format) {answers : List Answer}
    (h : Trace route a answers b) :
    execute write a.cut (answers.map Prod.fst) = (answers, b.cut) ∧ Path a.cut b.cut := by
  suffices execute write a.cut (answers.map Prod.fst) = (answers, b.cut) ∧
      Relation.ReflTransGen Commit a.tables b.tables from
    ⟨this.1, interval fmt a.model this.2⟩
  induction h with
  | nil => exact ⟨rfl, .refl⟩
  | cons history sub one _ ih =>
    obtain ⟨step, effect⟩ := one.step fmt history sub
    exact ⟨by simp only [List.map_cons, execute_cons, step, ih.1], ih.2.head effect⟩

private def change (op : Operation) (h : History) (r : Row) : WriteResult × History :=
  match op with
  | .deposit => h.record r.id r.binding
  | .submit => h.acknowledge r.id r.binding r

private theorem local_change (op : Operation) (h : History) (r : Row) :
    change op h r =
      let result := change op (fun _ => h r.id) r
      (result.1, Function.update h r.id (result.2 r.id)) := by
  cases op with
  | deposit =>
    cases found : h r.id with
    | none =>
      simp [change, TwoStageLedger.Keyed.State.record, found]
      funext k; by_cases hk : k = r.id <;>
        simp [TwoStageLedger.Keyed.updateEntry, Function.update, hk]
    | some entry =>
      by_cases eq : entry.binding = r.binding <;>
        simp [change, TwoStageLedger.Keyed.State.record, found, eq]
  | submit =>
    cases found : h r.id with
    | none =>
      simp [change, TwoStageLedger.Keyed.State.acknowledge, found]
    | some entry =>
      by_cases eq : entry.binding = r.binding <;> cases receipt : entry.receipt <;>
        simp [change, TwoStageLedger.Keyed.State.acknowledge, found, receipt, eq]
      funext k; by_cases hk : k = r.id <;>
        simp [TwoStageLedger.Keyed.updateEntry, Function.update, hk]

private theorem disjoint (op : Operation) (h : History) (r s : Row) (different : r.id ≠ s.id) :
    (change op (change op h r).2 s).1 = (change op h s).1 ∧
    (change op (change op h r).2 s).2 = (change op (change op h s).2 r).2 := by
  rw [local_change op (change op h r).2 s, local_change op (change op h s).2 r,
    local_change op h r, local_change op h s]
  simp only [Function.update_of_ne different, Function.update_of_ne different.symm]
  exact ⟨trivial, Function.update_comm different _ _ _⟩

/-- Adjacent writes by different callers to different journal slots.
This relation compares model executions. It does not grant authorization. -/
public inductive Swap : List Call → List Call → Prop where
  /-- Exchange two independent writes at the front. -/
  | pair (x y : Call) (tail : List Call) (workers : x.caller ≠ y.caller)
      (slots : x.operation ≠ y.operation ∨ x.row.id ≠ y.row.id) :
      Swap (x :: y :: tail) (y :: x :: tail)
  /-- Preserve a common earlier write. -/
  | under (x : Call) {left right : List Call} (rest : Swap left right) :
      Swap (x :: left) (x :: right)

private theorem independent (c : Cut) (x y : Call)
    (slots : x.operation ≠ y.operation ∨ x.row.id ≠ y.row.id) :
    (write (write c x).2 y).1 = (write c y).1 ∧
    (write (write c x).2 y).2 = (write (write c y).2 x).2 := by
  cases hx : x.operation <;> cases hy : y.operation
  · have h := disjoint .deposit c.inbox x.row y.row (slots.resolve_left (by rw [hx, hy]; simp))
    exact ⟨by simp only [write, hx, hy]; exact congrArg (Prod.mk y) h.1,
      by simp only [write, hx, hy]; exact congrArg (Cut.mk c.sender) h.2⟩
  · simp [write, hx, hy]
  · simp [write, hx, hy]
  · have h := disjoint .submit c.sender x.row y.row (slots.resolve_left (by rw [hx, hy]; simp))
    exact ⟨by simp only [write, hx, hy]; exact congrArg (Prod.mk y) h.1,
      by simp only [write, hx, hy]; exact congrArg (fun s => Cut.mk s c.inbox) h.2⟩

/-- Project the supplied linearization order to one caller, retaining the
full requests and their replies. -/
public def observe (worker : Nat) (answers : List Answer) : List Answer :=
  answers.filter fun a => a.1.caller == worker

private theorem Swap.preserve {l r : List Call} (swap : Swap l r) (worker : Nat) (c : Cut) :
    (execute write c l).map (observe worker) id = (execute write c r).map (observe worker) id := by
  induction swap generalizing c with
  | pair x y tail workers slots =>
    obtain ⟨left, state⟩ := independent c x y slots
    have right := (independent c y x (slots.imp Ne.symm Ne.symm)).1
    have tag (a : Call) : (write c a).1.1 = a := by unfold write; split <;> rfl
    simp only [execute_cons, left, right, state, Prod.map, observe, List.filter_cons, tag]
    by_cases h : x.caller = worker
    · have other : y.caller ≠ worker := h ▸ workers.symm
      simp [h, other]
    · simp [h]
  | under x rest ih =>
    have h := ih (write c x).2
    have p := congrArg Prod.fst h
    have q := congrArg Prod.snd h
    simp only [Prod.map_fst, Prod.map_snd, id_eq, observe] at p q
    simp only [execute_cons, Prod.map, id_eq, observe, List.filter_cons, p, q]

/-- Compare *two* authorized linearizations. Different SQL clients can
serve each. The initial pair of histories and the two scopes must agree. -/
public theorem substitute {publisher recipient : Nat → Client} {x y : Snapshot} {left right : List Answer}
    (fmt : Format) (first : Trace route a left b)
    (second : Trace {route with publisher, recipient} x right y)
    (initial : a.cut = x.cut)
    (order : Relation.ReflTransGen Swap (left.map Prod.fst) (right.map Prod.fst))
    (worker : Nat) :
    observe worker left = observe worker right ∧ b.cut = y.cut := by
  have equal {l r : List Call} (moves : Relation.ReflTransGen Swap l r) :
      (execute write a.cut l).map (observe worker) id =
        (execute write a.cut r).map (observe worker) id := by
    induction moves with
    | refl => rfl
    | tail _ swap ih => exact ih.trans (swap.preserve worker a.cut)
  have result := equal order
  rw [(first.refines fmt).1, initial, (second.refines fmt).1] at result
  exact Prod.mk.inj result

/-- An isolated caller can win both writes. -/
public theorem isolated (c : Cut) (r : Row) (w : Nat)
    (owed : c.sender r.id = some ⟨r.binding, none⟩) (fresh : c.inbox r.id = none) :
    (execute write c [⟨w, .deposit, r⟩, ⟨w, .submit, r⟩]).1 =
      [(⟨w, .deposit, r⟩, .recorded), (⟨w, .submit, r⟩, .recorded)] := by
  simp [execute_cons, write, TwoStageLedger.Keyed.State.record,
    TwoStageLedger.Keyed.State.acknowledge, owed, fresh]
  rfl

/-- When the first depositor pauses, a second worker can win the
acknowledgement. The two first writes need not belong to one caller. -/
public theorem split_winners (c : Cut) (r : Row) (w v : Nat)
    (owed : c.sender r.id = some ⟨r.binding, none⟩) (fresh : c.inbox r.id = none) :
    (execute write c [⟨w, .deposit, r⟩, ⟨v, .deposit, r⟩, ⟨v, .submit, r⟩, ⟨w, .submit, r⟩]).1 =
      [(⟨w, .deposit, r⟩, .recorded), (⟨v, .deposit, r⟩, .replayed),
       (⟨v, .submit, r⟩, .recorded), (⟨w, .submit, r⟩, .replayed)] := by
  simp [execute_cons, write, TwoStageLedger.Keyed.State.record,
    TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, owed, fresh]
  rfl

private theorem needs_empty (c : Cut) (calls : List Call) (r : Row) (w : Nat)
    (won : (⟨w, .deposit, r⟩, .recorded) ∈ (execute write c calls).1) :
    c.inbox r.id = none := by
  induction calls generalizing c with
  | nil => exact False.elim (List.not_mem_nil won)
  | cons x xs ih =>
    rw [execute_cons] at won
    rcases List.mem_cons.mp won with here | later
    · cases x with
      | mk i op row =>
        cases op <;> simp [write] at here
        obtain ⟨⟨_, rfl⟩, status⟩ := here
        cases found : c.inbox r.id with
        | none => rfl
        | some e =>
          rw [TwoStageLedger.Keyed.State.record_known _ _ _ _ found] at status
          split at status <;> contradiction
    · have empty := ih _ later
      unfold write at empty
      split at empty
      · unfold TwoStageLedger.Keyed.State.record at empty
        split at empty
        · by_cases same : r.id = x.row.id
          · simp [TwoStageLedger.Keyed.updateEntry, same] at empty
          · simpa [TwoStageLedger.Keyed.updateEntry, same] using empty
        · exact empty
      · exact empty

/-- No product of two isolated winners is a shared history. This holds
even with arbitrarily many intervening returned writes. -/
public theorem exclusive (c : Cut) (calls : List Call) (r : Row) (w v : Nat)
    (first : (⟨w, .deposit, r⟩, .recorded) ∈ (execute write c calls).1)
    (second : (⟨v, .deposit, r⟩, .recorded) ∈ (execute write c calls).1) : w = v := by
  induction calls generalizing c with
  | nil => exact False.elim (List.not_mem_nil first)
  | cons x xs ih =>
    rw [execute_cons] at first second
    have unique (i j : Nat) (here : (⟨i, .deposit, r⟩, .recorded) = (write c x).1)
        (later : (⟨j, .deposit, r⟩, .recorded) ∈ (execute write (write c x).2 xs).1) : False := by
      have key : x = ⟨i, .deposit, r⟩ := by
        have h := congrArg Prod.fst here
        unfold write at h
        split at h <;> exact h.symm
      subst x
      have empty := needs_empty _ _ _ _ later
      have start := needs_empty c (⟨i, .deposit, r⟩ :: xs) r i
        (by rw [execute_cons]; exact List.mem_cons.mpr (.inl here))
      simp [write, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, start] at empty
    rcases List.mem_cons.mp first with a | a <;> rcases List.mem_cons.mp second with b | b
    · exact congrArg (fun p : Answer => p.1.caller) (a.trans b.symm)
    · exact (unique _ _ a b).elim
    · exact (unique _ _ b a).elim
    · exact ih _ a b

/-- Swapping independent storage effects can invalidate the protocol.
An acknowledgement at the empty inbox cut has no authorized path. -/
public theorem missing_admission (c : Cut) (r : Row) (w : Nat)
    (owed : c.sender r.id = some ⟨r.binding, none⟩) (fresh : c.inbox r.id = none) :
    ¬ Path c (write c ⟨w, .submit, r⟩).2 := by
  intro path
  have h := recover owed path
  simp [write, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry,
    owed, Admitted, fresh] at h

end Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving
