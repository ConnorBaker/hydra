module

public import HydraWebGatewayLaws.Jobsets.Notifications
public import HydraNotificationsLaws.Notifications.Subscribers
public import HydraNotificationsPostgresLaws.Refinement
public import HydraNotificationsSQLiteLaws.Recovery
public import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import all HydraWebGatewayLaws.Jobsets.Notifications
import all HydraWeb.Jobsets.Notifications
import all HydraNotifications.Notifications.Runtime
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Subscribers
import all HydraNotifications.Notifications.BuildDecisions
import all HydraNotifications.Notifications.Inbox
import all HydraNotificationsPostgres.Postgres
import all HydraNotificationsSQLite.SQLite
import all HydraCompletionLaws.Execution.BackendSubstitution.Refinement
public import HydraWebGatewayLaws.Jobsets.NotificationRecovery.Core
import all HydraWebGatewayLaws.Jobsets.NotificationRecovery.Core

namespace Hydra.Web.Jobsets.BuildNotifications.Subscription

/-! Finite concurrent histories of returned writes at a fixed pair of
notification journals. A caller observes its own ordered replies. -/

namespace Interleaving

open Hydra.Controller.Notifications BuildDecisions JournalJson Hydra.Semantics
open BuildDecisions.V1 (outboxScope inboxScope)
open scoped Hydra.Controller.Notifications.OccurrenceJson
open Backend _root_.Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery Hydra.BackendSubstitution.Refinement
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
  | .deposit => let p := c.inbox.record a.row.id a.row.binding; ((a, p.1), {c with inbox := p.2})
  | .submit => let p := c.sender.acknowledge a.row.id a.row.binding a.row; ((a, p.1), {c with sender := p.2})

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
      (sql : Record (route.recipient call.caller) inboxScope a.tables.inbox b.tables.inbox a.cut.inbox call.row s t)
      (answer : ((route.recipient call.caller).store inboxScope).record call.row s = .ok reply t)
      (frame : b.tables.outbox = a.tables.outbox)
  /-- The outbox answered a verified submission and the inbox stayed fixed during the write. -/
  | submit {s t u : World} {prior : Raw} {view : History} (op : call.operation = .submit) (rep : Represents prior view)
      (read : Lookup (route.recipient call.caller) inboxScope prior view call.row.id s t)
      (verified : (BuildDecisions.receiver route.history route.subscriber
        ((route.recipient call.caller).store inboxScope)).verify call.row call.row s = .ok true t)
      (since : Relation.ReflTransGen Incoming prior a.tables.inbox)
      (sql : Acknowledge (route.publisher call.caller) (outboxScope route.history route.subscriber)
        a.tables.outbox b.tables.outbox a.cut.sender call.row t u)
      (answer : ((route.publisher call.caller).store (outboxScope route.history route.subscriber)).acknowledge
        call.row call.row t = .ok reply u) (frame : b.tables.inbox = a.tables.inbox)

variable {route : Route} {a b : Snapshot} {call : Call} {reply : WriteResult}

private theorem Returned.step (fmt : Format) (history : call.row.id.1.history = route.history)
    (sub : call.row.id.2 = route.subscriber) (h : Returned route a b call reply) :
    write a.cut call = ((call, reply), b.cut) ∧ Commit a.tables b.tables := by
  cases h with
  | deposit op sql answer frame =>
    rw [sql.answer] at answer; cases answer
    have db : b.tables = {a.tables with inbox := (a.tables.inbox.record (encodeRow call.row).id (encodeRow call.row).binding).2} :=
      congrArg₂ Tables.mk frame sql.effect
    refine ⟨?_, db.symm ▸ Commit.recipient a.tables _ (.deposit _ call.row)⟩
    simp only [write, op, Prod.mk.injEq, true_and]
    exact sameCut fmt ⟨frame ▸ a.model.sender, sql.effect ▸ (a.model.recipient.record fmt.key fmt.destination fmt.payload call.row).2⟩ b.model
  | submit op rep read verified since sql answer frame =>
    rw [sql.answer] at answer; cases answer; rw [← history, ← sub] at verified
    have db : b.tables = {a.tables with outbox :=
        (a.tables.outbox.acknowledge (encodeRow call.row).id (encodeRow call.row).binding (encode call.row)).2} :=
      congrArg₂ Tables.mk sql.effect frame
    refine ⟨?_, db.symm ▸ Commit.submit a.tables call.row call.row rep read verified since⟩
    simp only [write, op, Prod.mk.injEq, true_and]
    exact sameCut fmt ⟨sql.effect ▸ (a.model.sender.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt call.row call.row).2, frame ▸ a.model.recipient⟩ b.model

/-- One supplied order of returned writes. The same snapshots explain
every caller. The deployment must exclude hidden or other intervening writes. -/
public inductive Trace (route : Route) : Snapshot → List Answer → Snapshot → Prop where
  /-- No returned writes and no change. -/
  | nil (a : Snapshot) : Trace route a [] a
  /-- Prepend one scoped callback at the first cut of the remaining history. -/
  | cons {a b c : Snapshot} {call : Call} {reply : WriteResult} {rest : List Answer}
      (history : call.row.id.1.history = route.history) (sub : call.row.id.2 = route.subscriber)
      (one : Returned route a b call reply) (more : Trace route b rest c) : Trace route a ((call, reply) :: rest) c

/-- Refine the joint order before projecting individual callers. -/
public theorem Trace.refines (fmt : Format) {answers : List Answer} (h : Trace route a answers b) :
    execute write a.cut (answers.map Prod.fst) = (answers, b.cut) ∧ Path a.cut b.cut := by
  suffices execute write a.cut (answers.map Prod.fst) = (answers, b.cut) ∧ Relation.ReflTransGen Commit a.tables b.tables from
    ⟨this.1, interval fmt a.model this.2⟩
  induction h with
  | nil => exact ⟨rfl, .refl⟩
  | cons history sub one _ ih =>
    obtain ⟨step, effect⟩ := one.step fmt history sub
    exact ⟨by simp only [List.map_cons, execute_cons, step, ih.1], ih.2.head effect⟩

private def change (op : Operation) (h : History) (r : Row) : WriteResult × History :=
  match op with | .deposit => h.record r.id r.binding | .submit => h.acknowledge r.id r.binding r

private theorem local_change (op : Operation) (h : History) (r : Row) :
    change op h r = let res := change op (fun _ => h r.id) r; (res.1, Function.update h r.id (res.2 r.id)) := by
  cases op with
  | deposit =>
    cases found : h r.id with
    | none => simp [change, TwoStageLedger.Keyed.State.record, found]; funext k; by_cases hk : k = r.id <;> simp [TwoStageLedger.Keyed.updateEntry, Function.update, hk]
    | some entry => by_cases eq : entry.binding = r.binding <;> simp [change, TwoStageLedger.Keyed.State.record, found, eq]
  | submit =>
    cases found : h r.id with
    | none => simp [change, TwoStageLedger.Keyed.State.acknowledge, found]
    | some entry =>
      by_cases eq : entry.binding = r.binding <;> cases receipt : entry.receipt <;>
        simp [change, TwoStageLedger.Keyed.State.acknowledge, found, receipt, eq]
      funext k; by_cases hk : k = r.id <;> simp [TwoStageLedger.Keyed.updateEntry, Function.update, hk]

private theorem disjoint (op : Operation) (h : History) (r s : Row) (different : r.id ≠ s.id) :
    (change op (change op h r).2 s).1 = (change op h s).1 ∧
    (change op (change op h r).2 s).2 = (change op (change op h s).2 r).2 := by
  rw [local_change op (change op h r).2 s, local_change op (change op h s).2 r, local_change op h r, local_change op h s]
  simp only [Function.update_of_ne different, Function.update_of_ne different.symm]
  exact ⟨trivial, Function.update_comm different _ _ _⟩

/-- Adjacent writes by different callers to different journal slots.
This relation compares model executions. It does not grant authorization. -/
public inductive Swap : List Call → List Call → Prop where
  /-- Exchange two independent writes at the front. -/
  | pair (x y : Call) (tail : List Call) (workers : x.caller ≠ y.caller)
      (slots : x.operation ≠ y.operation ∨ x.row.id ≠ y.row.id) : Swap (x :: y :: tail) (y :: x :: tail)
  /-- Preserve a common earlier write. -/
  | under (x : Call) {left right : List Call} (rest : Swap left right) : Swap (x :: left) (x :: right)

private theorem independent (c : Cut) (x y : Call) (slots : x.operation ≠ y.operation ∨ x.row.id ≠ y.row.id) :
    (write (write c x).2 y).1 = (write c y).1 ∧ (write (write c x).2 y).2 = (write (write c y).2 x).2 := by
  cases hx : x.operation <;> cases hy : y.operation
  · have h := disjoint .deposit c.inbox x.row y.row (slots.resolve_left (by rw [hx, hy]; simp))
    exact ⟨by simp only [write, hx, hy]; exact congrArg (Prod.mk y) h.1, by simp only [write, hx, hy]; exact congrArg (Cut.mk c.sender) h.2⟩
  · simp [write, hx, hy]
  · simp [write, hx, hy]
  · have h := disjoint .submit c.sender x.row y.row (slots.resolve_left (by rw [hx, hy]; simp))
    exact ⟨by simp only [write, hx, hy]; exact congrArg (Prod.mk y) h.1, by simp only [write, hx, hy]; exact congrArg (fun s => Cut.mk s c.inbox) h.2⟩

/-- Project the supplied linearization order to one caller, retaining the
full requests and their replies. -/
public def observe (worker : Nat) (answers : List Answer) : List Answer := answers.filter fun a => a.1.caller == worker

private theorem Swap.preserve {l r : List Call} (swap : Swap l r) (worker : Nat) (c : Cut) :
    (execute write c l).map (observe worker) id = (execute write c r).map (observe worker) id := by
  induction swap generalizing c with
  | pair x y tail workers slots =>
    obtain ⟨left, state⟩ := independent c x y slots
    have right := (independent c y x (slots.imp Ne.symm Ne.symm)).1
    have tag (a : Call) : (write c a).1.1 = a := by unfold write; split <;> rfl
    simp only [execute_cons, left, right, state, Prod.map, observe, List.filter_cons, tag]
    by_cases h : x.caller = worker
    · simp [h, show y.caller ≠ worker from h ▸ workers.symm]
    · simp [h]
  | under x rest ih =>
    have h := ih (write c x).2; have p := congrArg Prod.fst h; have q := congrArg Prod.snd h
    simp only [Prod.map_fst, Prod.map_snd, id_eq, observe] at p q
    simp only [execute_cons, Prod.map, id_eq, observe, List.filter_cons, p, q]

/-- An isolated caller can win both writes. -/
public theorem isolated (c : Cut) (r : Row) (w : Nat)
    (owed : c.sender r.id = some ⟨r.binding, none⟩) (fresh : c.inbox r.id = none) :
    (execute write c [⟨w, .deposit, r⟩, ⟨w, .submit, r⟩]).1 =
      [(⟨w, .deposit, r⟩, .recorded), (⟨w, .submit, r⟩, .recorded)] := by
  simp [execute_cons, write, TwoStageLedger.Keyed.State.record,
    TwoStageLedger.Keyed.State.acknowledge, owed, fresh]; rfl

private theorem needs_empty (c : Cut) (calls : List Call) (r : Row) (w : Nat)
    (won : (⟨w, .deposit, r⟩, .recorded) ∈ (execute write c calls).1) : c.inbox r.id = none := by
  induction calls generalizing c with
  | nil => cases won
  | cons x xs ih =>
    rw [execute_cons] at won
    rcases List.mem_cons.mp won with here | later
    · cases x with | mk i op row =>
      cases op <;> simp [write] at here; obtain ⟨⟨_, rfl⟩, status⟩ := here
      cases found : c.inbox r.id with
      | none => rfl
      | some e => rw [TwoStageLedger.Keyed.State.record_known _ _ _ _ found] at status; split at status <;> contradiction
    · have empty := ih _ later; unfold write at empty; split at empty
      · unfold TwoStageLedger.Keyed.State.record at empty; split at empty
        · by_cases same : r.id = x.row.id <;> simp_all [TwoStageLedger.Keyed.updateEntry]
        · exact empty
      · exact empty

/-- No product of two isolated winners is a shared history. This holds
even with arbitrarily many intervening returned writes. -/
public theorem exclusive (c : Cut) (calls : List Call) (r : Row) (w v : Nat)
    (first : (⟨w, .deposit, r⟩, .recorded) ∈ (execute write c calls).1)
    (second : (⟨v, .deposit, r⟩, .recorded) ∈ (execute write c calls).1) : w = v := by
  induction calls generalizing c with
  | nil => cases first
  | cons x xs ih =>
    rw [execute_cons] at first second
    have unique (i j : Nat) (here : (⟨i, .deposit, r⟩, .recorded) = (write c x).1)
        (later : (⟨j, .deposit, r⟩, .recorded) ∈ (execute write (write c x).2 xs).1) : False := by
      have key : x = ⟨i, .deposit, r⟩ := by have h := congrArg Prod.fst here; unfold write at h; split at h <;> exact h.symm
      subst x; have empty := needs_empty _ _ _ _ later
      have start := needs_empty c (⟨i, .deposit, r⟩ :: xs) r i (by rw [execute_cons]; exact List.mem_cons.mpr (.inl here))
      simp [write, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, start] at empty
    rcases List.mem_cons.mp first with a | a <;> rcases List.mem_cons.mp second with b | b
    · exact congrArg (fun p : Answer => p.1.caller) (a.trans b.symm)
    · exact (unique _ _ a b).elim
    · exact (unique _ _ b a).elim
    · exact ih _ a b

end Interleaving

/-! How much a cold notification retry can establish about a failed deposit. -/

namespace Retry

open Hydra.Controller.Notifications BuildDecisions JournalJson
open BuildDecisions.V1 (outboxScope inboxScope)
open scoped Hydra.Controller.Notifications.OccurrenceJson
open Backend _root_.Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery Interleaving Hydra.Semantics
open Hydra.WP

local notation "Between" => Relation.ReflTransGen Commit

/-- A failed inbox call with an independently established SQL commit. -/
public def Hidden (client : Client) (before : Snapshot) (after : Raw)
    (row : Row) (cause : IO.Error) (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.LostRecord h inboxScope before.tables.inbox after before.cut.inbox row cause s t
  | .postgres h => Postgres.LostRecord h inboxScope before.tables.inbox after before.cut.inbox row cause s t

/-- Three candidate explanations for a row error. The Boolean describes the
proposed effect on an empty slot. The actual protected cut is separate. -/
public inductive Stop (client : Client) (before : Snapshot) (row : Row) (cause : IO.Error) (s : World) : Bool → Raw → Prop where
  /-- The deposit failed and the protected table did not change. -/
  | absent {t : World} (failed : (client.store inboxScope).record row s = .error cause t) :
      Stop client before row cause s false before.tables.inbox
  /-- The deposit committed but its reply was lost. -/
  | hidden {after : Raw} {t : World} (sql : Hidden client before after row cause s t) : Stop client before row cause s true after
  /-- The deposit returned and the confirming lookup failed. -/
  | returned {after : Raw} {u t : World} (sql : Record client inboxScope before.tables.inbox after before.cut.inbox row s u)
      (failed : (client.store inboxScope).lookup row.id u = .error cause t) : Stop client before row cause s true after

/-- The post-call cut, before any peer work. -/
public def post (c : Cut) (r : Row) (committed : Bool) : Cut :=
  if committed then {c with inbox := (c.inbox.record r.id r.binding).2} else c

variable {row : Row} {initial before restart current : Snapshot} {cause : IO.Error}
  {s a : World} {committed : Bool} {after : Raw}

private theorem hidden_answer {client : Client} {t : World} (call : Hidden client before after row cause s t) :
    (client.store inboxScope).record row s = .error cause t ∧
      after = (before.tables.inbox.record (encodeRow row).id (encodeRow row).binding).2 := by
  cases client with
  | sqlite => exact ⟨SQLite.LostRecord.result call, SQLite.LostRecord.effect call⟩
  | postgres => exact ⟨Postgres.LostRecord.result call, Postgres.LostRecord.effect call⟩

/-- The observed error is the same in each case. The independently
witnessed effect determines where to start the continuing history. -/
private theorem stopped (fmt : Format) (run : Round row initial) (target : row.binding.destination = row.id.2)
    (pos : Position run.visit s) (owed : before.cut.sender row.id = some ⟨row.binding, none⟩) (fresh : before.cut.inbox row.id = none)
    (lookup : Lookup run.publisher (outboxScope row.id.1.history row.id.2) before.tables.outbox before.cut.sender row.id s a)
    (failure : Stop run.subscriber before row cause a committed after) :
    (row.id, .error cause) ∈ run.results ∧ Models ⟨before.tables.outbox, after⟩ (post before.cut row committed) ∧
    Path before.cut (post before.cut row committed) ∧ (row.id, row.binding) ∈ (post before.cut row committed).sender.journal.pending := by
  have denied {t : World} (err : (run.subscriber.store inboxScope).record row a = .error cause t) :=
    (interrupted run.visit target pos owed fresh (run.sender_eq ▸ lookup.answer)
      (run.inbox_eq ▸ err) (a := a) (b := t) (cause := cause)).1
  have pending := (TwoStageLedger.Keyed.State.mem_pending_iff before.cut.sender row.id row.binding).mpr owed
  have changed := (before.model.recipient.record fmt.key fmt.destination fmt.payload row).2
  cases failure with
  | absent failed => exact ⟨denied failed, before.model, .refl, pending⟩
  | hidden sql =>
    obtain ⟨err, rfl⟩ := hidden_answer sql
    exact ⟨denied err, ⟨before.model.sender, changed⟩, .single (.recipient before.cut _ (.record _ row)), pending⟩
  | @returned after u t sql failed =>
    rw [sql.effect]
    refine ⟨error_at run.visit pos (t := t) ?_, ⟨before.model.sender, changed⟩,
      .single (.recipient before.cut _ (.record _ row)), pending⟩
    rw [handler_routed run.visit target, run.sender_eq, run.inbox_eq]
    exact Inbox.confirmation_error (owed ▸ lookup.answer) sql.answer (.inl (by simp [TwoStageLedger.Keyed.State.record, fresh])) failed

/-- Read, deposit, confirm and submit at this position of the reopened
sweep. The two scoped tables are framed during the four calls. Supply
SQL evidence and cuts, without assuming any particular returned status. -/
public structure Contact (retry : Round row restart) (current last : Snapshot) (start : World) : Prop where
  /-- Exact IO states between the four callbacks. -/
  calls : ∃ u v w t,
    Lookup retry.publisher (outboxScope row.id.1.history row.id.2) current.tables.outbox current.cut.sender row.id start u ∧
    Record retry.subscriber inboxScope current.tables.inbox last.tables.inbox current.cut.inbox row u v ∧
    Lookup retry.subscriber inboxScope last.tables.inbox (current.cut.inbox.record row.id row.binding).2 row.id v w ∧
    Acknowledge retry.publisher (outboxScope row.id.1.history row.id.2) current.tables.outbox last.tables.outbox current.cut.sender row w t

/-- A fresh admission is exactly a vacant slot at the retry cut.
A matching admission instead replays, regardless of consumer progress. -/
public def Reply (c : Cut) (r : Row) (reply : WriteResult) : Prop :=
  (c.inbox r.id = none ∧ reply = .recorded) ∨ (Admitted c.inbox r ∧ reply = .replayed)

/-- One worker's pair of SQL writes, retaining its exact reopened clients. -/
public def clients (retry : Round row restart) : Interleaving.Route :=
  ⟨row.id.1.history, row.id.2, fun _ => retry.publisher, fun _ => retry.subscriber⟩

variable {last : Snapshot}

/-- The exact IO chain for this row, with the consumer receipt (if any)
kept separate from the occurrence submitted to the sender. -/
public def Confirmed (retry : Round row restart) (reply : WriteResult) (start finish : World) : Prop :=
  ∃ i j k downstream,
    (sender retry.visit).lookup row.id start = .ok (some ⟨row.binding, none⟩) i ∧
    (Recovery.inbox retry.visit).record row i = .ok reply j ∧
    (Recovery.inbox retry.visit).lookup row.id j = .ok (some ⟨row.binding, downstream⟩) k ∧
    (sender retry.visit).acknowledge row row k = .ok .recorded finish

/-- Authorize the submission using the actual confirmation read and
obtain the ordered pair of returned writes in the retrying sweep. -/
public theorem contact (fmt : Format) (retry : Round row restart) (target : row.binding.destination = row.id.2)
    (owed : current.cut.sender row.id = some ⟨row.binding, none⟩)
    (compatible : current.cut.inbox row.id = none ∨ Admitted current.cut.inbox row) (ready : Contact retry current last s) :
    ∃ t reply, Confirmed retry reply s t ∧ Reply current.cut row reply ∧
      attempt (sender retry.visit) (handler retry.visit) row s = .ok (.acknowledgement .recorded) t ∧
      Trace (clients retry) current [(⟨0, .deposit, row⟩, reply), (⟨0, .submit, row⟩, .recorded)] last := by
  obtain ⟨u, v, w, t, lookup, deposit, read, submit⟩ := ready.calls
  have rep := (current.model.recipient.record fmt.key fmt.destination fmt.payload row).2; rw [← deposit.effect] at rep
  let check : Snapshot := ⟨⟨current.tables.outbox, last.tables.inbox⟩,
    ⟨current.cut.sender, (current.cut.inbox.record row.id row.binding).2⟩, current.model.sender, rep⟩
  have stored : Reply current.cut row (current.cut.inbox.record row.id row.binding).1 ∧ Admitted check.cut.inbox row := by
    have acc := inbox_record_compat compatible
    rcases compatible with empty | ⟨_, known⟩
    · exact ⟨.inl ⟨empty, by simp [TwoStageLedger.Keyed.State.record, empty]⟩, acc.2⟩
    · exact ⟨.inr ⟨⟨_, known⟩, by simp [TwoStageLedger.Keyed.State.record, known]⟩, acc.2⟩
  have verified : (BuildDecisions.receiver row.id.1.history row.id.2 (retry.subscriber.store inboxScope)).verify row row v = .ok true w := by
    simp only [BuildDecisions.receiver, Subscribers.receiver, beq_self_eq_true, Bool.and_self, ite_true, target]
    exact Inbox.verified_iff.mpr ⟨_, read.answer, rfl, stored.2⟩
  have accepted := submit.answer; rw [show (current.cut.sender.acknowledge row.id row.binding row).1 = .recorded by
    simp [TwoStageLedger.Keyed.State.acknowledge, owed]] at accepted
  have pending := owed ▸ lookup.answer; obtain ⟨downstream, kept⟩ := stored.2
  have checked := read.answer; rw [show (current.cut.inbox.record row.id row.binding).2 row.id = _ from kept] at checked
  refine ⟨t, _, by unfold Confirmed; rw [retry.sender_eq, retry.inbox_eq]; exact ⟨u, v, w, downstream, pending, deposit.answer, checked, accepted⟩,
    stored.1, ?_, .cons (b := check) rfl rfl (.deposit rfl deposit deposit.answer rfl)
      (.cons rfl rfl (.submit rfl rep read verified .refl submit accepted rfl) (.nil _))⟩
  unfold handler; rw [retry.sender_eq, retry.inbox_eq]
  exact BuildDecisions.acknowledgement_iff.mpr ⟨rfl, rfl, target, u, v, w, _, downstream,
    pending, deposit.answer, stored.1.imp And.right And.right, checked, accepted⟩

variable {observed : Snapshot} {u v : World}

/-- The first sweep and a separate protected observation at its exact
post-effect cut. The environment supplies the order, with no intervening
writes before this read. The caller may learn of the error later. -/
public structure Failure (run : Round row initial) (before observed : Snapshot)
    (cause : IO.Error) (committed : Bool) (u v : World) : Prop where
  /-- Earlier rows of the sweep can have changed the journals. -/
  prior : Between initial.tables before.tables
  /-- This row still has its original obligation. -/
  owed : before.cut.sender row.id = some ⟨row.binding, none⟩
  /-- The slot was empty immediately before the attempt. -/
  fresh : before.cut.inbox row.id = none
  /-- The failing attempt did not change the sender. -/
  frame : observed.tables.outbox = before.tables.outbox
  /-- Supply the actual post-table, independently of the callback error. -/
  failed : ∃ s a, Position run.visit s ∧
    Lookup run.publisher (outboxScope row.id.1.history row.id.2) before.tables.outbox before.cut.sender row.id s a ∧
    Stop run.subscriber before row cause a committed observed.tables.inbox
  /-- The recipient reads the exact key in the protected post-table. -/
  read : Lookup run.subscriber inboxScope observed.tables.inbox observed.cut.inbox row.id u v

/-- At the fixed first cut the independent read distinguishes absence
from either kind of commit, even though all three give the same row error. -/
public theorem distinguish (fmt : Format) (run : Round row initial)
    (target : row.binding.destination = row.id.2) (h : Failure run before observed cause committed u v) :
    (row.id, .error cause) ∈ run.results ∧ Path initial.cut observed.cut ∧ observed.cut = post before.cut row committed ∧
    observed.cut.sender row.id = some ⟨row.binding, none⟩ ∧
    (run.subscriber.store inboxScope).lookup row.id u = .ok (if committed then some ⟨row.binding, none⟩ else none) v := by
  obtain ⟨_, _, pos, lookup, failure⟩ := h.failed
  obtain ⟨error, model, path, _⟩ := stopped fmt run target pos h.owed h.fresh lookup failure
  have same : observed.cut = post before.cut row committed :=
    sameCut fmt observed.model ⟨h.frame ▸ model.sender, model.recipient⟩
  refine ⟨error, same ▸ (interval fmt initial.model h.prior).trans path, same,
    by rw [same]; cases committed <;> exact h.owed, ?_⟩
  rw [h.read.answer, same]; cases committed <;> simp [post, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, h.fresh]

/-- The same independent read cannot support both explanations, even
if different post-snapshots or end tokens were proposed for it. -/
public theorem unique (fmt : Format) (run : Round row initial) (target : row.binding.destination = row.id.2)
    {other : Snapshot} {w : World} {alternative : Bool}
    (one : Failure run before observed cause committed u v) (two : Failure run before other cause alternative u w) :
    committed = alternative := by
  have eq := (distinguish fmt run target one).2.2.2.2.symm.trans (distinguish fmt run target two).2.2.2.2
  cases committed <;> cases alternative <;> first | rfl | cases eq

/-- Follow the failed row across restart to a pending recheck and four
responsive calls. An unchanged vacancy gives a fresh deposit. Either
earlier commit forces replay. A receipt already observed upon restart
survives. Other rows and downstream processing may advance in the gaps. -/
public theorem cold (fmt : Format) (run : Round row initial) (retry : Round row restart)
    (target : row.binding.destination = row.id.2) (h : Failure run before observed cause committed u v)
    (gap : Between observed.tables restart.tables) (prefixWork : Between restart.tables current.tables)
    (pending : current.cut.sender row.id = some ⟨row.binding, none⟩)
    (compatible : committed = false → current.cut.inbox row.id = none ∨ Admitted current.cut.inbox row)
    (ready : ∀ start, Position retry.visit start → Contact retry current last start) :
    (row.id, .error cause) ∈ run.results ∧ (row.id, .ok (.acknowledgement .recorded)) ∈ retry.results ∧
    Path initial.cut last.cut ∧ last.cut.sender row.id = some ⟨row.binding, some row⟩ ∧ Admitted last.cut.inbox row ∧
    (∀ receipt, restart.cut.inbox row.id = some ⟨row.binding, some receipt⟩ → last.cut.inbox row.id = some ⟨row.binding, some receipt⟩) ∧
    ∃ start finish reply, Position retry.visit start ∧ Confirmed retry reply start finish ∧
      Reply current.cut row reply ∧ (committed = true → reply = .replayed) ∧
      Trace (clients retry) current [(⟨0, .deposit, row⟩, reply), (⟨0, .submit, row⟩, .recorded)] last := by
  obtain ⟨err, path, same, owed, _⟩ := distinguish fmt run target h
  have first := interval fmt observed.model gap; have prior := interval fmt restart.model prefixWork
  have inventory : retry.visit.state row.id = some ⟨row.binding, none⟩ := by
    rcases recover (row := row) owed first with live | ⟨known, _⟩
    · exact live
    · have kept := Runtime.retained (Writer.updates (projections prior).1) known; simp [pending] at kept
  have replay (yes : committed = true) : Admitted current.cut.inbox row := by
    apply Inbox.present (row := row) _ (projections (first.trans prior)).2; rw [same, yes]
    exact ⟨none, by simp [post, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, h.fresh]⟩
  have valid : current.cut.inbox row.id = none ∨ Admitted current.cut.inbox row := by
    cases e : committed with | true => exact .inr (replay e) | false => exact compatible e
  obtain ⟨start, _, _, pos, tried, hit⟩ := position retry.visit inventory
  obtain ⟨finish, reply, answer, status, success, trace⟩ := contact fmt retry target pending valid (ready start pos)
  rw [EIO.toBaseIO_eq_ok.mpr success] at tried; cases tried
  obtain ⟨execution, done⟩ := trace.refines fmt
  have settled : last.cut.sender row.id = some ⟨row.binding, some row⟩ := by
    rw [← show _ = last.cut from congrArg Prod.snd execution]
    change (current.cut.sender.acknowledge row.id row.binding row).2 row.id = _
    simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, pending]
  have admitted : Admitted last.cut.inbox row := by
    rcases recover (row := row) pending done with left | right <;> [simp [settled] at left; exact right.2]
  refine ⟨err, hit, ((path.trans first).trans prior).trans done, settled, admitted,
    fun _ kept => Runtime.retained (projections (prior.trans done)).2 kept,
    start, _, reply, pos, answer, status, fun yes => ?_, trace⟩
  rcases status with ⟨empty, _⟩ | ⟨_, eq⟩
  · obtain ⟨_, stored⟩ := replay yes; simp [stored] at empty
  · exact eq

end Retry

end Hydra.Web.Jobsets.BuildNotifications.Subscription
