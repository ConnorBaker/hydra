module

public import HydraWebGatewayLaws.Jobsets.NotificationInterleaving
import all HydraWebGatewayLaws.Jobsets.NotificationInterleaving
import all HydraWebGatewayLaws.Jobsets.NotificationBackend
import all HydraWebGatewayLaws.Jobsets.NotificationRecovery
import all HydraWebGatewayLaws.Jobsets.NotificationService
import all HydraWebGatewayLaws.Jobsets.NotificationWriter
import all HydraNotifications.Notifications
public import HydraNotificationsLaws.Notifications
import all HydraNotifications.Notifications.Inbox
public import HydraFoundationProof.WP
import all HydraNotifications.Notifications.BuildDecisions
public import HydraNotificationsLaws.Notifications.BuildDecisions
import all HydraNotifications.Notifications.Subscribers
public import HydraNotificationsLaws.Notifications.Subscribers
import all HydraNotifications.Notifications.Runtime
public import HydraNotificationsLaws.Notifications.Runtime

/-! How much a cold notification retry can establish about a failed deposit. -/

namespace Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry

open Hydra.Controller.Notifications BuildDecisions JournalJson
open BuildDecisions.V1 (outboxScope inboxScope)
open scoped Hydra.Controller.Notifications.OccurrenceJson
open Backend Recovery Interleaving Hydra.Semantics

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
public inductive Stop (client : Client) (before : Snapshot) (row : Row)
    (cause : IO.Error) (s : World) : Bool → Raw → Prop where
  /-- The deposit failed and the protected table did not change. -/
  | absent {t : World} (failed : (client.store inboxScope).record row s = .error cause t) :
      Stop client before row cause s false before.tables.inbox
  /-- The deposit committed but its reply was lost. -/
  | hidden {after : Raw} {t : World} (sql : Hidden client before after row cause s t) :
      Stop client before row cause s true after
  /-- The deposit returned and the confirming lookup failed. -/
  | returned {after : Raw} {u t : World}
      (sql : Record client inboxScope before.tables.inbox after before.cut.inbox row s u)
      (failed : (client.store inboxScope).lookup row.id u = .error cause t) :
      Stop client before row cause s true after

/-- The post-call cut, before any peer work. -/
public def post (c : Cut) (r : Row) (committed : Bool) : Cut :=
  if committed then {c with inbox := (c.inbox.record r.id r.binding).2} else c

variable {row : Row} {initial before restart current : Snapshot} {cause : IO.Error}
  {s a : World} {committed : Bool} {after : Raw}

private theorem hidden_answer {client : Client} {t : World}
    (call : Hidden client before after row cause s t) :
    (client.store inboxScope).record row s = .error cause t ∧
      after = (before.tables.inbox.record (encodeRow row).id (encodeRow row).binding).2 := by
  cases client with
  | sqlite => exact ⟨SQLite.LostRecord.result call, SQLite.LostRecord.effect call⟩
  | postgres => exact ⟨Postgres.LostRecord.result call, Postgres.LostRecord.effect call⟩

/-- The observed error is the same in each case. The independently
witnessed effect determines where to start the continuing history. -/
private theorem stopped (fmt : Format) (run : Round row initial)
    (target : row.binding.destination = row.id.2)
    (pos : Position run.visit s)
    (owed : before.cut.sender row.id = some ⟨row.binding, none⟩)
    (fresh : before.cut.inbox row.id = none)
    (lookup : Lookup run.publisher (outboxScope row.id.1.history row.id.2)
      before.tables.outbox before.cut.sender row.id s a)
    (failure : Stop run.subscriber before row cause a committed after) :
    (row.id, .error cause) ∈ run.results ∧
    Models ⟨before.tables.outbox, after⟩ (post before.cut row committed) ∧
    Path before.cut (post before.cut row committed) ∧
    (row.id, row.binding) ∈ (post before.cut row committed).sender.journal.pending := by
  have out : sender run.visit = run.publisher.store (outboxScope row.id.1.history row.id.2) :=
    congrFun run.opened _
  have inn : Recovery.inbox run.visit = run.subscriber.store inboxScope := congrFun run.connected _
  have denied {t : World} (err : (run.subscriber.store inboxScope).record row a = .error cause t) :=
    (interrupted run.visit target pos owed fresh (by rw [out]; exact lookup.answer)
      (by rw [inn]; exact err) (a := a) (b := t) (cause := cause)).1
  have pending := (TwoStageLedger.Keyed.State.mem_pending_iff before.cut.sender row.id row.binding).mpr owed
  have changed := (before.model.recipient.record fmt.key fmt.destination fmt.payload row).2
  cases failure with
  | absent failed => exact ⟨denied failed, before.model, .refl, pending⟩
  | hidden sql =>
    obtain ⟨err, rfl⟩ := hidden_answer sql
    exact ⟨denied err, ⟨before.model.sender, changed⟩,
      .single (.recipient before.cut _ (.record _ row)), pending⟩
  | @returned after u t sql failed =>
    rw [sql.effect]
    refine ⟨error_at run.visit pos (t := t) ?_, ⟨before.model.sender, changed⟩,
      .single (.recipient before.cut _ (.record _ row)), pending⟩
    unfold handler
    rw [Writer.routed (route := ⟨row.id.2, run.recipient⟩) rfl rfl target, out, inn]
    have found := lookup.answer
    rw [owed] at found
    exact Inbox.confirmation_error found sql.answer
      (.inl (by simp [TwoStageLedger.Keyed.State.record, fresh])) failed

/-- Read, deposit, confirm and submit at this position of the reopened
sweep. The two scoped tables are framed during the four calls. Supply
SQL evidence and cuts, without assuming any particular returned status. -/
public structure Contact (retry : Round row restart) (current last : Snapshot)
    (start : World) : Prop where
  /-- Exact IO states between the four callbacks. -/
  calls : ∃ u v w t,
    Lookup retry.publisher (outboxScope row.id.1.history row.id.2)
      current.tables.outbox current.cut.sender row.id start u ∧
    Record retry.subscriber inboxScope current.tables.inbox last.tables.inbox
      current.cut.inbox row u v ∧
    Lookup retry.subscriber inboxScope last.tables.inbox
      (current.cut.inbox.record row.id row.binding).2 row.id v w ∧
    Acknowledge retry.publisher (outboxScope row.id.1.history row.id.2)
      current.tables.outbox last.tables.outbox current.cut.sender row w t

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
public theorem contact (fmt : Format) (retry : Round row restart)
    (target : row.binding.destination = row.id.2)
    (owed : current.cut.sender row.id = some ⟨row.binding, none⟩)
    (compatible : current.cut.inbox row.id = none ∨ Admitted current.cut.inbox row)
    (ready : Contact retry current last s) :
    ∃ t reply, Confirmed retry reply s t ∧
      Reply current.cut row reply ∧
      attempt (sender retry.visit) (handler retry.visit) row s = .ok (.acknowledgement .recorded) t ∧
      Trace (clients retry) current
        [(⟨0, .deposit, row⟩, reply), (⟨0, .submit, row⟩, .recorded)] last := by
  obtain ⟨u, v, w, t, lookup, deposit, read, submit⟩ := ready.calls
  have rep := (current.model.recipient.record fmt.key fmt.destination fmt.payload row).2
  rw [← deposit.effect] at rep
  let check : Snapshot :=
    ⟨⟨current.tables.outbox, last.tables.inbox⟩,
     ⟨current.cut.sender, (current.cut.inbox.record row.id row.binding).2⟩, current.model.sender, rep⟩
  have stored : Reply current.cut row (current.cut.inbox.record row.id row.binding).1 ∧
      Admitted check.cut.inbox row := by
    rcases compatible with empty | ⟨receipt, known⟩
    · exact ⟨.inl ⟨empty, by simp [TwoStageLedger.Keyed.State.record, empty]⟩, none,
        by simp [check, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, empty]⟩
    · exact ⟨.inr ⟨⟨_, known⟩, by simp [TwoStageLedger.Keyed.State.record, known]⟩, receipt,
        by simp [check, TwoStageLedger.Keyed.State.record, known]⟩
  have verified : (BuildDecisions.receiver row.id.1.history row.id.2
      (retry.subscriber.store inboxScope)).verify row row v = .ok true w := by
    simp only [BuildDecisions.receiver, Subscribers.receiver, beq_self_eq_true,
      Bool.and_self, ite_true, target]
    exact Inbox.verified_iff.mpr ⟨_, read.answer, rfl, stored.2⟩
  have accepted := submit.answer
  have ack : (current.cut.sender.acknowledge row.id row.binding row).1 = .recorded := by
    simp [TwoStageLedger.Keyed.State.acknowledge, owed]
  rw [ack] at accepted
  have inn : Recovery.inbox retry.visit = retry.subscriber.store inboxScope :=
    congrFun retry.connected _
  have out : sender retry.visit = retry.publisher.store (outboxScope row.id.1.history row.id.2) :=
    congrFun retry.opened _
  have pending := lookup.answer
  rw [owed] at pending
  obtain ⟨downstream, kept⟩ := stored.2
  have checked := read.answer
  rw [show (current.cut.inbox.record row.id row.binding).2 row.id = _ from kept] at checked
  have evidence : Confirmed retry (current.cut.inbox.record row.id row.binding).1 s t := by
    unfold Confirmed
    rw [out, inn]
    exact ⟨u, v, w, downstream, pending, deposit.answer, checked, accepted⟩
  refine ⟨t, _, evidence, stored.1, ?_,
    .cons (b := check) rfl rfl (.deposit rfl deposit deposit.answer rfl)
      (.cons rfl rfl (.submit rfl rep read verified .refl submit accepted rfl) (.nil _))⟩
  have ok : (current.cut.inbox.record row.id row.binding).1 = .recorded ∨
      (current.cut.inbox.record row.id row.binding).1 = .replayed := stored.1.imp And.right And.right
  unfold handler
  rw [out, inn]
  exact BuildDecisions.acknowledgement_iff.mpr ⟨rfl, rfl, target, u, v, w, _, downstream,
    pending, deposit.answer, ok, checked,
    accepted⟩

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
    Lookup run.publisher (outboxScope row.id.1.history row.id.2)
      before.tables.outbox before.cut.sender row.id s a ∧
    Stop run.subscriber before row cause a committed observed.tables.inbox
  /-- The recipient reads the exact key in the protected post-table. -/
  read : Lookup run.subscriber inboxScope observed.tables.inbox observed.cut.inbox row.id u v

/-- At the fixed first cut the independent read distinguishes absence
from either kind of commit, even though all three give the same row error. -/
public theorem distinguish (fmt : Format) (run : Round row initial)
    (target : row.binding.destination = row.id.2)
    (h : Failure run before observed cause committed u v) :
    (row.id, .error cause) ∈ run.results ∧
    Path initial.cut observed.cut ∧ observed.cut = post before.cut row committed ∧
    observed.cut.sender row.id = some ⟨row.binding, none⟩ ∧
    (run.subscriber.store inboxScope).lookup row.id u =
      .ok (if committed then some ⟨row.binding, none⟩ else none) v := by
  obtain ⟨_, _, pos, lookup, failure⟩ := h.failed
  obtain ⟨error, model, path, _⟩ := stopped fmt run target pos h.owed h.fresh lookup failure
  have same : observed.cut = post before.cut row committed := by
    apply sameCut fmt observed.model
    exact ⟨by rw [h.frame]; exact model.sender, model.recipient⟩
  refine ⟨error, ?_, same, ?_, ?_⟩
  · rw [same]; exact (interval fmt initial.model h.prior).trans path
  · rw [same]; cases committed <;> exact h.owed
  · rw [h.read.answer, same]
    cases committed <;>
      simp [post, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, h.fresh]

/-- The same independent read cannot support both explanations, even
if different post-snapshots or end tokens were proposed for it. -/
public theorem unique (fmt : Format) (run : Round row initial)
    (target : row.binding.destination = row.id.2)
    {other : Snapshot} {w : World} {alternative : Bool}
    (one : Failure run before observed cause committed u v)
    (two : Failure run before other cause alternative u w) : committed = alternative := by
  have left := (distinguish fmt run target one).2.2.2.2
  have right := (distinguish fmt run target two).2.2.2.2
  have eq := left.symm.trans right
  cases committed <;> cases alternative <;> first | rfl | cases eq

/-- Follow the failed row across restart to a pending recheck and four
responsive calls. An unchanged vacancy gives a fresh deposit. Either
earlier commit forces replay. A receipt already observed upon restart
survives. Other rows and downstream processing may advance in the gaps. -/
public theorem cold (fmt : Format) (run : Round row initial) (retry : Round row restart)
    (target : row.binding.destination = row.id.2)
    (h : Failure run before observed cause committed u v)
    (gap : Between observed.tables restart.tables)
    (prefixWork : Between restart.tables current.tables)
    (pending : current.cut.sender row.id = some ⟨row.binding, none⟩)
    (compatible : committed = false → current.cut.inbox row.id = none ∨ Admitted current.cut.inbox row)
    (ready : ∀ start, Position retry.visit start → Contact retry current last start) :
    (row.id, .error cause) ∈ run.results ∧
    (row.id, .ok (.acknowledgement .recorded)) ∈ retry.results ∧
    Path initial.cut last.cut ∧
    last.cut.sender row.id = some ⟨row.binding, some row⟩ ∧ Admitted last.cut.inbox row ∧
    (∀ receipt, restart.cut.inbox row.id = some ⟨row.binding, some receipt⟩ →
      last.cut.inbox row.id = some ⟨row.binding, some receipt⟩) ∧
    ∃ start finish reply, Position retry.visit start ∧ Confirmed retry reply start finish ∧
      Reply current.cut row reply ∧ (committed = true → reply = .replayed) ∧
      Trace (clients retry) current
        [(⟨0, .deposit, row⟩, reply), (⟨0, .submit, row⟩, .recorded)] last := by
  obtain ⟨err, path, same, owed, _⟩ := distinguish fmt run target h
  have first := interval fmt observed.model gap
  have prior := interval fmt restart.model prefixWork
  have inventory : retry.visit.state row.id = some ⟨row.binding, none⟩ := by
    rcases recover (row := row) owed first with live | ⟨known, _⟩
    · exact live
    · have kept := Runtime.retained (Writer.updates (projections prior).1) known
      simp [pending] at kept
  have replay (yes : committed = true) : Admitted current.cut.inbox row := by
    apply Inbox.present (row := row) _ (projections (first.trans prior)).2
    rw [same, yes]
    exact ⟨none, by simp [post, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, h.fresh]⟩
  have valid : current.cut.inbox row.id = none ∨ Admitted current.cut.inbox row := by
    cases e : committed with
    | true => exact .inr (replay e)
    | false => exact compatible e
  obtain ⟨start, _, _, pos, tried, hit⟩ := position retry.visit inventory
  obtain ⟨finish, reply, answer, status, success, trace⟩ :=
    contact fmt retry target pending valid (ready start pos)
  rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr success] at tried
  cases tried
  obtain ⟨execution, done⟩ := trace.refines fmt
  have settled : last.cut.sender row.id = some ⟨row.binding, some row⟩ := by
    rw [← show _ = last.cut from congrArg Prod.snd execution]
    change (current.cut.sender.acknowledge row.id row.binding row).2 row.id = _
    simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, pending]
  have admitted : Admitted last.cut.inbox row := by
    rcases recover (row := row) pending done with left | right
    · simp [settled] at left
    · exact right.2
  refine ⟨err, hit, ((path.trans first).trans prior).trans done, settled, admitted,
    fun _ kept => Runtime.retained (projections (prior.trans done)).2 kept,
    start, _, reply, pos, answer, status, ?_, trace⟩
  intro yes
  rcases status with ⟨empty, _⟩ | ⟨_, eq⟩
  · obtain ⟨_, stored⟩ := replay yes
    simp [stored] at empty
  · exact eq

/-- A peer completes the same delivery after the independent observation.
The first effect determines the peer's deposit status. The replacement
sweep omits the settled key, while a direct replay returns the original
occurrence and preserves the consumer's separate receipt. The supplied
order concerns effects and does not order the two sweep returns. -/
public theorem peer_settled (fmt : Format) (run : Round row initial)
    (peer : Round row observed) (reopened : Round row restart)
    (target : row.binding.destination = row.id.2)
    (failure : Failure run before observed cause committed u v)
    (ready : ∀ start, Position peer.visit start → Contact peer observed last start)
    {processed : Snapshot} {receipt : Row}
    (work : Between last.tables processed.tables)
    (consumer : processed.cut.inbox row.id = some ⟨row.binding, some receipt⟩)
    (gap : Between processed.tables restart.tables)
    {recipient : Client}
    (again : Record recipient inboxScope restart.tables.inbox after restart.cut.inbox row s a) :
    let deposit : WriteResult := if committed then .replayed else .recorded
    (row.id, .error cause) ∈ run.results ∧
    (row.id, .ok (.acknowledgement .recorded)) ∈ peer.results ∧
    (∃ start finish, Position peer.visit start ∧ Confirmed peer deposit start finish) ∧
    Trace (clients peer) observed
      [(⟨0, .deposit, row⟩, deposit), (⟨0, .submit, row⟩, .recorded)] last ∧
    last.cut = ⟨(before.cut.sender.acknowledge row.id row.binding row).2,
      (before.cut.inbox.record row.id row.binding).2⟩ ∧
    Path initial.cut restart.cut ∧ reopened.visit.Settled ∧
    restart.cut.inbox row.id = some ⟨row.binding, some receipt⟩ ∧
    restart.cut.inbox.record row.id row.binding = (.replayed, restart.cut.inbox) ∧
    (recipient.store inboxScope).record row s = .ok .replayed a ∧
    (BuildDecisions.receiver row.id.1.history row.id.2 (recipient.store inboxScope)).deliver row s =
      .ok (some row) a ∧ after = restart.tables.inbox := by
  obtain ⟨_, _, same, owed, _⟩ := distinguish fmt run target failure
  have empty (no : committed = false) : observed.cut.inbox row.id = none := by
    rw [same, no]
    exact failure.fresh
  obtain ⟨error, answer, path, settled, _, _, start, finish, reply, pos, confirmed, status, forced, trace⟩ :=
    cold fmt run peer target failure .refl .refl owed (fun no => .inl (empty no)) ready
  have result : reply = if committed then TwoStageLedger.Keyed.WriteResult.replayed else .recorded := by
    cases eq : committed with
    | true => exact forced eq
    | false =>
      rcases status with ⟨_, fresh⟩ | ⟨⟨_, present⟩, _⟩
      · exact fresh
      · rw [empty eq] at present
        contradiction
  subst reply
  have journals : last.cut = ⟨(before.cut.sender.acknowledge row.id row.binding row).2,
      (before.cut.inbox.record row.id row.binding).2⟩ := by
    rw [← show _ = last.cut from congrArg Prod.snd (trace.refines fmt).1]
    change Cut.mk (observed.cut.sender.acknowledge row.id row.binding row).2
      (observed.cut.inbox.record row.id row.binding).2 = _
    rw [same]
    cases committed
    · rfl
    · simp [post, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, failure.fresh]
  have first := interval fmt last.model work
  have second := interval fmt processed.model gap
  have suffix := first.trans second
  have kept := Runtime.retained (projections second).2 consumer
  have known := Runtime.retained (Writer.updates (projections suffix).1) settled
  have replay : restart.cut.inbox.record row.id row.binding = (.replayed, restart.cut.inbox) := by
    simp [TwoStageLedger.Keyed.State.record, kept]
  have returned : (recipient.store inboxScope).record row s = .ok .replayed a := by
    simpa only [replay] using again.answer
  obtain ⟨_, _, read, full, unique⟩ := reopened.visit.inventory
  refine ⟨error, answer, ⟨start, finish, pos, confirmed⟩, trace, journals, path.trans suffix,
    ⟨known, fun hit => by cases (reopened.pass.retry_iff row known read full unique).2.1.mp hit⟩,
    kept, replay, returned, ?_, ?_⟩
  · simp only [BuildDecisions.receiver, Subscribers.receiver, beq_self_eq_true,
      Bool.and_self, ite_true, target, Inbox.receiver]
    rw [Hydra.WP.EIO.bind_of_ok _ returned]
    open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
  · rw [again.effect]
    have raw := (restart.model.recipient.record fmt.key fmt.destination fmt.payload row).1
    rw [replay] at raw
    unfold TwoStageLedger.Keyed.State.record at raw ⊢
    split at raw <;> first | contradiction | rfl

/-- Even a reader of both complete later journals cannot decide which
attempt first deposited the row. After no effect a peer can fill the
slot. After a hidden commit no peer action is necessary. -/
public theorem peer_fill (c : Cut) (r : Row) (fresh : c.inbox r.id = none) :
    let later := post c r true
    post c r false ≠ later ∧
    Path (post c r false) later ∧ Path (post c r true) later ∧
    later.inbox.record r.id r.binding = (.replayed, later.inbox) ∧
    ¬ ∃ infer : Cut → Bool, ∀ committed cut,
      Path (post c r committed) cut → infer cut = committed := by
  intro later
  have filled : Path (post c r false) later := .single (.recipient c _ (.record _ r))
  have stored : later.inbox r.id = some ⟨r.binding, none⟩ := by
    simp [later, post, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]
  refine ⟨?_, filled, .refl, by simp [TwoStageLedger.Keyed.State.record, stored], ?_⟩
  · intro eq
    rw [← eq] at stored
    simp [post, fresh] at stored
  · rintro ⟨infer, correct⟩
    have wrong := (correct false later filled).symm.trans (correct true later .refl)
    contradiction

end Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry
