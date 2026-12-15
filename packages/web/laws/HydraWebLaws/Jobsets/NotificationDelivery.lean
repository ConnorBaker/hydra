module

public import HydraWeb.Jobsets.Notifications
public import HydraNotifications.Notifications.Runtime
public import HydraNotifications.Notifications.Refinement
import all HydraNotifications.Notifications.Refinement
public import HydraNotificationsJson.BuildDecisions
import all HydraWeb.Jobsets.Notifications
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Subscribers
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! A gateway delivery pass reopens the sender and this subscriber's
inbox. The two replacements may use different clients and IO states. -/

namespace Hydra.Web.Jobsets.BuildNotifications.Subscription

open Hydra.Controller.Notifications
open BuildDecisions
open BuildDecisions.V1 (outboxScope inboxScope)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Replies" => List ((Event × Subscriber) × Except IO.Error AttemptResult)
local notation "History" => State (Event × Subscriber) Subscriber Payload Row

/-- Observe both opens and the actual sweep, including individual failures. -/
public structure Pass (route : Subscription) (journal : JournalAccess)
    (history : String) (s : Token) (results : Replies) (t : Token) where
  /-- Scoped ledgers returned by reopening the publisher’s sender journal. -/
  sender : String → Ledger
  /-- Scoped ledgers returned by reopening this subscriber’s inbox. -/
  inbox : String → Ledger
  /-- IO state after the sender opens and before the inbox opens. -/
  opened : Token
  /-- IO state passed to the inventory read after both opens. -/
  start : Token
  /-- The sender opened at its configured history identity. -/
  resumed : journal.resume journal.pin.identity s = .ok sender opened
  /-- The subscriber opened at its independently configured identity. -/
  connected : route.inbox.resume route.inbox.pin.identity opened = .ok inbox start
  /-- The gateway used these exact ledgers for its hint-free sweep. -/
  reconciled : reconcile (sender (outboxScope history route.subscriber))
    (BuildDecisions.receiver history route.subscriber (inbox inboxScope)) [] start =
    ⟨.ok results, t⟩

variable {route : Subscription} {journal : JournalAccess} {history : String}
  {s t : Token} {results : Replies}

/-- Returning a pass requires both exact pins and a successful inventory.
The message transport can still fail on any individual occurrence. -/
public theorem sweep_iff :
    route.sweep journal history s = .ok results t ↔
      Nonempty (Pass route journal history s results t) := by
  unfold sweep
  constructor
  · intro run
    obtain ⟨sender, a, opened, run⟩ := Hydra.EST.bind_ok.mp run
    obtain ⟨handler, b, connected, run⟩ := Hydra.EST.bind_ok.mp run
    obtain ⟨inbox, resumed, rfl⟩ := Subscription.opened.mp connected
    obtain ⟨reply, c, read, done⟩ := Hydra.EST.bind_ok.mp run
    cases reply <;> cases done
    refine ⟨⟨sender, inbox, a, b, opened, resumed, ?_⟩⟩
    let call := reconcile (sender (outboxScope history route.subscriber))
      (BuildDecisions.receiver history route.subscriber (inbox inboxScope)) []
    change EST.Out.ok (call b).val (call b).state = _ at read
    cases h : call b with
    | mk answer u =>
      rw [h] at read
      cases read
      exact h
  · rintro ⟨pass⟩
    refine Hydra.EST.bind_ok.mpr ⟨_, _, pass.resumed, ?_⟩
    refine Hydra.EST.bind_ok.mpr ⟨_, _, Subscription.opened.mpr ⟨_, pass.connected, rfl⟩, ?_⟩
    refine Hydra.EST.bind_ok.mpr ⟨.ok results, t, ?_, rfl⟩
    let call := reconcile (pass.sender (outboxScope history route.subscriber))
      (BuildDecisions.receiver history route.subscriber (pass.inbox inboxScope)) []
    change EST.Out.ok (call pass.start).val (call pass.start).state = _
    have h : call pass.start = ⟨.ok results, t⟩ := pass.reconciled
    rw [h]

private theorem inventory_error (sender : Ledger)
    (recipient : Receiver (Event × Subscriber) Subscriber Payload Row)
    {cause : IO.Error} :
    ((do IO.ofExcept (← reconcile sender recipient [])) : IO Replies) s = .error cause t ↔
      ∃ original, sender.pending s = .error original t ∧ cause = IO.userError (toString original) := by
  have trace := Runtime.reconcile_trace sender recipient [] s
  let call := reconcile sender recipient []
  have lift : (liftM call : IO (Except IO.Error Replies)) s =
      .ok (call s).val (call s).state := rfl
  erw [Hydra.EST.bind_of_ok _ lift]
  unfold call
  cases read : sender.pending s with
  | error e u =>
    rw [read] at trace
    rw [trace]
    change EST.Out.error (IO.userError (toString e)) u = _ ↔ _
    simp [eq_comm, and_comm]
  | ok inventory u =>
    rw [read] at trace
    obtain ⟨results, v, returned, _⟩ := trace
    rw [returned]
    change EST.Out.ok results v = _ ↔ _
    simp

/-- A thrown error for the entire gateway sweep is confined to the
sender open, inbox open or scoped inventory read. Only the inventory
branch renders the original error through IO.ofExcept. -/
public theorem sweep_error_iff {cause : IO.Error} :
    route.sweep journal history s = .error cause t ↔
      journal.resume journal.pin.identity s = .error cause t ∨
      ∃ sender opened, journal.resume journal.pin.identity s = .ok sender opened ∧
        (route.inbox.resume route.inbox.pin.identity opened = .error cause t ∨
          ∃ inbox start original,
            route.inbox.resume route.inbox.pin.identity opened = .ok inbox start ∧
            (sender (outboxScope history route.subscriber)).pending start = .error original t ∧
            cause = IO.userError (toString original)) := by
  unfold sweep
  erw [Hydra.EST.bind_error]
  refine or_congr Iff.rfl (exists_congr fun sender => exists_congr fun opened => and_congr_right fun _ => ?_)
  erw [Hydra.EST.bind_error]
  have failed :
      route.receiver history opened = .error cause t ↔
        route.inbox.resume route.inbox.pin.identity opened = .error cause t := by
    unfold receiver
    erw [Hydra.EST.bind_error]
    refine ⟨?_, Or.inl⟩
    rintro (bad | ⟨_, _, _, bad⟩)
    · exact bad
    · cases bad
  refine or_congr failed ?_
  constructor
  · rintro ⟨handler, start, connected, bad⟩
    obtain ⟨inbox, resumed, rfl⟩ := Subscription.opened.mp connected
    obtain ⟨original, read, rendered⟩ := (inventory_error _ _).mp bad
    exact ⟨inbox, start, original, resumed, read, rendered⟩
  · rintro ⟨inbox, start, original, resumed, read, rendered⟩
    exact ⟨_, start, Subscription.opened.mpr ⟨inbox, resumed, rfl⟩,
      (inventory_error _ _).mpr ⟨original, read, rendered⟩⟩

/-- Even an empty pass requires both pinned opens and a positive empty
read of this subscriber's outbox. An error on a row cannot erase its key.
No read of the inbox's contents is needed. -/
public theorem sweep_empty_iff :
    route.sweep journal history s = .ok [] t ↔
      ∃ sender opened inbox start,
        journal.resume journal.pin.identity s = .ok sender opened ∧
        route.inbox.resume route.inbox.pin.identity opened = .ok inbox start ∧
        (sender (outboxScope history route.subscriber)).pending start = .ok [] t := by
  rw [sweep_iff]
  constructor
  · rintro ⟨pass⟩
    refine ⟨_, _, _, _, pass.resumed, pass.connected, ?_⟩
    have trace := Runtime.reconcile_trace (pass.sender (outboxScope history route.subscriber))
      (BuildDecisions.receiver history route.subscriber (pass.inbox inboxScope)) [] pass.start
    cases read : (pass.sender (outboxScope history route.subscriber)).pending pass.start with
    | error =>
      rw [read] at trace
      cases trace.symm.trans pass.reconciled
    | ok rows u =>
      rw [read] at trace
      obtain ⟨_, _, eq, walk⟩ := trace
      cases eq.symm.trans pass.reconciled
      have empty : rows = [] := by
        have ids := walk.ids
        simpa [prioritize] using ids.symm
      subst rows
      cases walk
      rfl
  · rintro ⟨sender, opened, inbox, start, resumed, connected, read⟩
    refine ⟨⟨sender, inbox, opened, start, resumed, connected, ?_⟩⟩
    have trace := Runtime.reconcile_trace (sender (outboxScope history route.subscriber))
      (BuildDecisions.receiver history route.subscriber (inbox inboxScope)) [] start
    rw [read] at trace
    obtain ⟨_, _, eq, walk⟩ := trace
    cases walk
    exact eq

private theorem committed {before : History} {row : Row} {reply : WriteResult}
    (accepted : reply = .recorded ∨ reply = .replayed)
    (decision : (before.acknowledge row row).1 = reply) :
    (before.acknowledge row row).2 row.id = some ⟨row.binding, some row⟩ := by
  subst reply
  cases known : before row.id with
  | none => simp [State.acknowledge, known] at accepted
  | some entry =>
    obtain ⟨binding, receipt⟩ := entry
    by_cases same : binding = row.binding
    · subst binding
      cases receipt with
      | none => simp [State.acknowledge, known]
      | some prior =>
        by_cases eq : prior = row
        · subst prior
          simp [State.acknowledge, known]
        · simp [State.acknowledge, known, eq] at accepted
    · simp [State.acknowledge, known, same] at accepted

/-- A recorded or replayed sender acknowledgement in a returned pass
identifies an admitted, verified occurrence. If the sender operation
refines the model and the replacement inventory describes a continuation
of that history, the second pass skips its key. Both handles may change. -/
public theorem Pass.after_acknowledgement
    {replacement : JournalAccess} {other : JournalAccess}
    {x y u : Token} {replies : Replies} {event : Event} {reply : WriteResult}
    {current : History} {inventory : List Row}
    (first : Pass route journal history s results t)
    (next : Pass ⟨route.subscriber, other⟩ replacement history x replies y)
    (member : ((event, route.subscriber), .ok (.acknowledgement reply)) ∈ results)
    (accepted : reply = .recorded ∨ reply = .replayed)
    (preserved : ∀ (row : Row) i j, row.id = (event, route.subscriber) →
      (first.sender (outboxScope history route.subscriber)).acknowledge row row i = .ok reply j →
      ∃ before : History, (before.acknowledge row row).1 = reply ∧
        Relation.ReflTransGen Runtime.Update (before.acknowledge row row).2 current)
    (read : (next.sender (outboxScope history route.subscriber)).pending next.start = .ok inventory u)
    (complete : ∀ row, row ∈ inventory ↔ row ∈ current.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup) :
    event.history = history ∧
    ∃ payload a b c d e status downstream,
      let row := Subscribers.occurrence event route.subscriber payload
      let sender := first.sender (outboxScope history route.subscriber)
      let inbox := first.inbox inboxScope
      sender.lookup row.id a = .ok (some ⟨row.binding, none⟩) b ∧
      inbox.record row b = .ok status c ∧ (status = .recorded ∨ status = .replayed) ∧
      inbox.lookup row.id c = .ok (some ⟨row.binding, downstream⟩) d ∧
      sender.acknowledge row row d = .ok reply e ∧
      current row.id = some ⟨row.binding, some row⟩ ∧
      current.acknowledge row row = (.replayed, current) ∧
      row.id ∉ replies.map Prod.fst := by
  obtain ⟨source, _, _, _, payload, a, b, c, d, e, status, downstream, _, _,
    found, admitted, valid, checked, submitted⟩ := BuildDecisions.acknowledged first.reconciled member
  let row := Subscribers.occurrence event route.subscriber payload
  obtain ⟨before, decision, steps⟩ := preserved row d e rfl submitted
  exact ⟨source, payload, a, b, c, d, e, status, downstream, found, admitted, valid, checked,
    submitted, Runtime.retained_receipt row (committed accepted decision) steps read complete unique
      next.reconciled⟩

/-- The gateway ran this exact attempt in this pass and reported its result.
The attempt can stop at its initial sender lookup. -/
public def Pass.attempted (pass : Pass route journal history s results t) (row : Row) : Prop :=
  ∃ a b result,
    (attempt (pass.sender (outboxScope history route.subscriber))
      (BuildDecisions.receiver history route.subscriber (pass.inbox inboxScope)) row).toBaseIO
        a = ⟨result, b⟩ ∧ (row.id, result) ∈ results

/-- When the earlier reply is missing, an inventory of a retained slot
determines whether its exact callback is attempted. An error after the
effect alone cannot distinguish the two cases. A changed lookup can
still prevent the attempt from contacting the recipient. -/
public theorem Pass.retry_iff
    {u : Token} {current : History} {inventory : List Row} {receipt : Option Row}
    (pass : Pass route journal history s results t)
    (row : Row) (known : current row.id = some ⟨row.binding, receipt⟩)
    (read : (pass.sender (outboxScope history route.subscriber)).pending pass.start = .ok inventory u)
    (complete : ∀ r, r ∈ inventory ↔ r ∈ current.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup) :
    (results.map Prod.fst).Nodup ∧
    (row.id ∈ results.map Prod.fst ↔ receipt = none) ∧
    (receipt = none → pass.attempted row) := by
  obtain ⟨once, keys, coverage⟩ := Runtime.complete_sweep current read complete unique pass.reconciled
  refine ⟨once, ?_, ?_⟩
  · rw [keys, known]
    simp
  · intro pending
    subst receipt
    exact coverage row ((current.mem_pending_iff row).mpr known)

private theorem updates (initial : History) (committed : List Row) :
    Relation.ReflTransGen Runtime.Update initial
      (committed.foldl (acceptVerified some) initial) := by
  induction committed generalizing initial with
  | nil => exact .refl
  | cons row rest ih =>
    exact .head (.acknowledge initial row row) (ih _)

/-- Across two actual gateway passes, let the only intervening sender
changes be the committed submissions of exact receipts. Each originally
pending row appears in the replacement attempts exactly when absent from
those commits. Neither pass needs to observe which submissions committed. -/
public theorem Pass.after_cut
    {replacement other : JournalAccess} {x y u v : Token} {replies : Replies}
    {initial : History} {inventory remaining : List Row}
    (first : Pass route journal history s results t)
    (next : Pass ⟨route.subscriber, other⟩ replacement history x replies y)
    (commits : List Row)
    (read : (first.sender (outboxScope history route.subscriber)).pending first.start = .ok inventory u)
    (full : ∀ r, r ∈ inventory ↔ r ∈ initial.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup)
    (again : (next.sender (outboxScope history route.subscriber)).pending next.start = .ok remaining v)
    (complete : ∀ r, r ∈ remaining ↔
      r ∈ (commits.foldl (acceptVerified some) initial).journal.pending)
    (once : (remaining.map Occurrence.id).Nodup)
    (row : Row) (owed : row ∈ inventory) :
    first.attempted row ∧ (replies.map Prod.fst).Nodup ∧
      (next.attempted row ↔ row ∉ commits) := by
  have pending := (full row).mp owed
  have known := (initial.mem_pending_iff row).mp pending
  obtain ⟨receipt, retained⟩ := Inbox.present (row := row) ⟨_, known⟩ (updates initial commits)
  obtain ⟨nodup, keys, retried⟩ := next.retry_iff row retained again complete once
  refine ⟨(Runtime.complete_sweep initial read full unique first.reconciled).2.2 row pending, nodup, ?_⟩
  have missing : receipt = none ↔ row ∉ commits := by
    have h := pending_after_receipts (fun row => row) initial commits row
    rw [State.mem_pending_iff, retained] at h
    simpa [pending] using h
  constructor
  · rintro ⟨_, _, result, _, member⟩
    exact missing.mp (keys.mp (List.mem_map.mpr ⟨_, member, rfl⟩))
  · exact fun h => retried (missing.mpr h)

end Hydra.Web.Jobsets.BuildNotifications.Subscription
