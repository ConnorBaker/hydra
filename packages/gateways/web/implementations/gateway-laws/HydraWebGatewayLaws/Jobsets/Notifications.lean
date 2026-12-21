module

public import HydraWeb.Jobsets.Notifications
public import HydraWeb.Jobsets.NotificationBinding
public import HydraAdmissionLaws.LiveAdmission
public import HydraAuthorityLaws.Execution.GrantAuthorization
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraCompletionSQLiteLaws.Store
public import HydraFoundationProof.WP
public import HydraNotificationsLaws.Notifications
public import HydraNotificationsLaws.Notifications.Subscribers
public import HydraNotificationsSQLiteLaws.Recovery
public import Mathlib.Order.Filter.AtTopBot.Basic
import all HydraWeb.Jobsets.Notifications
import all HydraWeb.Jobsets.NotificationSource
import all HydraWeb.Jobsets.NotificationBinding
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all HydraNotifications.Notifications.Subscribers
import all HydraNotificationsLaws.Notifications

/-! Build-decision notification source projection, gateway delivery sweeps,
service progress, and writer constraints. -/

namespace Hydra.Web.Jobsets.BuildNotifications

open Lean Hydra.Controller Hydra.Completion Hydra.Controller.Notifications
open Hydra.Controller.Notifications.BuildDecisions
open Hydra.Controller.Notifications.BuildDecisions.V1 (Pin inboxScope outboxScope)
open Hydra.Controller.Notifications.SQLite.BuildDecisions (bindSource readSource)

public theorem Subscription.opened {route : Subscription} {history : String}
    {s t : Hydra.WP.World} {handler : Receiver (Event × Subscriber) Subscriber Payload Row} :
    route.receiver history s = .ok handler t ↔
      ∃ inbox, route.inbox.resume route.inbox.pin.identity s = .ok inbox t ∧
        handler = BuildDecisions.receiver history route.subscriber (inbox "build-decisions-v1") := by
  unfold Subscription.receiver JournalAccess.reopen; dsimp only [inboxScope]
  exact ⟨fun h => let ⟨inbox, _, r, d⟩ := Hydra.WP.EIO.bind_ok h
      let ⟨h1, h2⟩ := Hydra.WP.EIO.pure_ok d; ⟨inbox, h2 ▸ r, h1.symm⟩,
    fun ⟨_, r, h⟩ => h ▸ Hydra.WP.EIO.bind_of_ok _ r ▸ Hydra.WP.EIO.pure_eq _ _⟩

/-- The typed producer preserves every field of the v1 key and payload,
including the exact event kind and all three terminal spellings. -/
public theorem Decision.toV1_eq (d : Decision) :
    d.toV1 =
      (⟨d.history, d.scope.1, d.scope.2, d.origin.attempt.invocation.toNat,
        d.origin.attempt.number.toNat, d.key.request.toNat, d.key.generation.toNat, "build-decision"⟩,
       ⟨d.origin.name, d.origin.selection, match d.outcome with
         | .succeeded => "success"
         | .failed => "failure"
         | .cancelled => "cancelled"⟩) := by
  rcases d with ⟨_, _, _, _, outcome⟩; cases outcome <;> rfl

namespace Source

open Hydra.WP

/-- Reproject the same retained selection from another source. The two
completion calls use authorized snapshots along one handoff history. Each
invocation lookup independently returns the original registration. These
are successful getter observations, not claims about availability, page
coverage, or which physical store served either call. -/
public theorem project_after_handoff {Entry : Type} {view : List Entry → Authorized.State}
    {before after : AuthorityHandoff.State Entry} {e f : Nat} {xs ys : List Entry}
    {left right : Source} {scopes : Array Scope} {intent : RealizationHandoff.SelectedIntent}
    {key : Key} {row : Decision} {a b c d u v w : World} {run : Registration}
    (allowed : before.CanAuthorize e xs)
    (steps : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize e xs allowed) after)
    (served : after.CanAuthorize f ys)
    (valid : ∀ l x, l ++ [x] <+: ys → Relation.ReflTransGen Authorized.State.Step (view l) (view (l ++ [x])))
    (named : left.history = right.history)
    (first : left.completion key a = .ok ((view xs).read key) b)
    (second : right.completion key u = .ok ((view ys).read key) v)
    (original : left.byInvocation intent.origin.attempt.invocation b = .ok (some run) c)
    (recovered : right.byInvocation intent.origin.attempt.invocation v = .ok (some run) w)
    (issued : left.project scopes intent key a = .ok (some row) d) :
    right.project scopes intent key u = .ok (some row) w := by
  have history := AuthorityHandoff.State.steps_of_prefix valid
    (AuthorityHandoff.State.authorized_reply_survives allowed steps served) List.prefix_rfl
  unfold project at issued ⊢
  rw [EIO.bind_of_ok _ first] at issued; rw [EIO.bind_of_ok _ second]
  cases known : (view xs).read key with
  | unknown | pending => rw [known] at issued; cases (EIO.pure_ok issued).1
  | terminal outcome =>
    have later : (view ys).read key = .terminal outcome :=
      Authorized.State.decisions_subset_steps history (a := (key, outcome)) known
    rw [known] at issued; rw [later]; dsimp only at issued ⊢
    rw [EIO.bind_of_ok _ original] at issued; rw [EIO.bind_of_ok _ recovered]
    cases recognized : scopes.contains run.scope
    · simp only [recognized, Bool.false_eq_true, ↓reduceIte] at issued; cases (EIO.pure_ok issued).1
    simp only [recognized, ↓reduceIte] at issued ⊢
    open Std.WP in apply Triple.of_ok issued
    set_option experimental.vcgen true in (vcgen; subst_vars)
    rename_i hsel hacc hrow; cases Option.some.inj hrow
    rw [EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨hsel, rfl⟩)]
    simp only [hacc, ↓reduceIte, ← named, EIO.pure_eq]

/-- Copies of a pending assignment can decide differently at the same
epoch. Both snapshots authorize locally, but the second cannot follow the
first protected observation in one handoff history. -/
public theorem copied_assignment :
    let key : Key := ⟨0, 0⟩
    let pending := ((Authorized.State.empty.reserve key).assign key none).2
    let fork := fun d : Outcome =>
      (⟨⟨⟨7, [d]⟩, [d], List.prefix_rfl⟩, .serving⟩ : AuthorityHandoff.State Outcome)
    let left := pending.resolve key 0 .failed
    let right := pending.resolve key 0 .succeeded
    left.1 = .committed ∧ left.2.read key = .terminal .failed ∧
    right.1 = .committed ∧ right.2.read key = .terminal .succeeded ∧
    (fork .succeeded).CanAuthorize 7 [.succeeded] ∧
    ∃ allowed : (fork .failed).CanAuthorize 7 [.failed],
      ¬ Relation.ReflTransGen AuthorityHandoff.State.Step
        ((fork .failed).authorize 7 [.failed] allowed) (fork .succeeded) := by
  intro key pending fork left right
  have served (d : Outcome) : (fork d).CanAuthorize 7 [d] :=
    ⟨⟨(by intro h; cases h), rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, served _, served _, fun steps => by
    simpa using AuthorityHandoff.State.authorized_reply_survives (served .failed) steps (served .succeeded)⟩

end Source

namespace Subscription

open Filter Hydra.Controller.Notifications Hydra.Semantics
open BuildDecisions
open Hydra.WP

local notation "Replies" => List ((Event × Subscriber) × Except IO.Error AttemptResult)
local notation "History" => State (Event × Subscriber) Subscriber Payload Row

/-- Observe both opens and the actual sweep, including individual failures. -/
public structure Pass (route : Subscription) (journal : JournalAccess)
    (history : String) (s : World) (results : Replies) (t : World) where
  /-- Scoped ledgers returned by reopening the publisher’s sender journal. -/
  sender : String → Ledger
  /-- Scoped ledgers returned by reopening this subscriber’s inbox. -/
  inbox : String → Ledger
  /-- IO state after the sender opens and before the inbox opens. -/
  opened : World
  /-- IO state passed to the inventory read after both opens. -/
  start : World
  /-- The sender opened at its configured history identity. -/
  resumed : journal.resume journal.pin.identity s = .ok sender opened
  /-- The subscriber opened at its independently configured identity. -/
  connected : route.inbox.resume route.inbox.pin.identity opened = .ok inbox start
  /-- The gateway used these exact ledgers for its hint-free sweep. -/
  reconciled : reconcile (sender (outboxScope history route.subscriber))
    (BuildDecisions.receiver history route.subscriber (inbox inboxScope)) [] start =
    ⟨.ok results, t⟩

variable {route : Subscription} {journal : JournalAccess} {history : String}
  {s t : World} {results : Replies}

private theorem reconcile_walk {sender : Ledger} {recipient : Receiver (Event × Subscriber) Subscriber Payload Row}
    {s t u : World} {results : Replies} {rows : List Row}
    (read : sender.pending s = .ok rows u) (ran : reconcile sender recipient [] s = ⟨.ok results, t⟩) :
    Runtime.Walk sender recipient u (prioritize [] rows) results t := by
  have trace := Runtime.reconcile_trace sender recipient [] s
  rw [read] at trace; obtain ⟨_, _, eq, walk⟩ := trace; cases eq.symm.trans ran; exact walk

private theorem walk_nil {sender : Ledger} {recipient : Receiver (Event × Subscriber) Subscriber Payload Row}
    {s u : World} (read : sender.pending s = .ok [] u) :
    reconcile sender recipient [] s = ⟨.ok [], u⟩ := by
  have trace := Runtime.reconcile_trace sender recipient [] s
  rw [read] at trace; obtain ⟨_, _, eq, walk⟩ := trace; cases walk; exact eq

private theorem walk_single {sender : Ledger} {recipient : Receiver (Event × Subscriber) Subscriber Payload Row}
    {s : World} {r : Row} {res : Except IO.Error AttemptResult}
    (read : sender.pending s = .ok [r] s) (one : (attempt sender recipient r).toBaseIO s = ⟨res, s⟩) :
    reconcile sender recipient [] s = ⟨.ok [(r.id, res)], s⟩ := by
  have trace := Runtime.reconcile_trace sender recipient [] s
  rw [read] at trace; obtain ⟨_, _, eq, walk⟩ := trace; simp only [prioritize, List.filter] at walk
  cases walk with | cons first rest => cases rest; rw [one] at first; cases first; exact eq

/-- Returning a pass requires both exact pins and a successful inventory.
The message transport can still fail on any individual occurrence. -/
public theorem sweep_iff :
    route.sweep journal history s = .ok results t ↔
      Nonempty (Pass route journal history s results t) := by
  unfold sweep; constructor
  · intro run
    obtain ⟨sender, a, opened, run⟩ := EIO.bind_ok run
    obtain ⟨_, b, connected, run⟩ := EIO.bind_ok run
    obtain ⟨inbox, resumed, rfl⟩ := Subscription.opened.mp connected
    obtain ⟨_, c, read, done⟩ := EIO.bind_ok run
    obtain ⟨rfl, rfl⟩ := IO.ofExcept_ok done
    exact ⟨⟨sender, inbox, a, b, opened, resumed, EIO.lift_BaseIO_ok read⟩⟩
  · rintro ⟨pass⟩
    erw [EIO.bind_of_ok _ pass.resumed, EIO.bind_of_ok _ (Subscription.opened.mpr ⟨_, pass.connected, rfl⟩),
      EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ pass.start |>.trans (by erw [pass.reconciled]))]
    exact IO.ofExcept_ok_iff.mpr ⟨rfl, rfl⟩

private theorem inventory_error (sender : Ledger)
    (recipient : Receiver (Event × Subscriber) Subscriber Payload Row) {cause : IO.Error} :
    ((do IO.ofExcept (← reconcile sender recipient [])) : IO Replies) s = .error cause t ↔
      ∃ original, sender.pending s = .error original t ∧ cause = IO.userError (toString original) := by
  have trace := Runtime.reconcile_trace sender recipient [] s
  cases hcall : reconcile sender recipient [] s with
  | mk answer w =>
    rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ s |>.trans (by rw [hcall]))]
    cases read : sender.pending s with
    | error e u =>
      rw [read] at trace; rw [trace] at hcall; cases hcall; rw [IO.ofExcept_error_iff]
      constructor
      · rintro ⟨_, herr, rfl, rfl⟩; cases herr; exact ⟨e, rfl, rfl⟩
      · rintro ⟨_, herr, rfl⟩; cases herr; exact ⟨e, rfl, rfl, rfl⟩
    | ok inventory u =>
      rw [read] at trace; obtain ⟨_, _, returned, _⟩ := trace; rw [returned] at hcall; cases hcall
      simp [IO.ofExcept_error_iff]

/-- A thrown error for the entire gateway sweep is confined to the
sender open, inbox open or scoped inventory read. Only the inventory
branch renders the original error through IO.ofExcept. -/
public theorem sweep_error_iff {cause : IO.Error} :
    route.sweep journal history s = .error cause t ↔
      journal.resume journal.pin.identity s = .error cause t ∨
      ∃ sender opened, journal.resume journal.pin.identity s = .ok sender opened ∧
        (route.inbox.resume route.inbox.pin.identity opened = .error cause t ∨
          ∃ inbox start original, route.inbox.resume route.inbox.pin.identity opened = .ok inbox start ∧
            (sender (outboxScope history route.subscriber)).pending start = .error original t ∧
            cause = IO.userError (toString original)) := by
  unfold sweep; erw [EIO.bind_error_iff]
  refine or_congr Iff.rfl (exists_congr fun sender => exists_congr fun opened => and_congr_right fun _ => ?_)
  erw [EIO.bind_error_iff]
  have failed : route.receiver history opened = .error cause t ↔
      route.inbox.resume route.inbox.pin.identity opened = .error cause t := by
    unfold receiver; erw [EIO.bind_error_iff]
    exact ⟨fun | .inl bad => bad | .inr ⟨_, _, _, bad⟩ => (EIO.pure_error_absurd bad).elim, Or.inl⟩
  refine or_congr failed ⟨fun ⟨_, start, conn, bad⟩ => ?_, fun ⟨inbox, start, orig, res, read, rend⟩ => ?_⟩
  · obtain ⟨inbox, resumed, rfl⟩ := Subscription.opened.mp conn
    obtain ⟨original, read, rendered⟩ := (inventory_error _ _).mp bad; exact ⟨inbox, start, original, resumed, read, rendered⟩
  · exact ⟨_, start, Subscription.opened.mpr ⟨inbox, res, rfl⟩, (inventory_error _ _).mpr ⟨orig, read, rend⟩⟩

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
  refine ⟨fun ⟨pass⟩ => ⟨_, _, _, _, pass.resumed, pass.connected, ?_⟩,
    fun ⟨sender, opened, inbox, start, resumed, connected, read⟩ =>
      ⟨⟨sender, inbox, opened, start, resumed, connected, walk_nil read⟩⟩⟩
  cases read : (pass.sender (outboxScope history route.subscriber)).pending pass.start with
  | error =>
    have trace := Runtime.reconcile_trace (pass.sender (outboxScope history route.subscriber))
      (BuildDecisions.receiver history route.subscriber (pass.inbox inboxScope)) [] pass.start
    rw [read] at trace; cases trace.symm.trans pass.reconciled
  | ok rows u =>
    have walk := reconcile_walk read pass.reconciled
    have empty : rows = [] := by simpa [prioritize] using walk.ids.symm
    subst rows; cases walk; rfl

private theorem committed {before : History} {row : Row} {reply : WriteResult}
    (accepted : reply = .recorded ∨ reply = .replayed) (decision : (before.acknowledge row.id row.binding row).1 = reply) :
    (before.acknowledge row.id row.binding row).2 row.id = some ⟨row.binding, some row⟩ := by
  subst reply; cases known : before row.id with
  | none => simp [TwoStageLedger.Keyed.State.acknowledge, known] at accepted
  | some entry =>
    obtain ⟨binding, receipt⟩ := entry
    by_cases same : binding = row.binding <;> cases receipt <;>
      simp_all [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry]
    rename_i prior; by_cases eq : prior = row <;> simp_all

/-- A recorded or replayed sender acknowledgement in a returned pass
identifies an admitted, verified occurrence. If the sender operation
refines the model and the replacement inventory describes a continuation
of that history, the second pass skips its key. Both handles may change. -/
public theorem Pass.after_acknowledgement {replacement other : JournalAccess}
    {x y u : World} {replies : Replies} {event : Event} {reply : WriteResult} {current : History} {inventory : List Row}
    (first : Pass route journal history s results t)
    (next : Pass ⟨route.subscriber, other⟩ replacement history x replies y)
    (member : ((event, route.subscriber), .ok (.acknowledgement reply)) ∈ results)
    (accepted : reply = .recorded ∨ reply = .replayed)
    (preserved : ∀ (row : Row) i j, row.id = (event, route.subscriber) →
      (first.sender (outboxScope history route.subscriber)).acknowledge row row i = .ok reply j →
      ∃ before : History, (before.acknowledge row.id row.binding row).1 = reply ∧
        Relation.ReflTransGen Runtime.Update (before.acknowledge row.id row.binding row).2 current)
    (read : (next.sender (outboxScope history route.subscriber)).pending next.start = .ok inventory u)
    (complete : ∀ row : Row, row ∈ inventory ↔ (row.id, row.binding) ∈ current.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup) :
    event.history = history ∧ ∃ payload a b c d e status downstream,
      let row := Subscribers.occurrence event route.subscriber payload
      let sender := first.sender (outboxScope history route.subscriber)
      let inbox := first.inbox inboxScope
      sender.lookup row.id a = .ok (some ⟨row.binding, none⟩) b ∧
      inbox.record row b = .ok status c ∧ (status = .recorded ∨ status = .replayed) ∧
      inbox.lookup row.id c = .ok (some ⟨row.binding, downstream⟩) d ∧
      sender.acknowledge row row d = .ok reply e ∧ current row.id = some ⟨row.binding, some row⟩ ∧
      current.acknowledge row.id row.binding row = (.replayed, current) ∧ row.id ∉ replies.map Prod.fst := by
  obtain ⟨source, _, _, _, payload, a, b, c, d, e, status, downstream, _, _,
    found, admitted, valid, checked, submitted⟩ := BuildDecisions.acknowledged first.reconciled member
  obtain ⟨before, decision, steps⟩ := preserved (Subscribers.occurrence event route.subscriber payload) d e rfl submitted
  exact ⟨source, payload, a, b, c, d, e, status, downstream, found, admitted, valid, checked,
    submitted, Runtime.retained_receipt _ (committed accepted decision) steps read complete unique next.reconciled⟩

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
public theorem Pass.retry_iff {u : World} {current : History} {inventory : List Row} {receipt : Option Row}
    (pass : Pass route journal history s results t) (row : Row) (known : current row.id = some ⟨row.binding, receipt⟩)
    (read : (pass.sender (outboxScope history route.subscriber)).pending pass.start = .ok inventory u)
    (complete : ∀ r : Row, r ∈ inventory ↔ (r.id, r.binding) ∈ current.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup) :
    (results.map Prod.fst).Nodup ∧ (row.id ∈ results.map Prod.fst ↔ receipt = none) ∧
    (receipt = none → pass.attempted row) := by
  obtain ⟨once, keys, coverage⟩ := Runtime.complete_sweep current read complete unique pass.reconciled
  refine ⟨once, by rw [keys, known]; simp, fun pending => ?_⟩
  subst receipt; exact coverage row ((TwoStageLedger.Keyed.State.mem_pending_iff current row.id row.binding).mpr known)

private theorem updates (initial : History) (committed : List Row) :
    Relation.ReflTransGen Runtime.Update initial (committed.foldl (acceptVerified some) initial) := by
  induction committed generalizing initial with
  | nil => exact .refl
  | cons _ _ ih => exact .head (.acknowledge initial _ _) (ih _)

/-- Across two actual gateway passes, let the only intervening sender
changes be the committed submissions of exact receipts. Each originally
pending row appears in the replacement attempts exactly when absent from
those commits. Neither pass needs to observe which submissions committed. -/
public theorem Pass.after_cut {replacement other : JournalAccess} {x y u v : World} {replies : Replies}
    {initial : History} {inventory remaining : List Row}
    (first : Pass route journal history s results t)
    (next : Pass ⟨route.subscriber, other⟩ replacement history x replies y) (commits : List Row)
    (read : (first.sender (outboxScope history route.subscriber)).pending first.start = .ok inventory u)
    (full : ∀ r : Row, r ∈ inventory ↔ (r.id, r.binding) ∈ initial.journal.pending) (unique : (inventory.map Occurrence.id).Nodup)
    (again : (next.sender (outboxScope history route.subscriber)).pending next.start = .ok remaining v)
    (complete : ∀ r : Row, r ∈ remaining ↔ (r.id, r.binding) ∈ (commits.foldl (acceptVerified some) initial).journal.pending)
    (once : (remaining.map Occurrence.id).Nodup) (row : Row) (owed : row ∈ inventory) :
    first.attempted row ∧ (replies.map Prod.fst).Nodup ∧ (next.attempted row ↔ row ∉ commits) := by
  have pending := (full row).mp owed
  obtain ⟨receipt, retained⟩ := Inbox.present (row := row)
    ⟨_, (TwoStageLedger.Keyed.State.mem_pending_iff initial row.id row.binding).mp pending⟩ (updates initial commits)
  obtain ⟨nodup, keys, retried⟩ := next.retry_iff row retained again complete once
  refine ⟨(Runtime.complete_sweep initial read full unique first.reconciled).2.2 row pending, nodup, ?_⟩
  have missing : receipt = none ↔ row ∉ commits := by
    have h := pending_after_receipts (fun row => row) initial commits row
    rw [TwoStageLedger.Keyed.State.mem_pending_iff, retained] at h; simpa [pending] using h
  exact ⟨fun ⟨_, _, _, _, member⟩ => missing.mp (keys.mp (List.mem_map.mpr ⟨_, member, rfl⟩)), fun h => retried (missing.mpr h)⟩

/-! Service for one build decision. Count returned delivery passes, allowing
new clients and unrelated IO states. Progress depends on overlapping
availability and a protected sender history across replacement. -/

/-- One completed gateway pass with a faithful, duplicate-free sender
inventory. The publisher and subscriber are fixed by the occurrence. -/
public structure Visit (row : Row) where
  /-- Sender access for this pass. -/
  journal : JournalAccess
  /-- Subscriber access for this pass. -/
  recipient : JournalAccess
  /-- IO state before reopening the journals. -/
  start : World
  /-- IO state after the sweep. -/
  finish : World
  /-- Per-occurrence observations, including errors. -/
  results : List ((Event × Subscriber) × Except IO.Error AttemptResult)
  /-- Exact operations of the returned gateway sweep. -/
  pass : Pass ⟨row.id.2, recipient⟩ journal row.id.1.history start results finish
  /-- Sender state at the inventory read. -/
  state : History
  /-- Evidence for that actual inventory call. -/
  inventory : ∃ rows u,
    (pass.sender (outboxScope row.id.1.history row.id.2)).pending pass.start = .ok rows u ∧
    (∀ r : Row, r ∈ rows ↔ (r.id, r.binding) ∈ state.journal.pending) ∧ (rows.map Occurrence.id).Nodup

namespace Visit

variable {row : Row}

/-- Recover the concrete sweep observation from a visit. -/
public theorem returned (v : Visit row) :
    (Subscription.mk row.id.2 v.recipient).sweep v.journal row.id.1.history v.start =
      .ok v.results v.finish :=
  sweep_iff.mpr ⟨v.pass⟩

private abbrev sender (v : Visit row) :=
  v.pass.sender (outboxScope row.id.1.history row.id.2)

private abbrev inbox (v : Visit row) := v.pass.inbox inboxScope

/-- The sender still reports this pending binding. Admission or replay
is followed by a confirming read of the same binding in the inbox. -/
public def Verified (v : Visit row) (start ready : World) : Prop :=
  ∃ a b status downstream,
    v.sender.lookup row.id start = .ok (some ⟨row.binding, none⟩) a ∧
    v.inbox.record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) ∧
    v.inbox.lookup row.id b = .ok (some ⟨row.binding, downstream⟩) ready

/-- For all attempts matching a returned result, a still pending obligation
can reach the verified inbox. The inventory premise supplies the attempt. -/
public def Contact (v : Visit row) : Prop :=
  ∀ a b result, (attempt v.sender (BuildDecisions.receiver row.id.1.history row.id.2 v.inbox)
      row).toBaseIO a = ⟨result, b⟩ → (row.id, result) ∈ v.results →
    ∃ ready, v.Verified a ready

/-- The sender answers at every state reached by a verified contact.
This alone does not require contact or prescribe the reply. -/
public def Responsive (v : Visit row) : Prop :=
  ∀ a ready, v.Verified a ready → ∃ reply t,
    v.sender.acknowledge row row ready = .ok reply t

/-- A returned acknowledgement agrees with the sender model at a point
between inventories. No commitment is inferred from an IO error. -/
public def Corresponds (v : Visit row) (later : History) : Prop :=
  ∀ reply, (row.id, .ok (.acknowledgement reply)) ∈ v.results →
    ∃ writing : History, Relation.ReflTransGen Runtime.Update v.state writing ∧
      (writing.acknowledge row.id row.binding row).1 = reply ∧
      Relation.ReflTransGen Runtime.Update (writing.acknowledge row.id row.binding row).2 later

/-- The occurrence is settled in the retained sender and absent from this
pass's results. Its downstream processing is independent. -/
public def Settled (v : Visit row) : Prop :=
  v.state row.id = some ⟨row.binding, some row⟩ ∧ row.id ∉ v.results.map Prod.fst

/-- Coincident contact and responsiveness force an actual acknowledgement
result, even if the journal can still refuse the submission. -/
public theorem answered (v : Visit row) (target : row.binding.destination = row.id.2)
    (owed : v.state row.id = some ⟨row.binding, none⟩) (contact : v.Contact) (responsive : v.Responsive) :
    ∃ reply, (row.id, .ok (.acknowledgement reply)) ∈ v.results := by
  obtain ⟨_, _, read, full, unique⟩ := v.inventory
  obtain ⟨a, b, result, tried, member⟩ := (v.pass.retry_iff row owed read full unique).2.2 rfl
  obtain ⟨ready, i, j, status, downstream, pending, recorded, ok, checked⟩ := contact a b result tried member
  obtain ⟨reply, t, submitted⟩ := responsive a ready ⟨i, j, status, downstream, pending, recorded, ok, checked⟩
  have h : attempt v.sender (BuildDecisions.receiver row.id.1.history row.id.2 v.inbox) row a = .ok (.acknowledgement reply) t :=
    BuildDecisions.acknowledgement_iff.mpr ⟨rfl, rfl, target, i, j, ready, status, downstream, pending, recorded, ok, checked, submitted⟩
  change (attempt v.sender (BuildDecisions.receiver row.id.1.history row.id.2 v.inbox) row).toBaseIO a = _ at tried
  rw [EIO.toBaseIO_eq_ok.mpr h] at tried; cases tried; exact ⟨reply, member⟩

private theorem kept {initial : History} (v : Visit row) {receipt : Row}
    (known : initial row.id = some ⟨row.binding, some receipt⟩) (steps : Relation.ReflTransGen Runtime.Update initial v.state) :
    v.state row.id = some ⟨row.binding, some receipt⟩ ∧ row.id ∉ v.results.map Prod.fst := by
  obtain ⟨_, _, read, full, unique⟩ := v.inventory
  have ⟨same, _, omitted⟩ := Runtime.retained_receipt row known steps read full unique v.pass.reconciled
  exact ⟨same, omitted⟩

/-- A reported sender write pins the exact receipt in every subsequent
state covered by the same sender history, including a concurrent lookup. -/
public theorem recorded_receipt (v : Visit row) {later : History}
    (written : (row.id, .ok (.acknowledgement .recorded)) ∈ v.results)
    (faithful : v.Corresponds later) : later row.id = some ⟨row.binding, some row⟩ := by
  obtain ⟨_, _, answer, after⟩ := faithful .recorded written
  exact Runtime.retained after (committed (.inl rfl) answer)

/-- Once a sweep reports a new sender receipt, any later complete
inventory in that sender history skips the occurrence. A second reported
write for the same key rules out that continuation, even if the two
senders later return identical receipts. -/
public theorem recorded_settles (v next : Visit row)
    (written : (row.id, .ok (.acknowledgement .recorded)) ∈ v.results)
    (faithful : v.Corresponds next.state) : next.Settled :=
  next.kept (v.recorded_receipt written faithful) .refl

/-- A joint opportunity while pending records the receipt or replays
a concurrent submission. The next inventory retains the exact evidence. -/
public theorem progress (v next : Visit row) (target : row.binding.destination = row.id.2)
    (owed : v.state row.id = some ⟨row.binding, none⟩) (contact : v.Contact) (responsive : v.Responsive)
    (faithful : v.Corresponds next.state) (canonical : ∀ r, next.state row.id = some ⟨row.binding, some r⟩ → r = row) :
    (∃ reply, (row.id, .ok (.acknowledgement reply)) ∈ v.results ∧ (reply = .recorded ∨ reply = .replayed)) ∧ next.Settled := by
  obtain ⟨reply, member⟩ := v.answered target owed contact responsive
  obtain ⟨writing, before, answer, after⟩ := faithful reply member
  obtain ⟨receipt, hit⟩ := Inbox.present (row := row) ⟨none, owed⟩ before
  cases receipt with
  | none =>
    have ack : (writing.acknowledge row.id row.binding row).2 row.id = some ⟨row.binding, some row⟩ := by
      simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, hit]
    exact ⟨⟨reply, member, .inl (by rw [← answer]; simp [TwoStageLedger.Keyed.State.acknowledge, hit])⟩, next.kept ack after⟩
  | some r =>
    have ack : (writing.acknowledge row.id row.binding row).2 row.id = some ⟨row.binding, some r⟩ := by
      simp [TwoStageLedger.Keyed.State.acknowledge, hit]
    obtain ⟨latest, skip⟩ := next.kept ack after; obtain rfl := canonical r latest
    exact ⟨⟨reply, member, .inr (by rw [← answer]; simp [TwoStageLedger.Keyed.State.acknowledge, hit])⟩, latest, skip⟩

/-- From any pending cut, recurring joint opportunities suffice for permanent
settlement across sender replacements. Only successful sweeps count as visits. -/
public theorem recurring (runs : Nat → Visit row) (target : row.binding.destination = row.id.2)
    (continuous : ∀ i j, i ≤ j → Relation.ReflTransGen Runtime.Update (runs i).state (runs j).state)
    (sound : ∀ i, (runs i).Corresponds (runs (i+1)).state)
    (canonical : ∀ i r, (runs i).state row.id = some ⟨row.binding, some r⟩ → r = row)
    (opportunities : ∃ᶠ i in atTop, (runs i).Contact ∧ (runs i).Responsive)
    (start : Nat) (owed : (runs start).state row.id = some ⟨row.binding, none⟩) :
    ∀ᶠ i in atTop, (runs i).Settled := by
  obtain ⟨i, hi, contact, responsive⟩ := frequently_atTop.mp opportunities start
  obtain ⟨receipt, hit⟩ := Inbox.present (row := row) ⟨none, owed⟩ (continuous start i hi)
  cases receipt with
  | some r => obtain rfl := canonical i r hit; exact eventually_atTop.mpr ⟨i, fun j hj => (runs j).kept hit (continuous i j hj)⟩
  | none =>
    obtain ⟨_, settled⟩ := (runs i).progress (runs (i+1)) target hit contact responsive (sound i) (canonical (i+1))
    exact eventually_atTop.mpr ⟨i+1, fun j hj => (runs j).kept settled.1 (continuous _ j hj)⟩

private def item : Row := ⟨(⟨"history", "project", "jobs", 1, 0, 0, 0, "build-decision"⟩, ⟨"audit", 0⟩), ⟨⟨"audit", 0⟩, ⟨["job"], "out", "success"⟩⟩⟩
private def waiting : History := Function.update (fun _ => none) item.id (some ⟨item.binding, none⟩)
private def client (cause : IO.Error) (online : Bool) : Ledger :=
  ⟨fun _ => if online then pure .replayed else throw cause, fun _ _ => if online then pure .recorded else throw cause,
   fun _ => pure (some ⟨item.binding, none⟩), pure [item]⟩
private def access (identity : String) (ledger : Ledger) : JournalAccess := ⟨.remote "test" identity, fun _ => pure (fun _ => ledger)⟩

private def sample (s : World) (cause : IO.Error) (write admit : Bool) : Visit item where
  journal := access "sender" (client cause write); recipient := access "recipient" (client cause admit)
  start := s; finish := s; state := waiting
  results := [(item.id, if write && admit then .ok (.acknowledgement .recorded) else .error cause)]
  pass := ⟨fun _ => client cause write, fun _ => client cause admit, s, s, EIO.pure_eq .., EIO.pure_eq ..,
    walk_single (EIO.pure_eq _ _) (by
      unfold attempt BuildDecisions.receiver Subscribers.receiver Inbox.receiver client item
      cases admit <;> cases write <;> simp only [Bool.and_false, Bool.and_true, beq_self_eq_true, ne_eq,
        not_true_eq_false, ↓reduceIte, Bool.false_eq_true, Option.isSome_none, decide_true,
        EIO.bind_eq, EIO.pure_eq, EIO.throw_eq, EIO.toBaseIO_eq])⟩
  inventory := by
    refine ⟨[item], s, EIO.pure_eq .., fun r => ?_, by simp⟩; rw [TwoStageLedger.Keyed.State.mem_pending_iff]
    by_cases eq : r.id = item.id
    · cases r with | mk id binding => dsimp only at eq; subst id; simp [waiting, item, eq_comm]
    · simp [waiting, Function.update, eq]; exact fun h => eq (congrArg Occurrence.id h)

private def stalled (s : World) (cause : IO.Error) (write : Bool) := sample s cause write (!write)

private def done (s : World) (cause : IO.Error) : Visit item :=
  let sender : Ledger := { client cause false with pending := pure [], lookup := fun _ => pure (some ⟨item.binding, some item⟩) }
  { journal := access "sender" sender, recipient := access "recipient" (client cause false)
    start := s, finish := s, results := [], state := (waiting.acknowledge item.id item.binding item).2
    pass := ⟨fun _ => sender, fun _ => client cause false, s, s, EIO.pure_eq .., EIO.pure_eq .., walk_nil (EIO.pure_eq _ _)⟩
    inventory := by
      refine ⟨[], s, EIO.pure_eq .., fun r => ?_, by simp⟩; rw [TwoStageLedger.Keyed.State.mem_pending_iff]
      by_cases eq : r.id = item.id <;> simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, waiting, Function.update, eq] }

/-- A joint opportunity and subsequent replacement satisfying every
progress premise, with a recorded sender reply and an empty next sweep. -/
public theorem joint (s : World) (cause : IO.Error) :
    ∃ (r : Row) (v next : Visit r),
      r.binding.destination = r.id.2 ∧ v.state r.id = some ⟨r.binding, none⟩ ∧
      v.Contact ∧ v.Responsive ∧ v.Corresponds next.state ∧
      (∀ x, next.state r.id = some ⟨r.binding, some x⟩ → x = r) ∧
      v.results = [(r.id, .ok (.acknowledgement .recorded))] ∧ next.Settled ∧ next.results = [] := by
  refine ⟨item, sample s cause true true, done s cause, rfl, by change waiting item.id = _; simp [waiting],
    fun a _ _ _ _ => ⟨a, a, a, .replayed, none, EIO.pure_eq .., EIO.pure_eq .., .inr rfl, EIO.pure_eq ..⟩,
    fun _ a _ => ⟨.recorded, a, EIO.pure_eq ..⟩,
    fun reply m => by simp [sample] at m; subst reply; exact ⟨waiting, .refl, by simp [TwoStageLedger.Keyed.State.acknowledge, waiting], .refl⟩,
    by simp [done, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, waiting, eq_comm], rfl,
    by simp [Settled, done, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, waiting], rfl⟩

/-- Separate recurring availability does not guarantee service. Both
journals reopen on every sweep. On contact rounds the sender fails,
and on rounds when it would record the receipt the inbox fails. -/
public theorem alternating (s : World) (cause : IO.Error) :
    ∃ (r : Row) (runs : Nat → Visit r),
      r.binding.destination = r.id.2 ∧
      (∀ i, (runs i).state r.id = some ⟨r.binding, none⟩ ∧
        (runs i).results = [(r.id, .error cause)] ∧ (runs i).Corresponds (runs (i+1)).state) ∧
      (∀ i j, i ≤ j → Relation.ReflTransGen Runtime.Update (runs i).state (runs j).state) ∧
      (∃ᶠ i in atTop, (runs i).Contact ∧ ∀ a, (runs i).Verified a a ∧
        ((runs i).pass.sender (outboxScope r.id.1.history r.id.2)).acknowledge r r a =
          .error cause a) ∧
      (∃ᶠ i in atTop, (runs i).Responsive ∧ ∀ a,
        ((runs i).pass.inbox inboxScope).record r a = .error cause a ∧
        ((runs i).pass.sender (outboxScope r.id.1.history r.id.2)).acknowledge r r a =
          .ok .recorded a) := by
  have verified : ∀ a, (stalled s cause false).Verified a a :=
    fun a => ⟨a, a, .replayed, none, EIO.pure_eq .., EIO.pure_eq .., .inr rfl, EIO.pure_eq ..⟩
  refine ⟨item, fun i => stalled s cause (i % 2 == 0), rfl,
    fun i => ⟨by change waiting item.id = _; simp [waiting], by simp [stalled, sample],
      fun _ m => by simp [stalled, sample] at m⟩,
    fun _ _ _ => .refl,
    frequently_atTop.mpr fun n => ⟨2*n+1, by omega, by
      dsimp only; rw [show ((2*n+1) % 2 == 0) = false by simp]
      exact ⟨fun a _ _ _ _ => ⟨a, verified a⟩, fun a => ⟨verified a, EIO.throw_eq _ _⟩⟩⟩,
    frequently_atTop.mpr fun n => ⟨2*n, by omega, by
      dsimp only; rw [show ((2*n) % 2 == 0) = true by simp]
      exact ⟨fun _ a _ => ⟨.recorded, a, EIO.pure_eq ..⟩, fun _ => ⟨EIO.throw_eq _ _, EIO.pure_eq ..⟩⟩⟩⟩

end Visit

/-! Receipts written by gateway build-decision senders. Publication can
introduce a pending binding. Acknowledgement uses the occurrence itself
as evidence even if its reply is lost. -/

namespace Writer

/-- A positive gateway verification requires evidence equal to the entire
occurrence, irrespective of the consumer’s own processing receipt. -/
public theorem exact_receipt {history : String} {sub : Subscriber} {inbox : Ledger}
    {row evidence : Row} {s t : World}
    (verified : (BuildDecisions.receiver history sub inbox).verify row evidence s = .ok true t) :
    evidence = row := by
  simp only [BuildDecisions.receiver, Subscribers.receiver] at verified
  split at verified
  · split at verified
    · obtain ⟨_, _, same, _⟩ := Inbox.verified_iff.mp verified; exact same.symm
    · exact absurd (EIO.pure_ok verified).1 (by decide)
  · exact absurd (EIO.pure_ok verified).1 (by decide)

private theorem bind_congr {α β : Type} {op : IO α} {f g : α → IO β}
    (agree : ∀ a s t, op s = .ok a t → f a = g a) : (op >>= f) = (op >>= g) := by
  funext s; cases run : op s with
  | error => rw [EIO.bind_of_error f run, EIO.bind_of_error g run]
  | ok a t => rw [EIO.bind_of_ok f run, EIO.bind_of_ok g run, agree a s t run]

private def restrict (sender : Ledger) : Ledger := {sender with acknowledge := fun row _ => sender.acknowledge row row}

private theorem attempt_eq (sender inbox : Ledger) (history : String) (sub : Subscriber) (row : Row) :
    attempt sender (BuildDecisions.receiver history sub inbox) row =
      attempt (restrict sender) (BuildDecisions.receiver history sub inbox) row := by
  unfold attempt restrict
  refine bind_congr fun | none, _, _, _ => rfl | some _, _, _, _ => ?_
  dsimp only; split; rfl; split; rfl
  refine bind_congr fun | none, _, _, _ => rfl | some _, _, _, _ => ?_
  exact bind_congr fun | false, _, _, _ => rfl | true, _, _, verified => by rw [exact_receipt verified]

private theorem reconcile_eq (sender inbox : Ledger) (history : String) (sub : Subscriber) :
    reconcile sender (BuildDecisions.receiver history sub inbox) [] =
      reconcile (restrict sender) (BuildDecisions.receiver history sub inbox) [] := by
  have eq := funext (attempt_eq sender inbox history sub); unfold reconcile; rw [eq]; rfl

/-- The gateway sweep is unchanged if every acknowledgement is forced
to submit the whole occurrence as evidence. This equality of IO actions
also covers per-row errors and failures before any acknowledgement. -/
public theorem sweep (route : Subscription) (journal : JournalAccess) (history : String) :
    route.sweep journal history = (do
      let sender ← journal.resume journal.pin.identity
      let handler ← route.receiver history
      let ledger := sender (outboxScope history route.subscriber)
      let exactSender := {ledger with acknowledge := fun row _ => ledger.acknowledge row row}
      IO.ofExcept (← reconcile exactSender handler [])) := by
  unfold Subscription.sweep JournalAccess.reopen
  refine bind_congr fun _ _ _ _ => bind_congr fun _ _ _ opened => ?_
  obtain ⟨inbox, _, rfl⟩ := Subscription.opened.mp opened
  rw [reconcile_eq]; rfl

/-- A sender publication or submission after a successful verification.
Verification constrains the evidence supplied by the submitter.
A lost reply permits a committed step or no change. -/
public inductive Step : History → History → Prop where
  /-- A scan may publish any binding, including a retry or conflict. -/
  | publish (state : History) (row : Row) : Step state (state.record row.id row.binding).2
  /-- A gateway may submit after its guarded verification succeeds. -/
  | submit (state : History) (row evidence : Row)
      {history : String} {sub : Subscriber} {inbox : Ledger} {s t : World}
      (verified : (BuildDecisions.receiver history sub inbox).verify row evidence s = .ok true t) :
      Step state (state.acknowledge row.id row.binding evidence).2

/-- An existing receipt must match the entire occurrence, including its binding. -/
public def Canonical (state : History) (row : Row) : Prop :=
  ∀ evidence, state row.id = some ⟨row.binding, some evidence⟩ → evidence = row

variable {initial later : History} {row : Row}

/-- Empty senders have no prior receipts to validate. -/
public theorem empty (row : Row) : Canonical (fun _ => none) row := by
  intro _ impossible; cases impossible

private theorem acknowledge_exact {state : History} {other : Row} (known : Canonical state row) :
    Canonical (state.acknowledge other.id other.binding other).2 row := by
  intro evidence hit; unfold TwoStageLedger.Keyed.State.acknowledge at hit
  split at hit; · exact known evidence hit
  split at hit; · exact known evidence hit
  next same =>
    split at hit
    · by_cases key : row.id = other.id
      · simp [TwoStageLedger.Keyed.updateEntry, key] at hit; cases row; cases other; simp_all
      · exact known evidence (by simpa [TwoStageLedger.Keyed.updateEntry, key] using hit)
    · exact known evidence hit

/-- For each key, any finite interleaving preserves a clean prior state.
No assumptions about receipts at other keys are needed. -/
public theorem preserved (known : Canonical initial row)
    (steps : Relation.ReflTransGen Step initial later) : Canonical later row := by
  induction steps with
  | refl => exact known
  | tail _ step ih =>
    cases step with
    | publish other =>
      intro evidence hit; unfold TwoStageLedger.Keyed.State.record at hit; split at hit
      · by_cases key : row.id = other.id
        · simp [TwoStageLedger.Keyed.updateEntry, key] at hit
        · exact ih evidence (by simpa [TwoStageLedger.Keyed.updateEntry, key] using hit)
      · exact ih evidence hit
    | submit _ _ verified => rw [exact_receipt verified]; exact acknowledge_exact ih

private theorem updates (steps : Relation.ReflTransGen Step initial later) :
    Relation.ReflTransGen Runtime.Update initial later :=
  Relation.ReflTransGen.mono (fun b _ => fun | .publish _ r => .record b r | .submit _ r e _ => .acknowledge b r e) initial later steps

private theorem pending (owed : initial row.id = some ⟨row.binding, none⟩) :
    Canonical initial row := fun _ hit => by simp [owed] at hit

/-- A pending cut and adjacent sender histories with only gateway writes
suffice for the receipt and continuity premises of recurring service.
Receipt admissibility elsewhere in the sender is irrelevant. -/
public theorem recurring (runs : Nat → Visit row) (target : row.binding.destination = row.id.2)
    (writers : ∀ i, Relation.ReflTransGen Step (runs i).state (runs (i+1)).state)
    (sound : ∀ i, (runs i).Corresponds (runs (i+1)).state)
    (opportunities : ∃ᶠ i in atTop, (runs i).Contact ∧ (runs i).Responsive)
    (start : Nat) (owed : (runs start).state row.id = some ⟨row.binding, none⟩) :
    ∀ᶠ i in atTop, (runs i).Settled := by
  have path (i j : Nat) (le : i ≤ j) : Relation.ReflTransGen Step (runs i).state (runs j).state := by
    induction le with | refl => exact .refl | step _ ih => exact ih.trans (writers _)
  refine Visit.recurring runs target (fun i j le => updates (path i j le)) sound (fun i evidence hit => ?_) opportunities start owed
  rcases le_total start i with after | before
  · exact preserved (pending owed) (path start i after) evidence hit
  · have prior := Runtime.retained (updates (path i start before)) hit; simp [owed] at prior

/-- A generic writer can fill a pending slot with any different receipt.
The gateway cannot produce that history. Even after arbitrary further
generic writes an exact retry conflicts and the key stays out of pending. -/
public theorem wrong_first {wrong : Row} (owed : initial row.id = some ⟨row.binding, none⟩) (different : wrong ≠ row)
    (steps : Relation.ReflTransGen Runtime.Update (initial.acknowledge row.id row.binding wrong).2 later) :
    (initial.acknowledge row.id row.binding wrong).1 = .recorded ∧
    later row.id = some ⟨row.binding, some wrong⟩ ∧ later.acknowledge row.id row.binding row = (.conflict, later) ∧
    (row.id, row.binding) ∉ later.journal.pending ∧ ¬ Relation.ReflTransGen Step initial later := by
  have recorded : (initial.acknowledge row.id row.binding wrong).2 row.id = some ⟨row.binding, some wrong⟩ := by
    simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, owed]
  have kept := Runtime.retained steps recorded
  exact ⟨by simp [TwoStageLedger.Keyed.State.acknowledge, owed], kept,
    TwoStageLedger.Keyed.State.acknowledge_conflict later row.id row.binding kept different,
    by simp [TwoStageLedger.Keyed.State.mem_pending_iff, kept],
    fun writers => different (preserved (pending owed) writers wrong kept)⟩

/-- Recover the sender outcome from a replacement sweep, even without
a reply to the original submission. A pending key can change during
the sweep. An exact receipt persists through every further update.
Checking the latter still needs an independent continuing admission. -/
public theorem replacement (v : Visit row) (owed : initial row.id = some ⟨row.binding, none⟩)
    (writers : Relation.ReflTransGen Step initial v.state) :
    let test := fun sender inbox => BuildDecisions.retained sender (BuildDecisions.receiver row.id.1.history row.id.2 inbox) row
    (v.pass.attempted row ∧ v.state row.id = some ⟨row.binding, none⟩ ∧
      ∀ (sender inbox : Ledger) (s u : World), sender.lookup row.id s = .ok (v.state row.id) u → test sender inbox s = .ok false u) ∨
    (row.id ∉ v.results.map Prod.fst ∧ v.state row.id = some ⟨row.binding, some row⟩ ∧
      v.state.acknowledge row.id row.binding row = (.replayed, v.state) ∧
      ∀ (sender inbox : Ledger) (s u t : World) (later admitted checked : History),
        row.binding.destination = row.id.2 → Relation.ReflTransGen Runtime.Update v.state later →
        sender.lookup row.id s = .ok (later row.id) u → (∃ receipt, admitted row.id = some ⟨row.binding, receipt⟩) →
        Relation.ReflTransGen Runtime.Update admitted checked → inbox.lookup row.id u = .ok (checked row.id) t →
        test sender inbox s = .ok true t) := by
  obtain ⟨_, _, read, complete, unique⟩ := v.inventory
  obtain ⟨receipt, hit⟩ := Inbox.present (row := row) ⟨_, owed⟩ (updates writers)
  obtain ⟨_, keys, retry⟩ := v.pass.retry_iff row hit read complete unique
  cases receipt with
  | none =>
    refine .inl ⟨retry rfl, hit, fun sender inbox s u lookup => ?_⟩
    rw [hit] at lookup; dsimp only; unfold BuildDecisions.retained
    rw [EIO.bind_of_ok _ lookup, ite_eq_right (by simp)]; exact EIO.pure_eq _ _
  | some evidence =>
    have eq := preserved (pending owed) writers evidence hit; subst evidence
    refine .inr ⟨(fun member => by cases keys.mp member), hit, by simp [TwoStageLedger.Keyed.State.acknowledge, hit],
      fun sender inbox s u t later admitted checked target after lookup bound continued seen => ?_⟩
    obtain ⟨receipt, kept⟩ := Inbox.present (row := row) bound continued
    exact BuildDecisions.retained_iff.mpr ⟨rfl, rfl, target, u, receipt, Runtime.retained after hit ▸ lookup, kept ▸ seen⟩

section Admission
variable {route : Subscription} {journal : JournalAccess} {history : String} {s t u : World} {results : Replies} {rest : List Row}

private theorem first_result (pass : Pass route journal history s results t)
    (read : (pass.sender (outboxScope history route.subscriber)).pending pass.start = .ok (row :: rest) u) :
    ∃ result v tail, results = (row.id, result) :: tail ∧
      (attempt (pass.sender (outboxScope history route.subscriber))
        (BuildDecisions.receiver history route.subscriber (pass.inbox inboxScope)) row).toBaseIO u = ⟨result, v⟩ := by
  have walk := reconcile_walk read pass.reconciled; simp [prioritize] at walk
  cases walk with | cons tried _ => exact ⟨_, _, _, rfl, tried⟩

private theorem routed {sender inbox : Ledger} (source : row.id.1.history = history)
    (subscriber : row.id.2 = route.subscriber) (target : row.binding.destination = route.subscriber) :
    attempt sender (BuildDecisions.receiver history route.subscriber inbox) row = attempt sender (Inbox.receiver inbox) row := by
  simp [attempt, BuildDecisions.receiver, Subscribers.receiver, source, subscriber, target]

/-- A different admission under this key survives even the recipient’s
own processing. Every correctly routed retry of the first pending row
against that history gets a conflict and reports no receipt. -/
public theorem conflicting_admission {a b : World} {other : Row} {before : History}
    (pass : Pass route journal history s results t)
    (read : (pass.sender (outboxScope history route.subscriber)).pending pass.start = .ok (row :: rest) u)
    (source : row.id.1.history = history) (subscriber : row.id.2 = route.subscriber) (target : row.binding.destination = route.subscriber)
    (pending : (pass.sender (outboxScope history route.subscriber)).lookup row.id u = .ok (some ⟨row.binding, none⟩) a)
    (known : ∃ downstream, initial other.id = some ⟨other.binding, downstream⟩) (key : other.id = row.id)
    (different : other.binding ≠ row.binding) (continued : Relation.ReflTransGen Runtime.Update initial before)
    (record : (pass.inbox inboxScope).record row a = .ok (before.record row.id row.binding).1 b) :
    before.record row.id row.binding = (.conflict, before) ∧
    (pass.inbox inboxScope).record row a = .ok .conflict b ∧ ∃ tail, results = (row.id, .ok .noReceipt) :: tail := by
  obtain ⟨_, hit⟩ := Inbox.present (row := other) known continued; rw [key] at hit
  have refused : before.record row.id row.binding = (.conflict, before) := by simp [TwoStageLedger.Keyed.State.record, hit, different]
  obtain ⟨_, _, tail, eq, tried⟩ := first_result pass read
  rw [routed source subscriber target, EIO.toBaseIO_eq_ok.mpr ((Inbox.no_receipt_iff (t := b) pending record).mpr ⟨rfl, _, hit, different⟩)] at tried
  cases tried; rw [refused] at record; exact ⟨refused, record, tail, eq⟩

/-- A crossed destination cannot even attempt a deposit, including when
the occurrence key names the expected publisher and subscriber. -/
public theorem crossed (inbox : Ledger) (wrong : row.binding.destination ≠ row.id.2) :
    (BuildDecisions.receiver history route.subscriber inbox).deliver row = pure none := by
  simp [BuildDecisions.receiver, Subscribers.receiver, Ne.symm wrong]

/-- The first pending row reaches the pinned inbox. An error from its
submission appears in the sweep, without identifying whether it committed. -/
public theorem interrupted {a b : World} {cause : IO.Error} (pass : Pass route journal history s results t)
    (read : (pass.sender (outboxScope history route.subscriber)).pending pass.start = .ok (row :: rest) u)
    (source : row.id.1.history = history) (subscriber : row.id.2 = route.subscriber) (target : row.binding.destination = route.subscriber)
    (pending : (pass.sender (outboxScope history route.subscriber)).lookup row.id u = .ok (some ⟨row.binding, none⟩) a)
    (lost : (pass.inbox inboxScope).record row a = .error cause b) : ∃ tail, results = (row.id, .error cause) :: tail := by
  obtain ⟨_, _, tail, eq, tried⟩ := first_result pass read
  rw [routed source subscriber target, EIO.toBaseIO_eq_error.mpr (Inbox.interrupted pending lost)] at tried
  cases tried; exact ⟨tail, eq⟩

/-- A retained consumer receipt pins the admission across replacement.
The next pass retries the original occurrence. Its inbox write replays,
verification sees that same consumer receipt, and the sender submission
carries the occurrence itself. The sender can still refuse the write. -/
public theorem replay_admission {a b c d : World} {prior : Row} {before checked : History} {reply : WriteResult}
    (pass : Pass route journal history s results t)
    (read : (pass.sender (outboxScope history route.subscriber)).pending pass.start = .ok (row :: rest) u)
    (source : row.id.1.history = history) (subscriber : row.id.2 = route.subscriber) (target : row.binding.destination = route.subscriber)
    (pending : (pass.sender (outboxScope history route.subscriber)).lookup row.id u = .ok (some ⟨row.binding, none⟩) a)
    (stored : initial row.id = some ⟨row.binding, some prior⟩) (resumed : Relation.ReflTransGen Runtime.Update initial before)
    (record : (pass.inbox inboxScope).record row a = .ok (before.record row.id row.binding).1 b)
    (continued : Relation.ReflTransGen Runtime.Update (before.record row.id row.binding).2 checked)
    (lookup : (pass.inbox inboxScope).lookup row.id b = .ok (checked row.id) c)
    (submit : (pass.sender (outboxScope history route.subscriber)).acknowledge row row c = .ok reply d) :
    (pass.inbox inboxScope).record row a = .ok .replayed b ∧
    (pass.inbox inboxScope).lookup row.id b = .ok (some ⟨row.binding, some prior⟩) c ∧
    ∃ tail, results = (row.id, .ok (.acknowledgement reply)) :: tail := by
  have replay : before.record row.id row.binding = (.replayed, before) := by simp [TwoStageLedger.Keyed.State.record, Runtime.retained resumed stored]
  rw [replay] at record continued; rw [Runtime.retained continued (Runtime.retained resumed stored)] at lookup
  obtain ⟨_, _, tail, eq, tried⟩ := first_result pass read
  rw [EIO.toBaseIO_eq_ok.mpr (BuildDecisions.acknowledgement_iff.mpr ⟨source, subscriber, target, a, b, c,
    .replayed, some prior, pending, record, .inr rfl, lookup, submit⟩)] at tried
  cases tried; exact ⟨record, lookup, tail, eq⟩

/-- A recheck can find a receipt written since the inventory was read.
Even a wrong receipt suppresses this attempt. No other sender operation
or receiver behavior is needed to determine the result and final IO state. -/
public theorem recheck {sender : Ledger} {evidence : Row} {v : World}
    (found : sender.lookup row.id u = .ok (some ⟨row.binding, some evidence⟩) v)
    (recipient : Receiver (Event × Subscriber) Subscriber Payload Row) :
    attempt sender recipient row u = .ok .alreadyAcknowledged v := by
  unfold attempt; rw [EIO.bind_of_ok _ found]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.isSome_some]; exact EIO.pure_eq _ _

private theorem after_prefix {sender : Ledger} {recipient : Receiver (Event × Subscriber) Subscriber Payload Row}
    {front : List Row} {prior : Replies} (headWalk : Runtime.Walk sender recipient s front prior u)
    (allRows : Runtime.Walk sender recipient s (front ++ rest) results t) :
    ∃ tail, results = prior ++ tail ∧ Runtime.Walk sender recipient u rest tail t := by
  induction headWalk generalizing results with
  | nil => exact ⟨results, rfl, allRows⟩
  | cons first _ ih => cases allRows with | cons actual later =>
    cases first.symm.trans actual; obtain ⟨tail, rfl, suffix⟩ := ih later; exact ⟨tail, rfl, suffix⟩

/-- When the lookup observes a peer’s reported write in the same
sender history, the current sweep keeps all earlier results,
reports that the entry is acknowledged, and continues from the lookup’s IO state. -/
public theorem settled_before_lookup {front : List Row} {prior : Replies} {checked : History} {a b : World} (current : Visit row)
    (read : (current.pass.sender (outboxScope row.id.1.history row.id.2)).pending current.pass.start = .ok (front ++ row :: rest) u)
    (earlier : Runtime.Walk (current.pass.sender (outboxScope row.id.1.history row.id.2))
      (BuildDecisions.receiver row.id.1.history row.id.2 (current.pass.inbox inboxScope)) u front prior a)
    (peer : Visit row) (written : (row.id, .ok (.acknowledgement .recorded)) ∈ peer.results) (continued : peer.Corresponds checked)
    (lookup : (current.pass.sender (outboxScope row.id.1.history row.id.2)).lookup row.id a = .ok (checked row.id) b) :
    ∃ tail, current.results = prior ++ (row.id, .ok .alreadyAcknowledged) :: tail ∧
      Runtime.Walk (current.pass.sender (outboxScope row.id.1.history row.id.2))
        (BuildDecisions.receiver row.id.1.history row.id.2 (current.pass.inbox inboxScope)) b rest tail current.finish := by
  have walk := reconcile_walk read current.pass.reconciled; simp [prioritize] at walk
  obtain ⟨_, equal, next⟩ := after_prefix earlier walk; rw [peer.recorded_receipt written continued] at lookup
  cases next with | cons tried suffix =>
  rw [EIO.toBaseIO_eq_ok.mpr (recheck lookup _)] at tried; cases tried; exact ⟨_, equal, suffix⟩

end Admission

end Writer
end Hydra.Web.Jobsets.BuildNotifications.Subscription
