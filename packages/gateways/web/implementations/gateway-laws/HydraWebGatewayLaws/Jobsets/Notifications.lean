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

namespace Source

open Hydra.WP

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
  { record := fun _ => if online then pure .replayed else throw cause
    acknowledge := fun _ _ => if online then pure .recorded else throw cause
    lookup := fun _ => pure (some ⟨item.binding, none⟩)
    pending := pure [item] }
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

end Admission

end Writer
end Hydra.Web.Jobsets.BuildNotifications.Subscription
