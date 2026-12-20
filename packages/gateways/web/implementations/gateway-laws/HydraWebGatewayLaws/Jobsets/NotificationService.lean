module

public import HydraWebGatewayLaws.Jobsets.NotificationDelivery
import all HydraWebGatewayLaws.Jobsets.NotificationDelivery
public import HydraNotifications.Notifications.Inbox
public import HydraNotifications.Notifications.BuildDecisions
public import HydraNotificationsLaws.Notifications.BuildDecisions
public import Mathlib.Order.Filter.AtTopBot.Basic
import all HydraNotifications.Notifications
public import HydraNotificationsLaws.Notifications
import all HydraNotifications.Notifications.Subscribers
public import HydraNotificationsLaws.Notifications.Subscribers
import all HydraNotifications.Notifications.BuildDecisions
import all HydraWeb.Jobsets.Notifications
import all HydraNotifications.Notifications.Inbox
public import HydraFoundationProof.WP
import all HydraNotificationsLaws.Notifications.Runtime
public import HydraWebGatewayLaws.Jobsets.Notifications

/-! Service for one build decision. Count returned delivery passes, allowing
new clients and unrelated IO states. Progress depends on overlapping
availability and a protected sender history across replacement. -/

namespace Hydra.Web.Jobsets.BuildNotifications.Subscription

open Filter Hydra.Controller.Notifications Hydra.Semantics
open BuildDecisions
open BuildDecisions.V1 (outboxScope inboxScope)

open Hydra.WP
local notation "History" => State (Event × Subscriber) Subscriber Payload Row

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
public theorem answered (v : Visit row)
    (target : row.binding.destination = row.id.2)
    (owed : v.state row.id = some ⟨row.binding, none⟩)
    (contact : v.Contact) (responsive : v.Responsive) :
    ∃ reply, (row.id, .ok (.acknowledgement reply)) ∈ v.results := by
  obtain ⟨rows, _, read, full, unique⟩ := v.inventory
  obtain ⟨a, b, result, tried, member⟩ :=
    (v.pass.retry_iff row owed read full unique).2.2 rfl
  obtain ⟨ready, verified⟩ := contact a b result tried member
  obtain ⟨reply, t, submitted⟩ := responsive a ready verified
  obtain ⟨i, j, status, downstream, pending, recorded, ok, checked⟩ := verified
  have h : attempt v.sender (BuildDecisions.receiver row.id.1.history row.id.2 v.inbox) row a =
      .ok (.acknowledgement reply) t :=
    BuildDecisions.acknowledgement_iff.mpr ⟨rfl, rfl, target, i, j, ready, status, downstream,
      pending, recorded, ok, checked, submitted⟩
  change (attempt v.sender (BuildDecisions.receiver row.id.1.history row.id.2 v.inbox)
    row).toBaseIO a = _ at tried
  rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr h] at tried
  cases tried
  exact ⟨reply, member⟩

private theorem kept {initial : History} (v : Visit row) {receipt : Row}
    (known : initial row.id = some ⟨row.binding, some receipt⟩)
    (steps : Relation.ReflTransGen Runtime.Update initial v.state) :
    v.state row.id = some ⟨row.binding, some receipt⟩ ∧ row.id ∉ v.results.map Prod.fst := by
  obtain ⟨_, _, read, full, unique⟩ := v.inventory
  obtain ⟨same, _, omitted⟩ :=
    Runtime.retained_receipt row known steps read full unique v.pass.reconciled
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
    (faithful : v.Corresponds next.state) : next.Settled := by
  exact next.kept (v.recorded_receipt written faithful) .refl

/-- A joint opportunity while pending records the receipt or replays
a concurrent submission. The next inventory retains the exact evidence. -/
public theorem progress (v next : Visit row)
    (target : row.binding.destination = row.id.2)
    (owed : v.state row.id = some ⟨row.binding, none⟩)
    (contact : v.Contact) (responsive : v.Responsive)
    (faithful : v.Corresponds next.state)
    (canonical : ∀ r, next.state row.id = some ⟨row.binding, some r⟩ → r = row) :
    (∃ reply, (row.id, .ok (.acknowledgement reply)) ∈ v.results ∧
      (reply = .recorded ∨ reply = .replayed)) ∧ next.Settled := by
  obtain ⟨reply, member⟩ := v.answered target owed contact responsive
  obtain ⟨writing, before, answer, after⟩ := faithful reply member
  obtain ⟨receipt, hit⟩ := Inbox.present (row := row) ⟨none, owed⟩ before
  cases receipt with
  | none =>
    have ack : (writing.acknowledge row.id row.binding row).2 row.id = some ⟨row.binding, some row⟩ := by
      simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, hit]
    exact ⟨⟨reply, member, .inl (by rw [← answer]; simp [TwoStageLedger.Keyed.State.acknowledge, hit])⟩,
      next.kept ack after⟩
  | some r =>
    have ack : (writing.acknowledge row.id row.binding row).2 row.id = some ⟨row.binding, some r⟩ := by
      simp [TwoStageLedger.Keyed.State.acknowledge, hit]
    obtain ⟨latest, skip⟩ := next.kept ack after
    have eq := canonical r latest
    subst r
    exact ⟨⟨reply, member, .inr (by rw [← answer]; simp [TwoStageLedger.Keyed.State.acknowledge, hit])⟩,
      latest, skip⟩

/-- From any pending cut, recurring joint opportunities suffice for permanent
settlement across sender replacements. Only successful sweeps count as visits. -/
public theorem recurring (runs : Nat → Visit row)
    (target : row.binding.destination = row.id.2)
    (continuous : ∀ i j, i ≤ j → Relation.ReflTransGen Runtime.Update (runs i).state (runs j).state)
    (sound : ∀ i, (runs i).Corresponds (runs (i+1)).state)
    (canonical : ∀ i r, (runs i).state row.id = some ⟨row.binding, some r⟩ → r = row)
    (opportunities : ∃ᶠ i in atTop, (runs i).Contact ∧ (runs i).Responsive)
    (start : Nat) (owed : (runs start).state row.id = some ⟨row.binding, none⟩) :
    ∀ᶠ i in atTop, (runs i).Settled := by
  obtain ⟨i, hi, contact, responsive⟩ := frequently_atTop.mp opportunities start
  obtain ⟨receipt, hit⟩ := Inbox.present (row := row) ⟨none, owed⟩ (continuous start i hi)
  cases receipt with
  | some r =>
    have eq := canonical i r hit
    subst r
    exact eventually_atTop.mpr ⟨i, fun j hj => (runs j).kept hit (continuous i j hj)⟩
  | none =>
    obtain ⟨_, settled⟩ := (runs i).progress (runs (i+1)) target hit contact responsive
      (sound i) (canonical (i+1))
    exact eventually_atTop.mpr ⟨i+1, fun j hj => (runs j).kept settled.1 (continuous _ j hj)⟩



private def item : Row :=
  ⟨(⟨"history", "project", "jobs", 1, 0, 0, 0, "build-decision"⟩, ⟨"audit", 0⟩),
    ⟨⟨"audit", 0⟩, ⟨["job"], "out", "success"⟩⟩⟩

private def waiting : History :=
  Function.update (fun _ => none) item.id (some ⟨item.binding, none⟩)

private def client (cause : IO.Error) (online : Bool) : Ledger :=
  ⟨fun _ => if online then pure .replayed else throw cause,
   fun _ _ => if online then pure .recorded else throw cause,
   fun _ => pure (some ⟨item.binding, none⟩), pure [item]⟩

private def access (identity : String) (ledger : Ledger) : JournalAccess :=
  ⟨.remote "test" identity, fun _ => pure (fun _ => ledger)⟩

private def sample (s : World) (cause : IO.Error) (write admit : Bool) : Visit item where
  journal := access "sender" (client cause write)
  recipient := access "recipient" (client cause admit)
  start := s
  finish := s
  results := [(item.id, if write && admit then .ok (.acknowledgement .recorded) else .error cause)]
  pass := ⟨fun _ => client cause write, fun _ => client cause admit, s, s, EIO.pure_eq .., EIO.pure_eq ..,
    by
      have trace := Runtime.reconcile_trace (client cause write)
        (BuildDecisions.receiver item.id.1.history item.id.2 (client cause admit)) [] s
      have hpend : (client cause write).pending s = .ok [item] s := EIO.pure_eq _ _
      rw [hpend] at trace
      obtain ⟨results, t, hrec, walk⟩ := trace
      simp only [prioritize, List.filter] at walk
      cases walk with
      | cons first rest =>
        cases rest
        rw [hrec]
        have h : (attempt (client cause write)
            (BuildDecisions.receiver item.id.1.history item.id.2 (client cause admit)) item).toBaseIO s =
            ⟨if write && admit then .ok (.acknowledgement .recorded) else .error cause, s⟩ := by
          open Hydra.WP Std.WP in
          apply Triple.BaseIO_of
          cases write <;> cases admit <;> (
            dsimp only [attempt, BuildDecisions.receiver, Subscribers.receiver, Inbox.receiver, client, item]
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
            set_option experimental.vcgen true in vcgen; simp_all)
        rw [h] at first
        cases first
        rfl⟩
  state := waiting
  inventory := by
    refine ⟨[item], s, EIO.pure_eq .., ?_, by simp⟩
    intro r
    rw [TwoStageLedger.Keyed.State.mem_pending_iff]
    by_cases eq : r.id = item.id
    · cases r with | mk id binding =>
      dsimp only at eq
      subst id
      simp [waiting, item, eq_comm]
    · simp [waiting, Function.update, eq]
      exact fun h => eq (congrArg Occurrence.id h)

private def stalled (s : World) (cause : IO.Error) (write : Bool) :=
  sample s cause write (!write)

private def done (s : World) (cause : IO.Error) : Visit item :=
  let sender : Ledger := { client cause false with
    pending := pure []
    lookup := fun _ => pure (some ⟨item.binding, some item⟩) }
  { journal := access "sender" sender
    recipient := access "recipient" (client cause false)
    start := s
    finish := s
    results := []
    pass := ⟨fun _ => sender, fun _ => client cause false, s, s, EIO.pure_eq .., EIO.pure_eq .., by
      have trace := Runtime.reconcile_trace sender
        (BuildDecisions.receiver item.id.1.history item.id.2 (client cause false)) [] s
      have hpend : sender.pending s = .ok [] s := EIO.pure_eq _ _
      rw [hpend] at trace
      obtain ⟨results, t, hrec, walk⟩ := trace
      simp only [prioritize, List.filter] at walk
      cases walk
      exact hrec⟩
    state := (waiting.acknowledge item.id item.binding item).2
    inventory := by
      refine ⟨[], s, EIO.pure_eq .., ?_, by simp⟩
      intro r
      rw [TwoStageLedger.Keyed.State.mem_pending_iff]
      by_cases eq : r.id = item.id <;>
        simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, waiting, Function.update, eq] }

/-- A joint opportunity and subsequent replacement satisfying every
progress premise, with a recorded sender reply and an empty next sweep. -/
public theorem joint (s : World) (cause : IO.Error) :
    ∃ (r : Row) (v next : Visit r),
      r.binding.destination = r.id.2 ∧ v.state r.id = some ⟨r.binding, none⟩ ∧
      v.Contact ∧ v.Responsive ∧ v.Corresponds next.state ∧
      (∀ x, next.state r.id = some ⟨r.binding, some x⟩ → x = r) ∧
      v.results = [(r.id, .ok (.acknowledgement .recorded))] ∧
      next.Settled ∧ next.results = [] := by
  refine ⟨item, sample s cause true true, done s cause, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl⟩
  · change waiting item.id = _
    simp [waiting]
  · exact fun a _ _ _ _ => ⟨a, a, a, .replayed, none, EIO.pure_eq .., EIO.pure_eq .., .inr rfl, EIO.pure_eq ..⟩
  · exact fun _ a _ => ⟨.recorded, a, EIO.pure_eq ..⟩
  · intro reply member
    simp [sample] at member
    subst reply
    exact ⟨waiting, .refl, by simp [TwoStageLedger.Keyed.State.acknowledge, waiting], .refl⟩
  · simp [done, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, waiting, eq_comm]
  · simp [Settled, done, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, waiting]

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
  refine ⟨item, fun i => stalled s cause (i % 2 == 0), rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨by change waiting item.id = _; simp [waiting], by simp [stalled, sample], ?_⟩
    intro reply member
    simp [stalled, sample] at member
  · exact fun _ _ _ => .refl
  · have verified : ∀ a, (stalled s cause false).Verified a a :=
      fun a => ⟨a, a, .replayed, none, EIO.pure_eq .., EIO.pure_eq .., .inr rfl, EIO.pure_eq ..⟩
    apply frequently_atTop.mpr
    intro n
    refine ⟨2*n+1, by omega, ?_⟩
    dsimp only
    rw [show ((2*n+1) % 2 == 0) = false by simp]
    exact ⟨fun a _ _ _ _ => ⟨a, verified a⟩, fun a => ⟨verified a, EIO.throw_eq _ _⟩⟩
  · apply frequently_atTop.mpr
    intro n
    refine ⟨2*n, by omega, ?_⟩
    dsimp only
    rw [show ((2*n) % 2 == 0) = true by simp]
    exact ⟨fun _ a _ => ⟨.recorded, a, EIO.pure_eq ..⟩, fun _ => ⟨EIO.throw_eq _ _, EIO.pure_eq ..⟩⟩

end Visit
end Hydra.Web.Jobsets.BuildNotifications.Subscription
