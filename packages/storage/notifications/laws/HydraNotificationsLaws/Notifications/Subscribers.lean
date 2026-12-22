module

public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Cslib.Foundations.Control.Monad.IsMonadHom.List
public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
public import HydraNotifications.Notifications
public import HydraNotifications.Notifications.Inbox
public import HydraNotifications.Notifications.Subscribers
public import HydraNotifications.Notifications.BuildDecisions
public import HydraNotificationsLaws.Notifications
public import HydraSessions.RequestReply
public import Mathlib.Data.Nat.Pairing
public import HydraFoundationProof.WP
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Runtime
import all HydraNotifications.Notifications.Inbox
import all HydraNotifications.Notifications.Subscribers
import all HydraNotifications.Notifications.BuildDecisions
import all HydraSessions.RequestReply

/-! Inbox, subscriber routing, recovery, and build-decision laws for durable notifications. -/

namespace Hydra.Controller.Notifications

open Hydra.Protocol Hydra.Semantics Hydra.WP Std.WP

namespace Inbox

section
variable {Id Destination Payload Evidence : Type}
local notation "Row" => Occurrence Id Destination Payload

variable [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload]
variable {sender : Store Id Destination Payload (Occurrence Id Destination Payload)}
  {inbox : Store Id Destination Payload Evidence} {row receipt : Occurrence Id Destination Payload}
  {s t : World} {reply : WriteResult}

omit [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] in
/-- A receipt matches the original request and the recipient's retained
binding, independently of any later processing at that recipient. -/
@[expose] public def Accepts (observed : Option (Entry Destination Payload Evidence)) (row receipt : Row) : Prop :=
  row = receipt ∧ ∃ downstream, observed = some ⟨row.binding, downstream⟩

section
set_option experimental.vcgen true

/-- Every positive verification looked up the submitted binding in the
recipient inbox. A receipt for another occurrence cannot pass. -/
public theorem verified_iff :
    (receiver inbox).verify row receipt s = .ok true t ↔
      ∃ observed, inbox.lookup row.id s = .ok observed t ∧ Accepts observed row receipt := by
  simp only [receiver]
  split
  · rename_i wrong; exact ⟨fun h => absurd h (by intro h; apply Triple.of_ok h; vcgen),
      fun ⟨_, _, eq, _⟩ => (wrong eq).elim⟩
  rename_i same; have same' := of_not_not same
  constructor
  · intro run
    obtain ⟨entry, u, hread, hrest⟩ := EIO.bind_ok run
    cases entry with
    | none => exfalso; apply Triple.of_ok hrest; vcgen
    | some entry =>
      obtain ⟨binding, downstream⟩ := entry
      have hok : decide (binding = row.binding) = true ∧ u = t := by
        apply Triple.of_ok hrest; vcgen <;> simp_all
      obtain ⟨htrue, rfl⟩ := hok
      exact ⟨_, hread, same', downstream, by rw [of_decide_eq_true htrue]⟩
  · rintro ⟨_, read, _, downstream, rfl⟩
    rw [EIO.bind_of_ok _ read]; apply Triple.ok_of; vcgen

private theorem deliver_ok {status : WriteResult} (deposit : inbox.record row s = .ok status t)
    (accepted : status = .recorded ∨ status = .replayed) :
    (receiver inbox).deliver row s = .ok (some row) t := by
  unfold receiver; dsimp only; rw [EIO.bind_of_ok _ deposit]; apply Triple.ok_of
  rcases accepted with rfl | rfl <;> vcgen

/-- An acknowledgement result requires the exact sender binding, recipient
admission or replay, a confirming read there, and submission of this row
as evidence to the sender. The sender's reply can be a refusal. -/
private theorem attempt_iff :
    attempt sender (receiver inbox) row s = .ok (.acknowledgement reply) t ↔
      ∃ a b c status downstream,
        sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a ∧
        inbox.record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) ∧
        inbox.lookup row.id b = .ok (some ⟨row.binding, downstream⟩) c ∧
        sender.acknowledge row row c = .ok reply t := by
  rw [Runtime.acknowledgement_iff]
  constructor
  · rintro ⟨a, b, c, evidence, found, sent, checked, ack⟩
    obtain ⟨_, read, rfl, downstream, rfl⟩ := verified_iff.mp checked
    unfold receiver at sent
    obtain ⟨status, w, hrec, hres⟩ := EIO.bind_ok sent
    cases status with
    | recorded | replayed =>
      have hw : w = b := by apply Triple.of_ok hres; vcgen; simp_all
      subst w; exact ⟨a, b, c, _, downstream, found, hrec, by simp, read, ack⟩
    | conflict | unknown => exfalso; apply Triple.of_ok hres; vcgen; simp_all
  · rintro ⟨a, b, c, status, downstream, found, issued, success, read, ack⟩
    exact ⟨a, b, c, row, found, deliver_ok issued success, verified_iff.mpr ⟨_, read, rfl, downstream, rfl⟩, ack⟩

/-- Losing a recipient write reply propagates the error, without this invocation reaching
the sender acknowledgement. This observation alone cannot decide admission. -/
public theorem interrupted {a : World} {error : IO.Error}
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (lost : inbox.record row a = .error error t) :
    attempt sender (receiver inbox) row s = .error error t := by
  unfold attempt receiver; dsimp only; rw [EIO.bind_of_ok _ pending]
  simp only [ne_eq, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_error _ (EIO.bind_of_error _ lost)]

/-- Even after an answered deposit, the confirming read can fail. The row
returns that exact error at the read boundary without calling the sender
acknowledgement. This includes a deposit that replied with replay. -/
public theorem confirmation_error {a b : World} {error : IO.Error} {status : WriteResult}
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (deposit : inbox.record row a = .ok status b)
    (accepted : status = .recorded ∨ status = .replayed)
    (lost : inbox.lookup row.id b = .error error t) :
    attempt sender (receiver inbox) row s = .error error t := by
  have failed : (receiver inbox).verify row row b = .error error t := by
    simp only [receiver, ne_eq, not_true_eq_false, ite_false]; exact EIO.bind_of_error _ lost
  unfold attempt; rw [EIO.bind_of_ok _ pending]
  simp only [ne_eq, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ (deliver_ok deposit accepted)]; dsimp only; rw [EIO.bind_of_error _ failed]

end

variable [DecidableEq Evidence]

/-- Once admitted, an occurrence remains present through every modeled
update, including processing at the recipient or conflicting submissions. -/
public theorem present {initial later : State Id Destination Payload Evidence}
    (known : ∃ receipt, initial row.id = some ⟨row.binding, receipt⟩)
    (steps : Relation.ReflTransGen Runtime.Update initial later) :
    ∃ receipt, later row.id = some ⟨row.binding, receipt⟩ := by
  induction steps with
  | refl => exact known
  | tail _ step ih =>
    obtain ⟨prior, hit⟩ := ih
    cases step with
    | record other =>
      refine ⟨prior, ?_⟩
      by_cases same : other.id = row.id
      · simp [TwoStageLedger.Keyed.State.record, same, hit]
      · unfold TwoStageLedger.Keyed.State.record; split <;> simp [TwoStageLedger.Keyed.updateEntry, Ne.symm same, hit]
    | acknowledge other value =>
      by_cases same : other.id = row.id
      · simp [TwoStageLedger.Keyed.State.acknowledge, same, hit]; split
        · cases prior <;> simp [hit, TwoStageLedger.Keyed.updateEntry]
        · exact ⟨_, hit⟩
      · refine ⟨prior, ?_⟩; unfold TwoStageLedger.Keyed.State.acknowledge
        repeat split <;> try simp [TwoStageLedger.Keyed.updateEntry, Ne.symm same, hit]

/-- Suppose a lost recipient reply followed an actual admission. After
replacement a retry can submit the same evidence without another deposit.
Both handlers may change. The caller supplies the two histories in order,
including a sender write to a still pending or identically acknowledged
entry. No equality of handler identities or transport sessions is needed. -/
public theorem recover
    {previous : Store Id Destination Payload (Occurrence Id Destination Payload)}
    {original : Store Id Destination Payload Evidence}
    {initial before checked : State Id Destination Payload Evidence}
    {writing later : State Id Destination Payload (Occurrence Id Destination Payload)}
    {start looked failed a b c : World} {cause : IO.Error}
    (first : previous.lookup row.id start = .ok (some ⟨row.binding, none⟩) looked)
    (lost : original.record row looked = .error cause failed)
    (fresh : initial row.id = none)
    (history : Relation.ReflTransGen Runtime.Update (initial.record row.id row.binding).2 before)
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (record : inbox.record row a = .ok (before.record row.id row.binding).1 b)
    (interleaved : Relation.ReflTransGen Runtime.Update (before.record row.id row.binding).2 checked)
    (lookup : inbox.lookup row.id b = .ok (checked row.id) c)
    (eligible : writing row.id = some ⟨row.binding, none⟩ ∨
      writing row.id = some ⟨row.binding, some row⟩)
    (responded : sender.acknowledge row row c = .ok (writing.acknowledge row.id row.binding row).1 t)
    (preserved : Relation.ReflTransGen Runtime.Update (writing.acknowledge row.id row.binding row).2 later) :
    attempt previous (receiver original) row start = .error cause failed ∧
    before.record row.id row.binding = (.replayed, before) ∧
    inbox.record row a = .ok .replayed b ∧
    (∃ reply, attempt sender (receiver inbox) row s = .ok (.acknowledgement reply) t ∧
      (reply = .recorded ∨ reply = .replayed)) ∧
    later row.id = some ⟨row.binding, some row⟩ ∧ (row.id, row.binding) ∉ later.journal.pending ∧
    (RequestReply.caller row (Accepts (checked row.id))).MTr .ready
      [.request row, .response row] (.accepted row) := by
  have deposited : (initial.record row.id row.binding).2 row.id = some ⟨row.binding, none⟩ := by
    simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]
  obtain ⟨_, found⟩ := present (row := row) ⟨_, deposited⟩ history
  have replay : before.record row.id row.binding = (.replayed, before) := by
    simp [TwoStageLedger.Keyed.State.record, found]
  rw [replay] at record interleaved
  obtain ⟨current, read⟩ := present (row := row) ⟨_, found⟩ interleaved
  have committed : ((writing.acknowledge row.id row.binding row).1 = .recorded ∨
      (writing.acknowledge row.id row.binding row).1 = .replayed) ∧
      (writing.acknowledge row.id row.binding row).2 row.id = some ⟨row.binding, some row⟩ := by
    rcases eligible with live | live <;>
      simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, live]
  have known := Runtime.retained preserved committed.2
  rw [read] at lookup
  exact ⟨interrupted first lost, replay, record,
    ⟨_, attempt_iff.mpr ⟨a, b, c, .replayed, current, pending, record, .inr rfl, lookup, responded⟩, committed.1⟩,
    known, by rw [TwoStageLedger.Keyed.State.mem_pending_iff, known]; simp,
    RequestReply.response_trace ⟨rfl, current, read⟩⟩

end
end Inbox

namespace Subscribers

section
variable {Event Subscriber Payload Evidence : Type}
local notation "Row" => Occurrence (Event × Subscriber) Subscriber Payload
local notation "InboxStore" => Store (Event × Subscriber) Subscriber Payload Evidence

variable [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]
variable {sender : Store (Event × Subscriber) Subscriber Payload
    (Occurrence (Event × Subscriber) Subscriber Payload)}
  {route : Subscriber → Store (Event × Subscriber) Subscriber Payload Evidence}
  {event : Event} {sub : Subscriber} {payload : Payload}
  {s t : World} {hints : List (Event × Subscriber)}
  {results : List ((Event × Subscriber) × Except IO.Error AttemptResult)}

/-- Every attempt on a subscriber occurrence executes precisely the
selected inbox adapter, including the error and resulting IO state. -/
public theorem routed :
    attempt sender (receiver route) (occurrence event sub payload) =
      attempt sender (Inbox.receiver (route sub)) (occurrence event sub payload) := by
  simp only [attempt, receiver, occurrence, ↓reduceIte]; rfl

/-- Recover the exact operations behind an acknowledgement result in a
returned sweep. The typed exchange covers inbox admission even when
the sender refused the proposed receipt. -/
public theorem acknowledged {reply : WriteResult}
    (sweep : reconcile sender (receiver route) hints s = ⟨.ok results, t⟩)
    (member : ((event, sub), .ok (.acknowledgement reply)) ∈ results) :
    ∃ inventory start payload u a b c v status downstream,
      let row := occurrence event sub payload
      sender.pending s = .ok inventory start ∧ row ∈ inventory ∧
      sender.lookup (event, sub) u = .ok (some ⟨row.binding, none⟩) a ∧
      (route sub).record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) ∧
      (route sub).lookup (event, sub) b = .ok (some ⟨row.binding, downstream⟩) c ∧
      sender.acknowledge row row c = .ok reply v ∧
      (RequestReply.caller row (Inbox.Accepts (some ⟨row.binding, downstream⟩))).MTr
        .ready [.request row, .response row] (.accepted row) := by
  have trace := Runtime.reconcile_trace sender (receiver route) hints s
  cases read : sender.pending s with
  | error => rw [read] at trace; cases trace.symm.trans sweep
  | ok inventory start =>
    rw [read] at trace; obtain ⟨_, _, eq, walk⟩ := trace; cases eq.symm.trans sweep
    obtain ⟨⟨id, dest, body⟩, fromRead, same, u, a, b, c, v, receipt, found, sent, checked, ack⟩ :=
      walk.acknowledged _ _ member
    change id = (event, sub) at same; subst id
    simp only [receiver] at sent checked
    split at sent
    · subst dest; simp only [ite_true] at checked
      obtain ⟨i, j, k, status, downstream, lookup, deposited, success, seen, offered⟩ :=
        Inbox.attempt_iff.mp ((Runtime.acknowledgement_iff ..).mpr ⟨_, _, _, _, found, sent, checked, ack⟩)
      exact ⟨inventory, start, body, u, i, j, k, v, status, downstream, rfl,
        (prioritize_perm ..).mem_iff.mp fromRead, lookup, deposited, success, seen, offered,
        RequestReply.response_trace ⟨rfl, downstream, rfl⟩⟩
    · exfalso; set_option experimental.vcgen true in apply Triple.of_ok sent; vcgen; simp_all

/-- Two subscribers are owed the same payload. If the sender commits one
acknowledgement (possibly losing the reply), the next complete sweep skips
that subscriber. The other key is included exactly if still pending. In
that case even a sweep with no hints attempts the selected subscriber's
row. A changed sender lookup can stop it before any inbox contact. -/
public theorem after_cut
    {first second : Subscriber}
    {before current : State (Event × Subscriber) Subscriber Payload
      (Occurrence (Event × Subscriber) Subscriber Payload)}
    {inventory : List (Occurrence (Event × Subscriber) Subscriber Payload)} {u : World}
    (different : first ≠ second)
    (owed : before (event, first) = some ⟨⟨first, payload⟩, none⟩)
    (other : before (event, second) = some ⟨⟨second, payload⟩, none⟩)
    (history : Relation.ReflTransGen Runtime.Update
      (before.acknowledge (occurrence event first payload).id
        (occurrence event first payload).binding (occurrence event first payload)).2 current)
    (read : sender.pending s = .ok inventory u)
    (complete : ∀ row, row ∈ inventory ↔ (row.id, row.binding) ∈ current.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup)
    (sweep : reconcile sender (receiver route) hints s = ⟨.ok results, t⟩) :
    current (event, first) = some ⟨⟨first, payload⟩, some (occurrence event first payload)⟩ ∧
    (event, first) ∉ results.map Prod.fst ∧ (results.map Prod.fst).Nodup ∧
    ∃ receipt, current (event, second) = some ⟨⟨second, payload⟩, receipt⟩ ∧
      ((event, second) ∈ results.map Prod.fst ↔ receipt = none) ∧
      (receipt = none → ∃ x y result,
        (attempt sender (Inbox.receiver (route second)) (occurrence event second payload)).toBaseIO
          x = ⟨result, y⟩ ∧ ((event, second), result) ∈ results) := by
  let a := occurrence event first payload
  let b := occurrence event second payload
  have kept : (before.acknowledge a.id a.binding a).2 a.id = some ⟨a.binding, some a⟩ := by
    simp [a, occurrence, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, owed]
  have untouched : (before.acknowledge a.id a.binding a).2 b.id = some ⟨b.binding, none⟩ := by
    simp [a, b, occurrence, TwoStageLedger.Keyed.State.acknowledge,
      TwoStageLedger.Keyed.updateEntry, owed, Ne.symm different, other]
  obtain ⟨known, _, absent⟩ := Runtime.retained_receipt a kept history read complete unique sweep
  obtain ⟨receipt, binding⟩ := Inbox.present (row := b) ⟨_, untouched⟩ history
  obtain ⟨once, keys, covered⟩ := Runtime.complete_sweep current read complete unique sweep
  refine ⟨known, absent, once, receipt, binding, by change b.id ∈ _ ↔ _; rw [keys, binding]; simp, fun pending => ?_⟩
  subst receipt
  obtain ⟨x, y, result, step, member⟩ := covered b ((TwoStageLedger.Keyed.State.mem_pending_iff ..).mpr binding)
  unfold b at step; rw [routed] at step; exact ⟨x, y, result, step, member⟩

end

section Acknowledgement

variable {Event Subscriber Payload Evidence : Type}
  [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]
local notation "Row" => Occurrence (Event × Subscriber) Subscriber Payload

section
set_option experimental.vcgen true

/-- After an inbox confirms the occurrence, the attempt propagates exactly
the errors of the sender's acknowledgement. A confirmed deposit does not
determine whether that write committed or the recipient acted on the message. -/
public theorem acknowledgement_error_iff
    {sender : Store (Event × Subscriber) Subscriber Payload Row}
    {route : Subscriber → Store (Event × Subscriber) Subscriber Payload Evidence}
    {event : Event} {sub : Subscriber} {payload : Payload}
    {s a b c t : World} {status : WriteResult} {downstream : Option Evidence} {cause : IO.Error}
    (pending : sender.lookup (event, sub) s = .ok (some ⟨⟨sub, payload⟩, none⟩) a)
    (deposit : (route sub).record (occurrence event sub payload) a = .ok status b)
    (admitted : status = .recorded ∨ status = .replayed)
    (seen : (route sub).lookup (event, sub) b = .ok (some ⟨⟨sub, payload⟩, downstream⟩) c) :
    let row := occurrence event sub payload
    (RequestReply.caller row (Inbox.Accepts (some ⟨row.binding, downstream⟩))).MTr
      .ready [.request row, .response row] (.accepted row) ∧
    (attempt sender (receiver route) row s = .error cause t ↔
      sender.acknowledge row row c = .error cause t) := by
  let row := occurrence event sub payload
  refine ⟨RequestReply.response_trace ⟨rfl, downstream, rfl⟩, ?_⟩
  have sent : (Inbox.receiver (route sub)).deliver row a = .ok (some row) b := by
    unfold Inbox.receiver; dsimp only; rw [EIO.bind_of_ok _ deposit]; apply Triple.ok_of
    rcases admitted with rfl | rfl <;> vcgen
  have checked : (Inbox.receiver (route sub)).verify row row b = .ok true c :=
    Inbox.verified_iff.mpr ⟨_, seen, rfl, downstream, rfl⟩
  change (attempt sender (receiver route) (occurrence event sub payload) s = _ ↔ _)
  rw [routed]
  change (attempt sender (Inbox.receiver (route sub)) row s = _ ↔ _)
  change sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a at pending
  unfold attempt
  simp only [EIO.bind_of_ok _ pending, ne_eq, not_true_eq_false, ite_false, Option.isSome_none,
    Bool.false_eq_true, EIO.bind_of_ok _ sent, EIO.bind_of_ok _ checked, ite_true]
  exact ⟨fun failed => by apply Triple.of_error failed; vcgen; subst_vars; assumption,
    fun h => EIO.bind_of_error _ h⟩

end
end Acknowledgement

section Publishers

variable {Origin Event Subscriber Payload : Type}
  [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]

end Publishers

section Projection

variable {Event Subscriber Payload Evidence : Type}
  [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]
local notation "Row" => Occurrence (Event × Subscriber) Subscriber Payload
local notation "Sender" => State (Event × Subscriber) Subscriber Payload Row

/-- Project a single subscriber slot. A supplied payload applies the modeled
record operation, including replay or conflict. Its reply may be lost.
Interruption before reaching this subscriber leaves the slot unchanged. -/
public def project (before : Sender) (event : Event) (sub : Subscriber)
    (committed : Option Payload) : Sender :=
  committed.elim before fun body =>
    (before.record (occurrence event sub body).id (occurrence event sub body).binding).2

end Projection
end Subscribers

namespace BuildDecisions

variable {sender inbox : Ledger} {history : String} {subscriber : Subscriber}
  {s t : World} {reply : WriteResult}

section
set_option experimental.vcgen true

private theorem declined {row : Row} : (pure none : IO (Option Row)) s ≠ .ok (some row) t := by
  intro impossible; apply Triple.of_ok impossible; vcgen; contradiction

/-- The guarded receiver offers an acknowledgement exactly after checking
the publisher, subscriber, destination and the actual inbox admission.
The sender may still refuse the receipt. -/
public theorem acknowledgement_iff {row : Row} :
    attempt sender (receiver history subscriber inbox) row s = .ok (.acknowledgement reply) t ↔
      row.id.1.history = history ∧ row.id.2 = subscriber ∧ row.binding.destination = subscriber ∧
      ∃ a b c status downstream,
        sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a ∧
        inbox.record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) ∧
        inbox.lookup row.id b = .ok (some ⟨row.binding, downstream⟩) c ∧
        sender.acknowledge row row c = .ok reply t := by
  rw [← Inbox.attempt_iff, Runtime.acknowledgement_iff, Runtime.acknowledgement_iff]
  simp only [receiver, Subscribers.receiver, Bool.and_eq_true, beq_iff_eq]
  by_cases source : row.id.1.history = history
  · by_cases route : row.id.2 = subscriber
    · by_cases dest : row.binding.destination = subscriber
      · simp [source, route, dest]
      · simp [source, route, dest, Ne.symm dest, declined]
    · simp [source, route, declined]
  · simp [source, declined]

/-- Trace an acknowledgement through the actual build decision sweep.
A prior sender receipt can bypass inbox contact and has its own result. -/
public theorem acknowledged
    {event : Event} {sub : Subscriber} {hints : List (Event × Subscriber)}
    {results : List ((Event × Subscriber) × Except IO.Error AttemptResult)}
    (sweep : reconcile sender (receiver history subscriber inbox) hints s = ⟨.ok results, t⟩)
    (member : ((event, sub), .ok (.acknowledgement reply)) ∈ results) :
    event.history = history ∧ sub = subscriber ∧
    ∃ inventory start payload u a b c v status downstream,
      let row := Subscribers.occurrence event sub payload
      sender.pending s = .ok inventory start ∧ row ∈ inventory ∧
      sender.lookup row.id u = .ok (some ⟨row.binding, none⟩) a ∧
      inbox.record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) ∧
      inbox.lookup row.id b = .ok (some ⟨row.binding, downstream⟩) c ∧
      sender.acknowledge row row c = .ok reply v := by
  have trace := Runtime.reconcile_trace sender (receiver history subscriber inbox) hints s
  cases read : sender.pending s with
  | error => rw [read] at trace; cases trace.symm.trans sweep
  | ok inventory start =>
    rw [read] at trace; obtain ⟨_, _, eq, walk⟩ := trace; cases eq.symm.trans sweep
    obtain ⟨⟨id, dest, body⟩, fromRead, same, u, a, b, c, v, receipt, found, sent, checked, ack⟩ :=
      walk.acknowledged _ _ member
    change id = (event, sub) at same; subst id
    obtain ⟨source, route, target, i, j, k, status, downstream, calls⟩ := acknowledgement_iff.mp
      ((Runtime.acknowledgement_iff ..).mpr ⟨_, _, _, _, found, sent, checked, ack⟩)
    change dest = subscriber at target; change sub = subscriber at route; subst dest subscriber
    exact ⟨source, rfl, inventory, start, body, u, i, j, k, v, status, downstream, rfl,
      (prioritize_perm ..).mem_iff.mp fromRead, calls⟩

/-- The sender retained this exact acknowledgement and the guarded inbox
subsequently reported the same admission. These reads need not be atomic.
The recipient's own processing receipt is deliberately unconstrained. -/
public theorem retained_iff {row : Row} :
    retained sender (receiver history subscriber inbox) row s = .ok true t ↔
      row.id.1.history = history ∧ row.id.2 = subscriber ∧ row.binding.destination = subscriber ∧
      ∃ u downstream,
        sender.lookup row.id s = .ok (some ⟨row.binding, some row⟩) u ∧
        inbox.lookup row.id u = .ok (some ⟨row.binding, downstream⟩) t := by
  unfold retained
  simp only [receiver, Subscribers.receiver, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h; apply Triple.of_ok h; vcgen
    · exact And.left (by assumption)
    · exact And.right (by assumption)
    · exact ‹row.id.2 = row.binding.destination›.symm.trans (And.right (by assumption))
    · subst_vars
      obtain ⟨_, found, _, downstream, rfl⟩ :=
        Inbox.verified_iff.mp ‹(Inbox.receiver inbox).verify row row _ = .ok true _›
      exact ⟨_, downstream, ‹sender.lookup row.id s = .ok (some ⟨row.binding, some row⟩) _›, found⟩
  · rintro ⟨source, route, dest, u, downstream, read, found⟩
    rw [EIO.bind_of_ok _ read]; simp only [source, route, dest, and_self, ↓reduceIte]
    exact Inbox.verified_iff.mpr ⟨_, found, rfl, downstream, rfl⟩

end

end BuildDecisions

end Hydra.Controller.Notifications