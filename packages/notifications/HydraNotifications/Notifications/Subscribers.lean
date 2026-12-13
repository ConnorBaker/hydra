module

public import HydraNotifications.Notifications.Inbox
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Inbox
import all Init.System.IO
import all Init.System.ST

/-! One sender journal can serve subscribers with distinct inboxes.
An event identifies one publication within the sender's namespace.
The caller supplies the intended subscriptions and a stable logical
inbox for each. Recording all subscriptions atomically, running sweeps
and preserving the respective histories are deployment obligations. -/

namespace Hydra.Controller.Notifications.Subscribers

open Hydra.Protocol

variable {Event Subscriber Payload Evidence : Type}
local notation "Row" => Occurrence (Event × Subscriber) Subscriber Payload
local notation "InboxStore" => Store (Event × Subscriber) Subscriber Payload Evidence
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Each subscriber has its own acknowledgement slot for the event. -/
public def occurrence (event : Event) (subscriber : Subscriber) (payload : Payload) : Row :=
  ⟨(event, subscriber), subscriber, payload⟩

variable [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]

/-- Select an inbox by the immutable key. An inconsistent destination
cannot cause a deposit or verify an acknowledgement. -/
public def receiver (route : Subscriber → InboxStore) :
    Receiver (Event × Subscriber) Subscriber Payload Row where
  deliver row :=
    if row.id.2 = row.binding.destination then (Inbox.receiver (route row.id.2)).deliver row
    else pure none
  verify row receipt :=
    if row.id.2 = row.binding.destination then (Inbox.receiver (route row.id.2)).verify row receipt
    else pure false

variable {sender : Store (Event × Subscriber) Subscriber Payload
    (Occurrence (Event × Subscriber) Subscriber Payload)}
    {route : Subscriber → Store (Event × Subscriber) Subscriber Payload Evidence}
    {event : Event} {sub : Subscriber} {payload : Payload}
    {s t : Token} {hints : List (Event × Subscriber)}
    {results : List ((Event × Subscriber) × Except IO.Error AttemptResult)}

/-- Every attempt on a subscriber occurrence executes precisely the
selected inbox adapter, including the error and resulting IO state. -/
public theorem routed :
    attempt sender (receiver route) (occurrence event sub payload) =
      attempt sender (Inbox.receiver (route sub)) (occurrence event sub payload) := by
  simp only [attempt, receiver, occurrence, ↓reduceIte]
  rfl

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
  | error =>
    rw [read] at trace
    cases trace.symm.trans sweep
  | ok inventory start =>
    rw [read] at trace
    obtain ⟨_, _, eq, walk⟩ := trace
    cases eq.symm.trans sweep
    obtain ⟨⟨id, dest, body⟩, fromRead, same, u, a, b, c, v, receipt, found, sent, checked, ack⟩ :=
      walk.acknowledged _ _ member
    change id = (event, sub) at same
    subst id
    simp only [receiver] at sent checked
    split at sent
    · rename_i target
      subst dest
      simp only [ite_true] at checked
      obtain ⟨i, j, k, status, downstream, calls⟩ := Inbox.attempt_iff.mp
        ((Runtime.acknowledgement_iff ..).mpr ⟨_, _, _, _, found, sent, checked, ack⟩)
      obtain ⟨lookup, deposited, success, seen, offered⟩ := calls
      exact ⟨inventory, start, body, u, i, j, k, v, status, downstream, rfl,
        (prioritize_perm ..).mem_iff.mp fromRead, lookup, deposited, success, seen, offered,
        RequestReply.response_trace ⟨rfl, downstream, rfl⟩⟩
    · cases sent

/-- Two subscribers are owed the same payload. If the sender commits one
acknowledgement (possibly losing the reply), the next complete sweep skips
that subscriber. The other key is included exactly if still pending. In
that case even a sweep with no hints attempts the selected subscriber's
row. A changed sender lookup can stop it before any inbox contact. -/
public theorem after_cut
    {first second : Subscriber}
    {before current : State (Event × Subscriber) Subscriber Payload
      (Occurrence (Event × Subscriber) Subscriber Payload)}
    {inventory : List (Occurrence (Event × Subscriber) Subscriber Payload)} {u : Token}
    (different : first ≠ second)
    (owed : before (event, first) = some ⟨⟨first, payload⟩, none⟩)
    (other : before (event, second) = some ⟨⟨second, payload⟩, none⟩)
    (history : Relation.ReflTransGen Runtime.Update
      (before.acknowledge (occurrence event first payload)
        (occurrence event first payload)).2 current)
    (read : sender.pending s = .ok inventory u)
    (complete : ∀ row, row ∈ inventory ↔ row ∈ current.journal.pending)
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
  have kept : (before.acknowledge a a).2 a.id = some ⟨a.binding, some a⟩ := by
    simp [a, occurrence, State.acknowledge, owed]
  have untouched : (before.acknowledge a a).2 b.id = some ⟨b.binding, none⟩ := by
    simp [a, b, occurrence, State.acknowledge, owed, Function.update, Ne.symm different, other]
  obtain ⟨known, _, absent⟩ := Runtime.retained_receipt a kept history read complete unique sweep
  obtain ⟨receipt, binding⟩ := Inbox.present (row := b) ⟨_, untouched⟩ history
  obtain ⟨once, keys, covered⟩ := Runtime.complete_sweep current read complete unique sweep
  refine ⟨known, absent, once, receipt, binding, ?_, ?_⟩
  · change b.id ∈ results.map Prod.fst ↔ _
    rw [keys, binding]
    simp
  · intro pending
    subst receipt
    obtain ⟨x, y, result, step, member⟩ :=
      covered b ((current.mem_pending_iff b).mpr binding)
    refine ⟨x, y, result, ?_, member⟩
    unfold b at step
    rw [routed] at step
    exact step

end Hydra.Controller.Notifications.Subscribers
