module

public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Cslib.Foundations.Control.Monad.IsMonadHom.List
public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
public import HydraNotifications.Notifications.Subscribers
public import HydraNotificationsLaws.Notifications
public import HydraNotificationsLaws.Notifications.Inbox
public import HydraSessions.RequestReply
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Inbox
import all HydraNotifications.Notifications.Subscribers
public import HydraFoundationProof.WP

namespace Hydra.Controller.Notifications.Subscribers

open Hydra.Protocol Hydra.WP Hydra.Semantics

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
    · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in
      apply Triple.of_ok sent; vcgen; simp_all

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
    simp [a, occurrence, TwoStageLedger.Keyed.State.acknowledge,
      TwoStageLedger.Keyed.updateEntry, owed]
  have untouched : (before.acknowledge a.id a.binding a).2 b.id = some ⟨b.binding, none⟩ := by
    simp [a, b, occurrence, TwoStageLedger.Keyed.State.acknowledge,
      TwoStageLedger.Keyed.updateEntry, owed, Ne.symm different, other]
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
      covered b ((TwoStageLedger.Keyed.State.mem_pending_iff ..).mpr binding)
    refine ⟨x, y, result, ?_, member⟩
    unfold b at step
    rw [routed] at step
    exact step

/-- Every monadic attempt on a subscriber occurrence executes the selected inbox adapter. -/
public theorem routedM {m : Type → Type _} [Monad m]
    (sender : StoreM m (Event × Subscriber) Subscriber Payload
      (Occurrence (Event × Subscriber) Subscriber Payload))
    (route : Subscriber → StoreM m (Event × Subscriber) Subscriber Payload Evidence)
    (event : Event) (sub : Subscriber) (payload : Payload) :
    attemptM sender (receiverM route) (occurrence event sub payload) =
      attemptM sender (Inbox.receiverM (route sub)) (occurrence event sub payload) := by
  simp only [attemptM, receiverM, occurrence, ↓reduceIte]
  rfl

/-- Any monad homomorphism commutes with `Subscribers.receiverM`. -/
public theorem map_receiverM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (route : Subscriber → StoreM m (Event × Subscriber) Subscriber Payload Evidence) :
    (receiverM route).map f = receiverM (fun sub => (route sub).map f) := by
  simp only [ReceiverM.map, receiverM]
  congr 1
  · funext row
    split
    · rw [← Inbox.map_receiverM f hf]; rfl
    · exact hf.map_pure _
  · funext row receipt
    split
    · rw [← Inbox.map_receiverM f hf]; rfl
    · exact hf.map_pure _

end Hydra.Controller.Notifications.Subscribers
