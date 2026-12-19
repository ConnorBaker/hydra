module

public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Cslib.Foundations.Control.Monad.IsMonadHom.List
public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
public import HydraNotifications.Notifications.BuildDecisions
public import HydraNotificationsLaws.Notifications
public import HydraNotificationsLaws.Notifications.Subscribers
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Inbox
import all HydraNotifications.Notifications.Subscribers
import all HydraNotifications.Notifications.BuildDecisions
import HydraFoundationProof.WP

namespace Hydra.Controller.Notifications.BuildDecisions

open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {sender inbox : Ledger} {history : String} {subscriber : Subscriber}
    {s t : Token} {reply : WriteResult}

section
set_option experimental.vcgen true

private theorem declined {row : Row} : (pure none : IO (Option Row)) s ≠ .ok (some row) t := by
  intro impossible
  apply Triple.of_ok impossible
  vcgen; contradiction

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
    obtain ⟨source, route, target, i, j, k, status, downstream, calls⟩ := acknowledgement_iff.mp
      ((Runtime.acknowledgement_iff ..).mpr ⟨_, _, _, _, found, sent, checked, ack⟩)
    change dest = subscriber at target
    change sub = subscriber at route
    subst dest subscriber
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
  · intro h
    apply Triple.of_ok h
    vcgen
    · exact And.left (by assumption)
    · exact And.right (by assumption)
    · exact ‹row.id.2 = row.binding.destination›.symm.trans (And.right (by assumption))
    · subst_vars
      obtain ⟨_, found, _, downstream, rfl⟩ :=
        Inbox.verified_iff.mp ‹(Inbox.receiver inbox).verify row row _ = .ok true _›
      exact ⟨_, downstream, ‹sender.lookup row.id s = .ok (some ⟨row.binding, some row⟩) _›, found⟩
  · rintro ⟨source, route, dest, u, downstream, read, found⟩
    rw [EIO.bind_of_ok _ read]
    simp only [source, route, dest, and_self, ↓reduceIte]
    exact Inbox.verified_iff.mpr ⟨_, found, rfl, downstream, rfl⟩

end

/-- Any monad homomorphism commutes with `BuildDecisions.receiverM`. -/
public theorem map_receiverM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (history : String) (subscriber : Subscriber) (inbox : LedgerM m) :
    (receiverM history subscriber inbox).map f =
      receiverM history subscriber (inbox.map f) := by
  simp only [ReceiverM.map, receiverM]
  congr 1
  · funext row
    split
    · rw [← Subscribers.map_receiverM f hf]; rfl
    · exact hf.map_pure _
  · funext row receipt
    split
    · rw [← Subscribers.map_receiverM f hf]; rfl
    · exact hf.map_pure _

/-- Any monad homomorphism commutes with `BuildDecisions.retainedM`. -/
public theorem map_retainedM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (outbox : LedgerM m)
    (recipient : ReceiverM m (Event × Subscriber) Subscriber Payload Row)
    (row : Row) :
    f (retainedM outbox recipient row) =
      retainedM (outbox.map f) (recipient.map f) row := by
  simp only [retainedM, StoreM.map, ReceiverM.map, hf.map_bind]
  congr 1; funext current
  split
  · rfl
  · exact hf.map_pure _

end Hydra.Controller.Notifications.BuildDecisions
