module

public import HydraNotifications.Notifications.Subscribers
import all HydraNotifications.Notifications.Subscribers

/-! A build decision identifies an occurrence in a source history. Each
subscriber generation has an independent admission and receipt. -/

public section

namespace Hydra.Controller.Notifications.BuildDecisions

structure Subscriber where
  name : String
  generation : Nat
  deriving DecidableEq

structure Event where
  history : String
  project : String
  jobset : String
  invocation : Nat
  attempt : Nat
  request : Nat
  generation : Nat
  kind : String := "build-decision"
  deriving DecidableEq

structure Payload where
  job : List String
  output : String
  decision : String
  deriving DecidableEq

abbrev Row := Occurrence (Event × Subscriber) Subscriber Payload
abbrev Ledger := Store (Event × Subscriber) Subscriber Payload Row
abbrev LedgerM (m : Type → Type u) := StoreM m (Event × Subscriber) Subscriber Payload Row

/-- Restrict both inbox operations to a source history and subscriber.
The subscriber receiver also checks the destination against the key. -/
@[expose] def receiver (history : String) (subscriber : Subscriber) (inbox : Ledger) :
    Receiver (Event × Subscriber) Subscriber Payload Row :=
  let routed := Subscribers.receiver (fun _ => inbox)
  let accepts := fun row : Row => row.id.1.history == history && row.id.2 == subscriber
  { deliver := fun row => if accepts row then routed.deliver row else pure none
    verify := fun row receipt => if accepts row then routed.verify row receipt else pure false }

/-- Monad-polymorphic version of `BuildDecisions.receiver`. -/
@[expose] def receiverM {m : Type → Type _} [Monad m]
    (history : String) (subscriber : Subscriber) (inbox : LedgerM m) :
    ReceiverM m (Event × Subscriber) Subscriber Payload Row :=
  let routed := Subscribers.receiverM (fun _ => inbox)
  let accepts := fun row : Row => row.id.1.history == history && row.id.2 == subscriber
  { deliver := fun row => if accepts row then routed.deliver row else pure none
    verify := fun row receipt => if accepts row then routed.verify row receipt else pure false }

/-- Viewing `BuildDecisions.receiver` as `ReceiverM IO` agrees definitionally with `receiverM`. -/
theorem receiver_toM (history : String) (subscriber : Subscriber) (inbox : Ledger) :
    (receiver history subscriber inbox).toM = receiverM history subscriber inbox.toM :=
  rfl

/-- Check a specific acknowledgement against the selected receiver,
even after the occurrence has left the sender's pending inventory. -/
@[expose] def retained (outbox : Ledger)
    (recipient : Receiver (Event × Subscriber) Subscriber Payload Row) (row : Row) : IO Bool := do
  let current ← outbox.lookup row.id
  if current = some ⟨row.binding, some row⟩ then recipient.verify row row else pure false

/-- Monad-polymorphic version of `BuildDecisions.retained`. -/
@[expose] def retainedM {m : Type → Type _} [Monad m] (outbox : LedgerM m)
    (recipient : ReceiverM m (Event × Subscriber) Subscriber Payload Row) (row : Row) : m Bool := do
  let current ← outbox.lookup row.id
  if current = some ⟨row.binding, some row⟩ then recipient.verify row row else pure false

/-- `BuildDecisions.retained` agrees definitionally with `retainedM` on `.toM`. -/
theorem retained_eq_retainedM (outbox : Ledger)
    (recipient : Receiver (Event × Subscriber) Subscriber Payload Row) (row : Row) :
    retained outbox recipient row = retainedM outbox.toM recipient.toM row :=
  rfl

end Hydra.Controller.Notifications.BuildDecisions
