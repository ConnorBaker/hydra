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
@[expose] def receiver {m : Type → Type _} [Monad m]
    (history : String) (subscriber : Subscriber) (inbox : LedgerM m) :
    ReceiverM m (Event × Subscriber) Subscriber Payload Row :=
  let routed := Subscribers.receiver (fun _ => inbox)
  let accepts := fun row : Row => row.id.1.history == history && row.id.2 == subscriber
  { deliver := fun row => if accepts row then routed.deliver row else pure none
    verify := fun row receipt => if accepts row then routed.verify row receipt else pure false }

/-- Check a specific acknowledgement against the selected receiver,
even after the occurrence has left the sender's pending inventory. -/
@[expose] def retained {m : Type → Type _} [Monad m] (outbox : LedgerM m)
    (recipient : ReceiverM m (Event × Subscriber) Subscriber Payload Row) (row : Row) : m Bool := do
  let current ← outbox.lookup row.id
  if current = some ⟨row.binding, some row⟩ then recipient.verify row row else pure false

end Hydra.Controller.Notifications.BuildDecisions
