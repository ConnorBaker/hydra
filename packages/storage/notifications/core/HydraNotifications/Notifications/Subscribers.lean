module

public import HydraNotifications.Notifications.Inbox
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Inbox

/-! One sender journal can serve subscribers with distinct inboxes.
An event identifies one publication within the sender's namespace.
The caller supplies the intended subscriptions and a stable logical
inbox for each. Recording all subscriptions atomically, running sweeps
and preserving the respective histories are deployment obligations. -/

namespace Hydra.Controller.Notifications.Subscribers

variable {Event Subscriber Payload Evidence : Type}
local notation "Row" => Occurrence (Event × Subscriber) Subscriber Payload
local notation "InboxStore" => Store (Event × Subscriber) Subscriber Payload Evidence

/-- Each subscriber has its own acknowledgement slot for the event. -/
public def occurrence (event : Event) (subscriber : Subscriber) (payload : Payload) : Row :=
  ⟨(event, subscriber), subscriber, payload⟩

variable [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]

/-- Select an inbox by the immutable key. An inconsistent destination
cannot cause a deposit or verify an acknowledgement. -/
@[expose] public def receiver (route : Subscriber → InboxStore) :
    Receiver (Event × Subscriber) Subscriber Payload Row where
  deliver row :=
    if row.id.2 = row.binding.destination then (Inbox.receiver (route row.id.2)).deliver row
    else pure none
  verify row receipt :=
    if row.id.2 = row.binding.destination then (Inbox.receiver (route row.id.2)).verify row receipt
    else pure false

/-- Monad-polymorphic version of `Subscribers.receiver`. -/
@[expose] public def receiverM {m : Type → Type _} [Monad m]
    (route : Subscriber → StoreM m (Event × Subscriber) Subscriber Payload Evidence) :
    ReceiverM m (Event × Subscriber) Subscriber Payload Row where
  deliver row :=
    if row.id.2 = row.binding.destination then (Inbox.receiverM (route row.id.2)).deliver row
    else pure none
  verify row receipt :=
    if row.id.2 = row.binding.destination then (Inbox.receiverM (route row.id.2)).verify row receipt
    else pure false

/-- Viewing `Subscribers.receiver` as `ReceiverM IO` agrees definitionally with `receiverM`. -/
public theorem receiver_toM (route : Subscriber → InboxStore) :
    (receiver route).toM = receiverM (fun s => (route s).toM) :=
  rfl

end Hydra.Controller.Notifications.Subscribers
