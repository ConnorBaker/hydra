module

public import HydraNotifications.Notifications.Runtime

/-! Delivery into an independently owned recipient inbox. A receipt
identifies the deposited occurrence. The authority for acceptance is a
matching read at the recipient. Its later use of the message is separate.

The caller selects the recipient's store, distinct from the sender's, and
scopes identifiers across all senders sharing that inbox. Replacement
must preserve this history. The receipt alone cannot establish any of
these premises. -/

namespace Hydra.Controller.Notifications.Inbox

variable {Id Destination Payload Evidence : Type}

local notation "Row" => Occurrence Id Destination Payload

local notation "DestinationStore" => Store Id Destination Payload Evidence

variable [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload]

/-- Deposit a message, or recover the evidence of an earlier deposit.
Check the exact occurrence against a fresh read even on replay. -/
@[expose] public def receiver (inbox : DestinationStore) : Receiver Id Destination Payload Row where
  deliver row := do
    match ← inbox.record row with
    | .recorded | .replayed => return some row
    | .conflict | .unknown => return none
  verify row receipt := do
    if row ≠ receipt then return false
    let some entry ← inbox.lookup row.id | return false
    return decide (entry.binding = row.binding)

/-- Monad-polymorphic version of `Inbox.receiver`. -/
@[expose] public def receiverM {m : Type → Type _} [Monad m]
    (inbox : StoreM m Id Destination Payload Evidence) :
    ReceiverM m Id Destination Payload Row where
  deliver row := do
    match ← inbox.record row with
    | .recorded | .replayed => return some row
    | .conflict | .unknown => return none
  verify row receipt := do
    if row ≠ receipt then return false
    let some entry ← inbox.lookup row.id | return false
    return decide (entry.binding = row.binding)

/-- Viewing `Inbox.receiver` as `ReceiverM IO` agrees definitionally with `receiverM`. -/
public theorem receiver_toM (inbox : DestinationStore) :
    (receiver inbox).toM = receiverM inbox.toM :=
  rfl

end Hydra.Controller.Notifications.Inbox
