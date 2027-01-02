module

public import HydraNotifications.Notifications
import all HydraNotifications.Notifications

/-!
# Notification sweeps at the IO boundary

Use the actual pending read and ordered attempts of a returned sweep.
An empty hint list covers a caller falling back after a listener error.
A blocked listener can prevent a sweep from starting, and a blocked
recipient can prevent its return. Neither case gives a completed trace.
-/

namespace Hydra.Controller.Notifications.Runtime

variable {Id Destination Payload Receipt : Type}

variable [DecidableEq Destination] [DecidableEq Payload]
  (store : Store Id Destination Payload Receipt)
  (receiver : Receiver Id Destination Payload Receipt)

/-- Error-catching single-row attempt tagged with its occurrence identity. -/
@[expose] public def oneWithM {m : Type → Type _} {n : Type → Type _} [Monad m] [Functor n] {ε : Type}
    (catchErr : ∀ {α}, m α → n (Except ε α))
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (row : Occurrence Id Destination Payload) : n (Id × Except ε AttemptResult) :=
  (row.id, ·) <$> catchErr (attempt store receiver row)

private def one (row : Occurrence Id Destination Payload) : BaseIO (Id × Except IO.Error AttemptResult) :=
  oneWithM EIO.toBaseIO store receiver row

section Preservation

variable [DecidableEq Id] [DecidableEq Receipt]

/-- Intervening journal updates in the same logical scope. Adapters must
justify this relation across storage or listener replacement. -/
public inductive Update :
    State Id Destination Payload Receipt → State Id Destination Payload Receipt → Prop where
  /-- Register or retry a binding. -/
  | record (state : State Id Destination Payload Receipt)
      (row : Occurrence Id Destination Payload) : Update state (state.record row.id row.binding).2
  /-- Submit a receipt, possibly conflicting with the retained one. -/
  | acknowledge (state : State Id Destination Payload Receipt)
      (row : Occurrence Id Destination Payload) (r : Receipt) :
      Update state (state.acknowledge row.id row.binding r).2

end Preservation

end Hydra.Controller.Notifications.Runtime
