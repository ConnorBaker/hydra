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

local notation "Row" => Occurrence Id Destination Payload

local notation "Result" => Except IO.Error AttemptResult

local notation "Results" => List (Id × Result)

local notation "Ledger" => State Id Destination Payload Receipt

variable [DecidableEq Destination] [DecidableEq Payload]
  (store : Store Id Destination Payload Receipt)
  (receiver : Receiver Id Destination Payload Receipt)

private def one (row : Row) : BaseIO (Id × Result) :=
  (row.id, ·) <$> (attempt store receiver row).toBaseIO

/-- Monad-polymorphic single-row attempt tagged with its occurrence identity. -/
@[expose] public def oneM {m : Type → Type _} [Monad m]
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (row : Row) : m (Id × AttemptResult) :=
  (row.id, ·) <$> attemptM store receiver row

/-- Error-catching single-row attempt tagged with its occurrence identity. -/
@[expose] public def oneWithM {m : Type → Type _} {n : Type → Type _} [Monad m] [Functor n] {ε : Type}
    (catchErr : ∀ {α}, m α → n (Except ε α))
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (row : Row) : n (Id × Except ε AttemptResult) :=
  (row.id, ·) <$> catchErr (attemptM store receiver row)

private theorem one_eq_oneWithM (row : Row) :
    one store receiver row = oneWithM EIO.toBaseIO store receiver row :=
  rfl

section Preservation

variable [DecidableEq Id] [DecidableEq Receipt]

/-- Intervening journal updates in the same logical scope. Adapters must
justify this relation across storage or listener replacement. -/
public inductive Update : Ledger → Ledger → Prop where
  /-- Register or retry a binding. -/
  | record (state : Ledger) (row : Row) : Update state (state.record row.id row.binding).2
  /-- Submit a receipt, possibly conflicting with the retained one. -/
  | acknowledge (state : Ledger) (row : Row) (r : Receipt) :
      Update state (state.acknowledge row.id row.binding r).2

end Preservation

end Hydra.Controller.Notifications.Runtime
