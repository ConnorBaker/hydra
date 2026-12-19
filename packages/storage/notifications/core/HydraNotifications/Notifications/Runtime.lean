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

section Preservation

variable [DecidableEq Id] [DecidableEq Receipt]

/-- Intervening journal updates in the same logical scope. Adapters must
justify this relation across storage or listener replacement. -/
public inductive Update : Ledger → Ledger → Prop where
  /-- Register or retry a binding. -/
  | record (state : Ledger) (row : Row) : Update state (state.record row).2
  /-- Submit a receipt, possibly conflicting with the retained one. -/
  | acknowledge (state : Ledger) (row : Row) (r : Receipt) : Update state (state.acknowledge row r).2

end Preservation

end Hydra.Controller.Notifications.Runtime
