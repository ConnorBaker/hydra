module

public import HydraNotifications.Notifications.Subscribers

/-! A build decision identifies an occurrence in a source history. Each
subscriber generation has an independent admission and receipt. -/

namespace Hydra.Controller.Notifications.BuildDecisions

public structure Subscriber where
  name : String
  generation : Nat
  deriving DecidableEq

public structure Event where
  history : String
  project : String
  jobset : String
  invocation : Nat
  attempt : Nat
  request : Nat
  generation : Nat
  kind : String := "build-decision"
  deriving DecidableEq

public structure Payload where
  job : List String
  output : String
  decision : String
  deriving DecidableEq

public abbrev Row := Occurrence (Event × Subscriber) Subscriber Payload
public abbrev Ledger := Store (Event × Subscriber) Subscriber Payload Row

/-- Restrict both inbox operations to a source history and subscriber.
The subscriber receiver also checks the destination against the key. -/
public def receiver (history : String) (subscriber : Subscriber) (inbox : Ledger) :
    Receiver (Event × Subscriber) Subscriber Payload Row :=
  let routed := Subscribers.receiver (fun _ => inbox)
  let accepts := fun row : Row => row.id.1.history == history && row.id.2 == subscriber
  { deliver := fun row => if accepts row then routed.deliver row else pure none
    verify := fun row receipt => if accepts row then routed.verify row receipt else pure false }

end Hydra.Controller.Notifications.BuildDecisions
