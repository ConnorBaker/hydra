module

namespace Hydra.Controller.NamedDelivery

/-- Only the initial probe can request publication. -/
public inductive Phase where
  | probe
  | install
  | observe
  deriving DecidableEq

/-- Responses for one fixed order. A refusal is an explicit answer.
Missing answers belong to the effect, outside this type. -/
public inductive Response (Ack : Type) : Phase → Type where
  | confirmed {p} (ack : Ack) : Response Ack p
  | need : Response Ack .probe
  | refused {p} : Response Ack p

/-- Make one attempt. The caller supplies checked acknowledgements for
one order and uses observation alone once its reference is known. -/
public def perform {m : Type → Type} [Monad m] {Ack : Type}
    (send : (p : Phase) → m (Response Ack p)) (publish : m Unit)
    (observeOnly : Bool) : m (Option Ack) := do
  if observeOnly then
    match ← send .observe with
    | .confirmed ack => return some ack
    | .refused => return none
  else
    match ← send .probe with
    | .confirmed ack => return some ack
    | .refused => return none
    | .need =>
      publish
      match ← send .install with
      | .confirmed ack => return some ack
      | .refused => return none

end Hydra.Controller.NamedDelivery
