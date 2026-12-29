module

public import HydraSessions.Transcript

/-! Literal two-party communications. Projection determines all synchronous
prefixes for two projections of the same message list. Receivers do not
compare values. Application rules determine which lists are legal. -/

open Hydra.Sessions

namespace Hydra.Protocol.Dialogue

/-- The two participants of a dialogue. -/
public inductive Role where
  /-- The initiating caller role. -/
  | client
  /-- The responding service role. -/
  | service
  deriving DecidableEq

/-- The other participant receives the value. -/
@[expose] public def Role.other : Role → Role
  | .client => .service
  | .service => .client

/-- Transcript specification for literal two-party dialogues mediated by `.client`. -/
@[expose] public def spec {Val : Type} (sender : Val → Role) : Transcript.Spec Role Val where
  roles v := (sender v, (sender v).other)
  distinct v := by cases sender v <;> decide
  hub := .client
  viaHub v := by cases sender v <;> decide

/-- Each value has a fixed sender and is received by the other participant. -/
@[expose] public def exchange {Val : Type} (sender : Val → Role) (messages : List Val) :=
  (spec sender).exchange messages

end Hydra.Protocol.Dialogue
