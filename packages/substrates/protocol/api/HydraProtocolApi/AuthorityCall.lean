module

/-! Pure authority call phase, support predicate, and event types. -/

namespace Hydra.Protocol.AuthorityCall

/-- The caller's view of one exact operation. -/
public inductive Phase (Reply : Type) where
  /-- The caller can submit the retained operation. -/
  | ready
  /-- The caller has submitted the operation and awaits a reply. -/
  | awaiting
  /-- The connection cut without an authoritative observation. -/
  | uncertain
  /-- The caller has received the authority's response. -/
  | answered (reply : Reply)

/-- A reply supported by an execution of the exact authority operation. -/
public abbrev Supports (perform : Authority → Request → Reply × Authority)
    (request : Request) (reply : Reply) : Prop :=
  ∃ before after, perform before request = (reply, after)

/-- One retry policy. `none` denotes a transport cut; `some` retains the
actual observation, including an explicit refusal or unavailable reply. -/
public inductive Message (observed : Reply → Prop) (retryable : Option Reply → Bool) :
    Phase Reply → Phase Reply → Type where
  | request : Message observed retryable .ready .awaiting
  | retry (allowed : retryable none) : Message observed retryable .uncertain .awaiting
  | retryReply (reply : Reply) (allowed : retryable (some reply)) :
      Message observed retryable (.answered reply) .awaiting
  | transportCut : Message observed retryable .awaiting .uncertain
  | response (reply : Reply) (heard : observed reply) :
      Message observed retryable .awaiting (.answered reply)

/-- Every label names the retained request. The response type can depend on it. -/
public inductive Event (Request : Type) (Reply : Request → Type) where
  | call (request : Request)
  | cut (request : Request)
  | response (request : Request) (reply : Reply request)

/-- The exact operation named by a visible label. -/
@[expose] public def Event.request {Request : Type} {Reply : Request → Type} : Event Request Reply → Request
  | .call q | .cut q | .response q _ => q

end Hydra.Protocol.AuthorityCall
