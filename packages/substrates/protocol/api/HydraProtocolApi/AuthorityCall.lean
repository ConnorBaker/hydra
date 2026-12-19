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

/-- Role-local messages refer to one retained operation throughout. -/
public inductive Message (request : Request) (observed : Reply → Prop) :
    Phase Reply → Phase Reply → Type where
  /-- Submit the retained request for the first time. -/
  | request : Message request observed .ready .awaiting
  /-- Submit the same request when the effect of the prior call is unknown. -/
  | retry : Message request observed .uncertain .awaiting
  /-- Observe a lost connection without receiving a response. -/
  | transportCut : Message request observed .awaiting .uncertain
  /-- Hear the exact reply associated with this request. -/
  | response (reply : Reply) (heard : observed reply) : Message request observed .awaiting (.answered reply)

/-- The caller's visible submission, cut, and response labels. -/
public inductive Event (Request Reply : Type) where
  /-- A submission identifies the exact request, including any proposed effects. -/
  | call (request : Request)
  /-- A cut leaves the effect of this submission unknown to the caller. -/
  | cut (request : Request)
  /-- A delivered response is correlated with the request. -/
  | response (request : Request) (reply : Reply)


end Hydra.Protocol.AuthorityCall
