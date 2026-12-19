module

/-! Pure caller request/reply types without CSLib transition systems. -/

namespace Hydra.Protocol.RequestReply

/-- The caller's observations that terminate a call unsuccessfully. -/
public inductive Failure where
  /-- Local checks declined the request before sending it. -/
  | invalidRequest
  /-- The logical call returned an unsuccessful status. -/
  | rejected
  /-- A response could not be accepted for the original request. -/
  | invalidReply

/-- The caller phases of one call. -/
public inductive Phase (Reply : Type _) where
  /-- The caller has a request ready to submit. -/
  | ready
  /-- The caller has attempted to send the request and awaits a reply. -/
  | awaiting
  /-- The caller received no usable response because transport failed. -/
  | cut
  /-- The caller observed a local or peer rejection. -/
  | failed (cause : Failure)
  /-- The caller accepted the returned reply. -/
  | accepted (reply : Reply)

/-- A reply is accepted only when permitted by this call's request relation. -/
public inductive Message {Reply : Type _} (accepts : Reply → Prop) :
    Phase Reply → Phase Reply → Type _ where
  /-- Attempt to submit the retained request. -/
  | request : Message accepts .ready .awaiting
  /-- Decline an invalid request before sending it. -/
  | invalidRequest : Message accepts .ready (.failed .invalidRequest)
  /-- Observe a transport failure after attempting the call. -/
  | transportCut : Message accepts .awaiting .cut
  /-- Observe the logical call's unsuccessful status. -/
  | refused : Message accepts .awaiting (.failed .rejected)
  /-- Decline a response that cannot be accepted for this request. -/
  | invalidReply : Message accepts .awaiting (.failed .invalidReply)
  /-- Accept a reply satisfying the relation for the retained request. -/
  | accept (reply : Reply) (valid : accepts reply) :
      Message accepts .awaiting (.accepted reply)

/-- The visible events of the caller's exchange. -/
public inductive Event (Request Reply : Type _) where
  /-- The attempted submission of the exact request. -/
  | request (request : Request)
  /-- The reply accepted by the caller. -/
  | response (reply : Reply)
  /-- The call ended with the observed rejection. -/
  | failed (cause : Failure)
  /-- No reply was observed after a transport error. -/
  | cut

variable {Request Reply : Type _}

end Hydra.Protocol.RequestReply
