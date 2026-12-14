module

public import Cslib.Foundations.Semantics.LTS.Basic

/-! One caller's request and reply. The request stays fixed through
the call. The acceptance relation can depend on the entire request.
A transport cut ends this trace without deciding what the peer did. -/

namespace Hydra.Protocol.RequestReply

open Cslib

/-- The caller's observations that terminate a call unsuccessfully. -/
public inductive Failure where
  /-- Local checks declined the request before sending it. -/
  | invalidRequest
  /-- The logical call returned an unsuccessful status. -/
  | rejected
  /-- A response could not be accepted for the original request. -/
  | invalidReply

/-- The caller phases of one call. -/
public inductive Phase (Reply : Type*) where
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
public inductive Message {Reply : Type*} (accepts : Reply → Prop) :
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
public inductive Event (Request Reply : Type*) where
  /-- The attempted submission of the exact request. -/
  | request (request : Request)
  /-- The reply accepted by the caller. -/
  | response (reply : Reply)
  /-- The call ended with the observed rejection. -/
  | failed (cause : Failure)
  /-- No reply was observed after a transport error. -/
  | cut

variable {Request Reply : Type*}

private def Message.event (request : Request) {accepts : Reply → Prop}
    {before after : Phase Reply} : Message accepts before after → Event Request Reply
  | .request => .request request
  | .invalidRequest => .failed .invalidRequest
  | .transportCut => .cut
  | .refused => .failed .rejected
  | .invalidReply => .failed .invalidReply
  | .accept reply _ => .response reply

/-- CSLib's labeled transition system for one call. -/
public def caller (request : Request) (accepts : Request → Reply → Prop) :
    LTS (Phase Reply) (Event Request Reply) :=
  ⟨fun before observed after =>
    ∃ message : Message (accepts request) before after, message.event request = observed⟩

variable {request : Request} {accepts : Request → Reply → Prop}

private theorem step_source_open {before after : Phase Reply} {event : Event Request Reply}
    (step : (caller request accepts).Tr before event after) : before = .ready ∨ before = .awaiting := by
  obtain ⟨message, _⟩ := step
  cases message <;> simp

/-- An accepted finite trace submitted the retained request and accepted a
reply satisfying its relation. Rejections and a cut cannot be followed by a reply
within the same call. -/
public theorem accepted_trace {reply : Reply} {events : List (Event Request Reply)}
    (trace : (caller request accepts).MTr .ready events (.accepted reply)) :
    events = [.request request, .response reply] ∧ accepts request reply := by
  cases trace with
  | stepL first rest =>
    obtain ⟨send, rfl⟩ := first
    cases send with
    | invalidRequest =>
      cases rest with
      | stepL invalid _ => simpa using step_source_open invalid
    | request =>
      cases rest with
      | stepL received tail =>
        obtain ⟨receive, rfl⟩ := received
        cases receive with
        | transportCut =>
          cases tail with
          | stepL invalid _ => simpa using step_source_open invalid
        | refused =>
          cases tail with
          | stepL invalid _ => simpa using step_source_open invalid
        | invalidReply =>
          cases tail with
          | stepL invalid _ => simpa using step_source_open invalid
        | accept answer valid =>
          cases tail with
          | refl => exact ⟨rfl, valid⟩
          | stepL invalid _ => simpa using step_source_open invalid

/-- Submitting the retained request starts a possibly incomplete exchange. -/
public theorem request_step :
    (caller request accepts).Tr .ready (.request request) .awaiting :=
  ⟨.request, rfl⟩

/-- Accept a permitted reply at the current pending request. -/
public theorem response_step {reply : Reply} (valid : accepts request reply) :
    (caller request accepts).Tr .awaiting (.response reply) (.accepted reply) :=
  ⟨.accept reply valid, rfl⟩

/-- Any permitted reply admits the two-event exchange with the original request. -/
public theorem response_trace {reply : Reply} (valid : accepts request reply) :
    (caller request accepts).MTr .ready [.request request, .response reply] (.accepted reply) :=
  .stepL request_step (.stepL (response_step valid) .refl)

end Hydra.Protocol.RequestReply
