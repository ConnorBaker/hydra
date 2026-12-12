module

public import Cslib.Foundations.Semantics.LTS.Basic

/-! A caller's advisory placement exchange. Each call retains its request
and a relation that determines which answers it can accept. -/

namespace Hydra.Protocol.Placement.Exchange

open Cslib

/-- The caller's observations that terminate a placement call unsuccessfully. -/
public inductive Failure where
  /-- Local checks declined the request before sending it. -/
  | invalidRequest
  /-- The logical call returned an unsuccessful status. -/
  | rejected
  /-- A response could not be accepted for the original request. -/
  | invalidReply

/-- The caller phases of one advisory call. -/
public inductive Phase (Proposal : Type*) where
  /-- The caller has a request ready to submit. -/
  | ready
  /-- The caller has attempted to send the request and awaits a reply. -/
  | awaiting
  /-- The caller received no usable response because transport failed. -/
  | cut
  /-- The caller observed a local or peer rejection. -/
  | failed (cause : Failure)
  /-- The caller accepted the returned candidate plan. -/
  | accepted (plan : Proposal)

/-- A reply is accepted only when permitted by this call's request relation. -/
public inductive Message {Proposal : Type*} (accepts : Proposal → Prop) :
    Phase Proposal → Phase Proposal → Type _ where
  /-- Attempt to submit the retained request. -/
  | request : Message accepts .ready .awaiting
  /-- Decline an invalid request before sending it. -/
  | invalidRequest : Message accepts .ready (.failed .invalidRequest)
  /-- Observe a transport failure after attempting the call. -/
  | transportCut : Message accepts .awaiting .cut
  /-- Observe the logical call's unsuccessful status. -/
  | refused : Message accepts .awaiting (.failed .rejected)
  /-- Decline a response that cannot be interpreted as an accepted plan. -/
  | invalidReply : Message accepts .awaiting (.failed .invalidReply)
  /-- Accept a reply satisfying the relation for the retained request. -/
  | accept (plan : Proposal) (valid : accepts plan) :
      Message accepts .awaiting (.accepted plan)

/-- The visible events of the caller's exchange. -/
public inductive Event (Request Proposal : Type*) where
  /-- The attempted submission of the exact request. -/
  | request (request : Request)
  /-- The plan accepted by the caller. -/
  | response (plan : Proposal)
  /-- The call ended with the observed rejection. -/
  | failed (cause : Failure)
  /-- No reply was observed after a transport error. -/
  | cut

variable {Request Proposal : Type*}

private def Message.event (request : Request) {accepts : Proposal → Prop}
    {before after : Phase Proposal} : Message accepts before after → Event Request Proposal
  | .request => .request request
  | .invalidRequest => .failed .invalidRequest
  | .transportCut => .cut
  | .refused => .failed .rejected
  | .invalidReply => .failed .invalidReply
  | .accept plan _ => .response plan

/-- CSLib's labeled transition system for the placement caller. -/
public def caller (request : Request) (accepts : Request → Proposal → Prop) :
    LTS (Phase Proposal) (Event Request Proposal) :=
  ⟨fun before observed after =>
    ∃ message : Message (accepts request) before after, message.event request = observed⟩

variable {request : Request} {accepts : Request → Proposal → Prop}

private theorem step_source_open {before after : Phase Proposal} {event : Event Request Proposal}
    (step : (caller request accepts).Tr before event after) : before = .ready ∨ before = .awaiting := by
  obtain ⟨message, _⟩ := step
  cases message <;> simp

/-- An accepted finite trace submitted the retained request and accepted a
reply satisfying its relation. Rejections and a cut cannot be followed by a reply
within the same call. -/
public theorem accepted_trace {plan : Proposal} {events : List (Event Request Proposal)}
    (trace : (caller request accepts).MTr .ready events (.accepted plan)) :
    events = [.request request, .response plan] ∧ accepts request plan := by
  cases trace with
  | stepL first rest =>
    obtain ⟨send, rfl⟩ := first
    cases send with
    | invalidRequest =>
      cases rest with
      | stepL invalid _ => simpa using step_source_open invalid
    | request =>
      cases rest with
      | stepL reply tail =>
        obtain ⟨receive, rfl⟩ := reply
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

/-- Any permitted reply admits the two-event exchange with the original request. -/
public theorem response_trace {plan : Proposal} (valid : accepts request plan) :
    (caller request accepts).MTr .ready [.request request, .response plan] (.accepted plan) :=
  .stepL ⟨.request, rfl⟩ (.stepL ⟨.accept plan valid, rfl⟩ .refl)

end Hydra.Protocol.Placement.Exchange
