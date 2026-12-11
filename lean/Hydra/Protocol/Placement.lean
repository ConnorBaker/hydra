module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Hydra.Scheduler.Snapshot

/-! The caller's observations of one advisory placement exchange. The full
input snapshot indexes the session. Plan acceptance uses the same validator
as the placement interface. Reservation and dispatch have their own authority. -/

namespace Hydra.Protocol.Placement

open Cslib
open Hydra.Scheduler (Snapshot)

/-- The caller's observations that terminate a placement call unsuccessfully. -/
public inductive Failure where
  /-- Local checks declined the request before sending it. -/
  | invalidRequest
  /-- The logical call returned an unsuccessful status. -/
  | rejected
  /-- A response could not be accepted for the original snapshot. -/
  | invalidReply

/-- The caller phases of one call, indexed by its complete input snapshot. -/
public inductive Phase (snapshot : Snapshot) where
  /-- The caller has a snapshot ready to submit. -/
  | ready
  /-- The caller has attempted to send the snapshot and awaits a reply. -/
  | awaiting
  /-- The caller received no usable response because transport failed. -/
  | cut
  /-- The caller observed a local or peer rejection. -/
  | failed (cause : Failure)
  /-- The caller accepted the returned candidate plan. -/
  | accepted (plan : Snapshot.Plan)

/-- The legal caller moves for this particular snapshot. -/
public inductive Message (snapshot : Snapshot) : Phase snapshot → Phase snapshot → Type where
  /-- Attempt to submit the snapshot. -/
  | request : Message snapshot .ready .awaiting
  /-- Decline an invalid request before sending it. -/
  | invalidRequest : Message snapshot .ready (.failed .invalidRequest)
  /-- Observe a transport failure after attempting the call. -/
  | transportCut : Message snapshot .awaiting .cut
  /-- Observe the logical call's unsuccessful status. -/
  | refused : Message snapshot .awaiting (.failed .rejected)
  /-- Decline a response that cannot be interpreted as an accepted plan. -/
  | invalidReply : Message snapshot .awaiting (.failed .invalidReply)
  /-- Accept a reply that passes exact validation for the retained snapshot. -/
  | accept (plan : Snapshot.Plan) (valid : snapshot.validate plan = .ok ()) :
      Message snapshot .awaiting (.accepted plan)

/-- The visible events of the caller's exchange. -/
public inductive Event where
  /-- The attempted submission of this exact snapshot. -/
  | request (snapshot : Snapshot)
  /-- The plan accepted by the caller. -/
  | response (plan : Snapshot.Plan)
  /-- The call ended with the observed rejection. -/
  | failed (cause : Failure)
  /-- No reply was observed after a transport error. -/
  | cut

variable {snapshot : Snapshot}

private def Message.event {before after : Phase snapshot} : Message snapshot before after → Event
  | .request => .request snapshot
  | .invalidRequest => .failed .invalidRequest
  | .transportCut => .cut
  | .refused => .failed .rejected
  | .invalidReply => .failed .invalidReply
  | .accept plan _ => .response plan

/-- CSLib's labeled transition system for the placement caller. -/
public def caller (snapshot : Snapshot) : LTS (Phase snapshot) Event :=
  ⟨fun before observed after => ∃ message : Message snapshot before after, message.event = observed⟩

private theorem step_source_open {before after : Phase snapshot} {event : Event}
    (step : (caller snapshot).Tr before event after) : before = .ready ∨ before = .awaiting := by
  obtain ⟨message, _⟩ := step
  cases message <;> simp

/-- An accepted finite trace submitted exactly this snapshot and accepted a
reply validated against it. Rejections and a cut cannot be followed by a reply
within the same call. -/
public theorem accepted_trace {plan : Snapshot.Plan} {events : List Event}
    (trace : (caller snapshot).MTr .ready events (.accepted plan)) :
    events = [.request snapshot, .response plan] ∧ snapshot.validate plan = .ok () := by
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

/-- Any valid plan admits the two-event exchange with its original snapshot. -/
public theorem response_trace {plan : Snapshot.Plan} (valid : snapshot.validate plan = .ok ()) :
    (caller snapshot).MTr .ready [.request snapshot, .response plan] (.accepted plan) :=
  .stepL ⟨.request, rfl⟩ (.stepL ⟨.accept plan valid, rfl⟩ .refl)

/-- The reference planner's successful result supplies a legal exchange. -/
public theorem plan_trace {plan : Snapshot.Plan} (success : snapshot.plan = .ok plan) :
    (caller snapshot).MTr .ready [.request snapshot, .response plan] (.accepted plan) :=
  response_trace (snapshot.plan_valid plan success)

end Hydra.Protocol.Placement
