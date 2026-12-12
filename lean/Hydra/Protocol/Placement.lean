module

public import Hydra.Protocol.RequestReply
public import Hydra.Scheduler.Snapshot

/-! Interpret the advisory placement exchange for the scheduler's finite
snapshot adapter. A caller accepts the reply through the snapshot validator. -/

namespace Hydra.Protocol.Placement

open Cslib
open Hydra.Scheduler (Snapshot)

/-- The unsuccessful outcomes of a snapshot placement call. -/
public abbrev Failure := RequestReply.Failure

/-- Caller phases for one snapshot. -/
public abbrev Phase (_snapshot : Snapshot) := RequestReply.Phase Snapshot.Plan

/-- The snapshot instance requires exact validation of every accepted reply. -/
public abbrev Message (snapshot : Snapshot) :=
  RequestReply.Message (fun plan => snapshot.validate plan = .ok ())

/-- Caller events for the finite snapshot representation. -/
public abbrev Event := RequestReply.Event Snapshot Snapshot.Plan

/-- The advisory exchange with the supplied snapshot and its validator. -/
public abbrev caller (snapshot : Snapshot) : LTS (Phase snapshot) Event :=
  RequestReply.caller snapshot (fun request plan => request.validate plan = .ok ())

variable {snapshot : Snapshot}

/-- Every accepted trace submits the original snapshot and accepts a reply
that passed the snapshot validator. -/
public theorem accepted_trace {plan : Snapshot.Plan} {events : List Event}
    (trace : (caller snapshot).MTr .ready events (.accepted plan)) :
    events = [.request snapshot, .response plan] ∧ snapshot.validate plan = .ok () :=
  RequestReply.accepted_trace trace

/-- The plan accepted by this exchange satisfies the interpreted placement
contract for the exact snapshot that was sent. -/
public theorem accepted_in_model {plan : Snapshot.Plan} {events : List Event}
    (trace : (caller snapshot).MTr .ready events (.accepted plan)) :
    events = [.request snapshot, .response plan] ∧ snapshot.Valid plan := by
  obtain ⟨submitted, checked⟩ := accepted_trace trace
  exact ⟨submitted, (snapshot.validate_iff plan).mp checked⟩

/-- Any valid plan admits the two-event exchange with its original snapshot. -/
public theorem response_trace {plan : Snapshot.Plan} (valid : snapshot.validate plan = .ok ()) :
    (caller snapshot).MTr .ready [.request snapshot, .response plan] (.accepted plan) :=
  RequestReply.response_trace valid

/-- The reference planner's successful result supplies a legal exchange. -/
public theorem plan_trace {plan : Snapshot.Plan} (success : snapshot.plan = .ok plan) :
    (caller snapshot).MTr .ready [.request snapshot, .response plan] (.accepted plan) :=
  response_trace (snapshot.plan_valid plan success)

end Hydra.Protocol.Placement
