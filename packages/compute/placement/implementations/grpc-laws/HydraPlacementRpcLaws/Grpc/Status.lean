module

public import HydraPlacementRpcLaws.Grpc.Routes
public import HydraFoundationProof.WP
import all HydraPlacementRpc.Grpc
import all HydraPlacementRpc.RemotePlanner
import all HydraPlacementRpcLaws.Grpc

/-! Recover configured calls and classify unsuccessful Plan status replies.
Configuration renders all failure variants as text. Only a witnessed
status branch can be attributed to the server by this result. -/

namespace Hydra.Scheduler.Grpc.Unary

open Envelope (Limits)
open Upload.Server (Planner)
open _root_.Grpc (Server Status)
open Hydra.Transport.Grpc (AddressResolver)
open Hydra.WP Std.WP
open scoped Hydra.WP

/-- Exact causes of non-OK status after faithful request decoding and
successful client validation. An oversized request precedes dispatch.
An oversized reply follows a successful and validated planner answer. -/
public inductive Refusal (planner : Planner) (limits : Limits) (s : Snapshot)
    (u v : World) : Status → Prop where
  /-- Encoded request exceeded the server's `requestBytes` budget before planning. -/
  | requestTooLarge (large : (encodeRequest s).size > limits.requestBytes) (unchanged : u = v) :
      Refusal planner limits s u v (.resourceExhausted "scheduler request is too large")
  /-- Planner returned an explicit non-OK refusal status. -/
  | rejected (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (status : Status) (denied : planner s u = .ok (.error status) v)
      (bad : (status.code == .ok) = false) : Refusal planner limits s u v status
  /-- Planner returned an error carrying OK, sanitized to `INTERNAL`. -/
  | invalidStatus (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (status : Status) (denied : planner s u = .ok (.error status) v)
      (bad : (status.code == .ok) = true) :
      Refusal planner limits s u v (.internal "planner returned OK as an error")
  /-- Planner returned an advice plan rejected by `Snapshot.validate`. -/
  | invalidPlan (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (p : Snapshot.Plan) (cause : String) (done : planner s u = .ok (.ok p) v)
      (invalid : s.validate p = .error cause) : Refusal planner limits s u v (.internal cause)
  /-- Validated advice exceeded the server's `replyBytes` budget after encoding. -/
  | replyTooLarge (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (p : Snapshot.Plan) (done : planner s u = .ok (.ok p) v)
      (valid : s.validate p = .ok ()) (large : (encodeReply p).size > limits.replyBytes) :
      Refusal planner limits s u v (.resourceExhausted "scheduler reply is too large")

variable {planner : Planner} {serverLimits limits : Limits} {s : Snapshot}
  {u v before after : World} {body : ByteArray} {status : Status}

section
set_option experimental.vcgen true

/-- One registered invocation returning a non-OK status never returns
advice bytes. Only the request codec is needed in this branch. -/
public theorem handler_refused
    (valid : s.validate ⟨s.id, #[]⟩ = .ok ())
    (codec : decodeRequest (encodeRequest s) = .ok s)
    (ran : handlePlan planner serverLimits (encodeRequest s) u = .ok (body, status) v)
    (bad : (status.code == .ok) = false) :
    body = ByteArray.empty ∧ Refusal planner serverLimits s u v status := by
  suffices Triple (handlePlan planner serverLimits (encodeRequest s)) (· = u)
      (fun res w => res.1 = body → res.2 = status → w = v →
        body = ByteArray.empty ∧ Refusal planner serverLimits s u v status)
      (fun _ _ => True) by
    have hwp := this.le_wp u rfl
    rw [Hydra.WP.EIO.wp_apply_eq, ran] at hwp
    exact hwp rfl rfl rfl
  unfold handlePlan
  vcgen <;> subst_vars <;> try simp_all [_root_.Grpc.Status.internal, _root_.Grpc.Status.ok]
  all_goals first
    | exact .requestTooLarge ‹_› rfl
    | exact False.elim (Bool.noConfusion bad)
    | exact .invalidStatus ‹_› _ ‹_› ‹_›
    | exact .rejected ‹_› _ ‹_› ‹_›
    | exact .invalidPlan ‹_› _ _ ‹_› ‹_›
    | exact .replyTooLarge ‹_› _ ‹_›
        (by cases h : s.validate ‹Snapshot.Plan› <;> simp_all)
        (by simpa [reply] using ‹serverLimits.replyBytes < _›)

end

variable {call : ByteArray → IO (Except String _root_.Grpc.CallResult)}
  {server : Server}

/-- The caller must obtain this status code from this exact invocation
of the configured Plan method. No equality of diagnostic strings is assumed. -/
public def StatusPaired (server : Server) (call : ByteArray → IO (Except String _root_.Grpc.CallResult))
    (input : ByteArray) (before after u v : World) : Prop :=
  ∀ reply, call input before = .ok (.ok reply) after → (reply.status.code == .ok) = false →
    ∃ bytes issued, Routes.Ran server "/hydra.scheduler.v1.Scheduler/Plan" #[input] bytes issued u v ∧
      issued.code = reply.status.code

/-- The same inversion covers a listener with upload support and a
listener serving Plan alone. Caller and server can have different limits. -/
public theorem status_refusal
    (registered : server = nativeServer planner serverLimits ∨
      ∃ policy x y, Upload.register (nativeServer planner serverLimits) policy serverLimits planner x =
        .ok server y)
    (failed : Failed limits call s (.status status) before after)
    (paired : StatusPaired server call (encodeRequest s) before after u v)
    (codec : decodeRequest (encodeRequest s) = .ok s) :
    ∃ issued, issued.code = status.code ∧
      Routes.Ran server "/hydra.scheduler.v1.Scheduler/Plan" #[encodeRequest s] ByteArray.empty issued u v ∧
      Refusal planner serverLimits s u v issued := by
  obtain ⟨⟨valid, _⟩, reply, called, bad, rfl⟩ := failed
  obtain ⟨payload, issued, ran, same⟩ := paired reply called bad
  have handled := (Routes.plan_route registered).mp ran
  rw [Transport.Grpc.oneRequest_singleton] at handled
  obtain ⟨rfl, why⟩ := handler_refused valid codec handled (by rw [same]; exact bad)
  exact ⟨issued, same, ran, why⟩

section
set_option experimental.vcgen true

private theorem configured_call {remote : RemotePlanner} {resolve : AddressResolver}
    {advice : Snapshot → IO (Except String Snapshot.Plan)} {result : Except String Snapshot.Plan}
    {x y : World} (opened : configuredPlanner remote resolve x = .ok advice y)
    (returned : advice s before = .ok result after) :
    ∃ endpoint deadline mid outcome,
      plannerEndpoint remote = .ok endpoint ∧ x = y ∧
      (liftM endpoint.deadline : IO Nat) before = .ok deadline mid ∧
      planEndpointBefore endpoint deadline s remote.limits resolve mid = .ok outcome after ∧
      result = outcome.mapError (fun cause => s!"remote planner: {cause.message}") := by
  apply Triple.of_ok opened
  unfold configuredPlanner
  vcgen
  subst advice
  apply Triple.of_ok returned
  vcgen
  simp_all [Hydra.WP.EIO.lift_BaseIO_eq]

end

open Hydra.Protocol in
/-- A successful configured call yields its logical endpoint, deadline calculation
and reply for the checked snapshot. Pairing to the actual planner still needs a
route witness. Validation alone supplies the caller trace. -/
public theorem configured_success {remote : RemotePlanner} {resolve : AddressResolver}
    {advice : Snapshot → IO (Except String Snapshot.Plan)} {p : Snapshot.Plan} {x y : World}
    (opened : configuredPlanner remote resolve x = .ok advice y)
    (returned : advice s before = .ok (.ok p) after) :
    ∃ endpoint deadline mid reply,
      plannerEndpoint remote = .ok endpoint ∧ x = y ∧
      (liftM endpoint.deadline : IO Nat) before = .ok deadline mid ∧
      let call := endpointAttempt endpoint deadline remote.limits resolve
      Accepted remote.limits call s p mid after ∧
      call (encodeRequest s) mid = .ok (.ok reply) after ∧
      (Placement.caller s).MTr .ready [.request s, .response p] (.accepted p) ∧
      ∀ {server planner serverLimits} {messages : Array ByteArray} {status u v},
        (server = nativeServer planner serverLimits ∨
          ∃ policy i j, Upload.register (nativeServer planner serverLimits) policy serverLimits planner i =
            .ok server j) →
        messages[0]? = some (encodeRequest s) →
        Routes.Ran server "/hydra.scheduler.v1.Scheduler/Plan" messages reply.message status u v →
        status.code = .ok → Faithful planner s →
        messages = #[encodeRequest s] ∧ planner s u = .ok (.ok p) v ∧
        Placement.Service.Delivered (fun input answer => planner input u = .ok (.ok answer) v) s p := by
  obtain ⟨endpoint, deadline, mid, outcome, checked, same, clock, called, eq⟩ := configured_call opened returned
  cases outcome <;> cases eq
  have accepted := endpoint_success_iff.mp called
  obtain ⟨reply, received, _⟩ := accepted.2.2
  exact ⟨endpoint, deadline, mid, reply, checked, same, clock, accepted, received,
    accepted.caller_trace, fun registered sent ran good codec => Routes.delivered registered called received sent ran good codec⟩

/-- Recover the actual configured endpoint, fresh deadline and failure
variant before interpreting the rendered diagnostic. The status theorem
applies only when this witness has the status constructor. -/
public theorem configured_failure {remote : RemotePlanner} {resolve : AddressResolver}
    {advice : Snapshot → IO (Except String Snapshot.Plan)} {message : String} {x y : World}
    (opened : configuredPlanner remote resolve x = .ok advice y)
    (failed : advice s before = .ok (.error message) after) :
    ∃ endpoint deadline mid err,
      plannerEndpoint remote = .ok endpoint ∧ x = y ∧
      (liftM endpoint.deadline : IO Nat) before = .ok deadline mid ∧
      planEndpointBefore endpoint deadline s remote.limits resolve mid = .ok (.error err) after ∧
      message = s!"remote planner: {err.message}" ∧
      Failed remote.limits (endpointAttempt endpoint deadline remote.limits resolve) s err mid after := by
  obtain ⟨endpoint, deadline, mid, outcome, checked, same, clock, called, eq⟩ := configured_call opened failed
  cases outcome with
  | ok => cases eq
  | error err => cases eq; exact ⟨endpoint, deadline, mid, err, checked, same, clock, called, rfl, failure called⟩

/-- The configured diagnostic for an oversized request can also come
from a planner refusal after admission. A status cannot replace the
server's request limit when deciding whether the planner was called. -/
public theorem request_collision
    (valid : s.validate ⟨s.id, #[]⟩ = .ok ())
    (codec : decodeRequest (encodeRequest s) = .ok s)
    (small : (encodeRequest s).size > serverLimits.requestBytes)
    (large : (encodeRequest s).size ≤ limits.requestBytes) :
    let denial := Status.resourceExhausted "scheduler request is too large"
    let reply := (ByteArray.empty, denial)
    handlePlan planner serverLimits (encodeRequest s) = pure reply ∧
    handlePlan (fun _ => pure (.error denial)) limits (encodeRequest s) = pure reply := by
  intro denial reply
  constructor
  · simp only [handlePlan, small, ite_true]; rfl
  · simp [handlePlan, Nat.not_lt.mpr large, codec, valid, pure_bind, denial, Status.resourceExhausted, reply]
    intro h; cases h

end Hydra.Scheduler.Grpc.Unary
