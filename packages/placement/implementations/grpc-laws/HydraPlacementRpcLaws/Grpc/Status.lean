import HydraPlacementRpcLaws.Grpc.Routes

/-! Classify unsuccessful Plan status replies at a matched invocation.
Configuration renders all failure variants as text. Only a witnessed
status branch can be attributed to the server by this result. -/

namespace Hydra.Scheduler.Grpc.Unary

open Envelope (Limits)
open Upload.Server (Planner)
open _root_.Grpc (Server Status)
open private encodeReply in handlePlan

local notation "World" => ST.Internal.Void IO.RealWorld

/-- Exact causes of non-OK status after faithful request decoding and
successful client validation. An oversized request precedes dispatch.
An oversized reply follows a successful and validated planner answer. -/
inductive Refusal (planner : Planner) (limits : Limits) (s : Snapshot)
    (u v : World) : Status → Prop where
  | requestTooLarge (large : (encodeRequest s).size > limits.requestBytes) (unchanged : u = v) :
      Refusal planner limits s u v (.resourceExhausted "scheduler request is too large")
  | rejected (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (status : Status) (denied : planner s u = .ok (.error status) v)
      (bad : (status.code == .ok) = false) : Refusal planner limits s u v status
  | invalidStatus (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (status : Status) (denied : planner s u = .ok (.error status) v)
      (bad : (status.code == .ok) = true) :
      Refusal planner limits s u v (.internal "planner returned OK as an error")
  | invalidPlan (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (p : Snapshot.Plan) (cause : String) (done : planner s u = .ok (.ok p) v)
      (invalid : s.validate p = .error cause) : Refusal planner limits s u v (.internal cause)
  | replyTooLarge (fits : (encodeRequest s).size ≤ limits.requestBytes)
      (p : Snapshot.Plan) (done : planner s u = .ok (.ok p) v)
      (valid : s.validate p = .ok ()) (large : (encodeReply p).size > limits.replyBytes) :
      Refusal planner limits s u v (.resourceExhausted "scheduler reply is too large")

variable {planner : Planner} {serverLimits limits : Limits} {s : Snapshot}
  {u v before after : World} {body : ByteArray} {status : Status}

/-- One registered invocation returning a non-OK status never returns
advice bytes. Only the request codec is needed in this branch. -/
theorem handler_refused
    (valid : s.validate ⟨s.id, #[]⟩ = .ok ())
    (codec : decodeRequest (encodeRequest s) = .ok s)
    (ran : handlePlan planner serverLimits (encodeRequest s) u = .ok (body, status) v)
    (bad : (status.code == .ok) = false) :
    body = ByteArray.empty ∧ Refusal planner serverLimits s u v status := by
  unfold handlePlan at ran
  split at ran
  · next large => cases ran; exact ⟨rfl, .requestTooLarge large rfl⟩
  rename_i size
  have fits := Nat.le_of_not_gt size
  simp only [codec, valid] at ran
  obtain ⟨result, w, planned, rest⟩ := EST.bind_ok.mp ran
  cases result with
  | error denied =>
    dsimp only at rest
    split at rest
    · next ok => cases rest; exact ⟨rfl, .invalidStatus fits denied planned ok⟩
    · cases rest; exact ⟨rfl, .rejected fits _ planned bad⟩
  | ok plan =>
    dsimp only at rest
    cases checked : s.validate plan with
    | error cause =>
      rw [checked] at rest
      cases rest
      exact ⟨rfl, .invalidPlan fits plan cause planned checked⟩
    | ok checkedUnit =>
      cases checkedUnit
      simp only [checked] at rest
      split at rest
      · next large => cases rest; exact ⟨rfl, .replyTooLarge fits plan planned checked large⟩
      · cases rest; cases bad

variable {call : ByteArray → IO (Except String _root_.Grpc.CallResult)}
  {server : Server}

/-- The caller must obtain this status code from this exact invocation
of the configured Plan method. No equality of diagnostic strings is assumed. -/
def StatusPaired (server : Server) (call : ByteArray → IO (Except String _root_.Grpc.CallResult))
    (input : ByteArray) (before after u v : World) : Prop :=
  ∀ reply, call input before = .ok (.ok reply) after → (reply.status.code == .ok) = false →
    ∃ bytes issued, Routes.Ran server "/hydra.scheduler.v1.Scheduler/Plan" #[input] bytes issued u v ∧
      issued.code = reply.status.code

/-- The same inversion covers a listener with upload support and a
listener serving Plan alone. Caller and server can have different limits. -/
theorem status_refusal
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

/-- Recover the actual configured endpoint, fresh deadline and failure
variant before interpreting the rendered diagnostic. The status theorem
applies only when this witness has the status constructor. -/
theorem configured_failure {remote : RemotePlanner}
    {advice : Snapshot → IO (Except String Snapshot.Plan)} {message : String} {x y : World}
    (opened : configuredPlanner remote x = .ok advice y)
    (failed : advice s before = .ok (.error message) after) :
    ∃ address tick mid err,
      remote.address = .ok address ∧ x = y ∧
      (liftM IO.monoMsNow : IO Nat) before = .ok tick mid ∧
      let deadline := tick + remote.timeoutMs
      planRemoteBefore remote.host address deadline s remote.limits mid = .ok (.error err) after ∧
      message = s!"remote planner: {err.message}" ∧
      Failed remote.limits (attempt remote.host address deadline remote.limits) s err mid after := by
  unfold configuredPlanner at opened
  obtain ⟨address, z, resolved, ret⟩ := EST.bind_ok.mp opened
  cases resolution : remote.address <;> rw [resolution] at resolved <;> cases resolved
  cases ret
  obtain ⟨outcome, last, remoteCall, rendered⟩ := EST.bind_ok.mp failed
  unfold planRemote at remoteCall
  obtain ⟨tick, mid, clock, called⟩ := EST.bind_ok.mp remoteCall
  cases outcome with
  | ok => cases rendered
  | error err =>
    cases rendered
    exact ⟨_, tick, mid, err, rfl, rfl, clock, called, rfl, failure called⟩

/-- The configured diagnostic for an oversized request can also come
from a planner refusal after admission. A status cannot replace the
server's request limit when deciding whether the planner was called. -/
theorem request_collision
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
  · simp only [handlePlan, small, ite_true]
    rfl
  · simp only [handlePlan, Nat.not_lt.mpr large, ite_false, codec, valid]
    rfl

end Hydra.Scheduler.Grpc.Unary
