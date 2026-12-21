module

public import HydraPlacementRpc.Grpc
public import Grpc.Health
public import Grpc.Server
public import HydraFoundationProof.WP
public import HydraPlacementRpc.Grpc.Generated
public import HydraPlacement.Snapshot
public import HydraPlacementRpc.RemotePlanner
public import HydraTransportLaws.Grpc.Unary
public import HydraPlacementSession.Protocol.Placement.Service
import Std.Data.HashSet.Basic
import all HydraPlacementRpc.Grpc
import all HydraPlacementRpc.RemotePlanner
import all Grpc.Health
import all Grpc.Server
import all HydraPlacementSession.Protocol.Placement
import all HydraSessions.RequestReply

/-! Unary client/server conformance and placement session projection. -/

namespace Hydra.Scheduler.Grpc.Unary

open Hydra.Protocol
open Hydra.Scheduler.Envelope (Limits)
open Hydra.WP Std.WP
open scoped Hydra.WP

local notation "Result" => _root_.Grpc.CallResult

open Hydra.Scheduler.Grpc (encodeReply decodeReply)
open Hydra.Transport.Grpc (oneRequest oneRequest_ok)

section
set_option experimental.vcgen true

variable {limits : Limits} {before after : World} {s : Snapshot} {p : Snapshot.Plan}
  {call : ByteArray → IO (Except String Result)}

private theorem framed {host serviceName methodName : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {bytes : ByteArray} {result : Result}
    (ok : callNativeBefore host address deadline limits serviceName methodName bytes before =
      .ok (.ok result) after) : Framed limits.replyBytes result :=
  Hydra.Transport.Grpc.UnaryEndpoint.callCheckedAddressBefore_framed ok

private theorem decode_valid {bytes : ByteArray} (ok : decodeReply s bytes = .ok p) :
    s.validate p = .ok () := by
  unfold decodeReply at ok; simp only [bind, Except.bind] at ok
  repeat' first | contradiction | split at ok
  cases ok; assumption

/-- A local request rejection precedes any connection attempt. The receive
path cannot report it, even on malformed replies or transport failure. -/
public theorem unaryPayloadBefore_invalidRequest {host serviceName methodName cause : String}
    {address : Std.Net.SocketAddressV4} {deadline : Nat} {bytes : ByteArray}
    (failed : unaryPayloadBefore host address deadline limits serviceName methodName bytes before =
      .ok (.error (.invalidRequest cause)) after) :
    limits.requestBytes < bytes.size ∧
      cause = "scheduler request is too large" ∧ before = after := by
  apply Triple.of_ok failed; unfold unaryPayloadBefore receive; vcgen <;> grind

private theorem received {action : IO (Except String Result)} {bytes : ByteArray}
    (ok : receive limits action before = .ok (.ok bytes) after) :
    ∃ reply, action before = .ok (.ok reply) after ∧
      (reply.status.code == .ok) = true ∧ confirmedSuccess reply.trailers = true ∧
      reply.message.size ≤ limits.replyBytes ∧ reply.message = bytes := by
  apply Triple.of_ok ok; unfold receive; vcgen <;> grind

/-- A non-transport result includes the same checked response witness after
per-call resolution. This supplies no proof of the responding peer's identity. -/
public theorem endpointAttempt_frame {endpoint : Hydra.Transport.Grpc.Endpoint} {deadline : Nat}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {bytes : ByteArray} {result : Result}
    (ok : endpointAttempt endpoint deadline limits resolve bytes before = .ok (.ok result) after) :
    ∃ response u v,
      Hydra.Transport.Grpc.unaryResult limits.replyBytes response u = .ok result v ∧
      ((result.status.code = .ok ∧ Hydra.Transport.Grpc.Decoded limits.replyBytes response result.message u v) ∨
        (result.status.code ≠ .ok ∧ response.data.isEmpty = true ∧ result.message = ByteArray.empty)) := by
  obtain ⟨response, u, v, checked⟩ := Hydra.Transport.Grpc.UnaryEndpoint.callCheckedBefore_framed ok
  exact ⟨response, u, v, checked, Hydra.Transport.Grpc.unaryResult_session checked⟩

/-- A result of the owned Plan attempt has passed the shared unary decoder.
Only a success can contain a message. Decoder worlds belong to the callback
inside the deadline race. -/
public theorem attempt_frame {host : String} {address : Std.Net.SocketAddressV4} {deadline : Nat}
    {bytes : ByteArray} {result : Result}
    (ok : attempt host address deadline limits bytes before = .ok (.ok result) after) :
    ∃ response u v,
      Hydra.Transport.Grpc.unaryResult limits.replyBytes response u = .ok result v ∧
      ((result.status.code = .ok ∧ Hydra.Transport.Grpc.Decoded limits.replyBytes response result.message u v) ∨
        (result.status.code ≠ .ok ∧ response.data.isEmpty = true ∧ result.message = ByteArray.empty)) := by
  obtain ⟨response, u, v, checked⟩ := framed ok
  exact ⟨response, u, v, checked, Hydra.Transport.Grpc.unaryResult_session checked⟩

/-- Every successful upload method receives one complete decoded message.
Matching the peer and the upload generation is a separate obligation. -/
public theorem unaryPayloadBefore_frame {host serviceName methodName : String}
    {address : Std.Net.SocketAddressV4} {deadline : Nat} {request payload : ByteArray}
    (ok : unaryPayloadBefore host address deadline limits serviceName methodName request before =
      .ok (.ok payload) after) :
    request.size ≤ limits.requestBytes ∧ payload.size ≤ limits.replyBytes ∧
    ∃ response u v result,
      Hydra.Transport.Grpc.unaryResult limits.replyBytes response u = .ok result v ∧
      result.status.code = .ok ∧ result.message = payload ∧
      Hydra.Transport.Grpc.Decoded limits.replyBytes response payload u v := by
  unfold unaryPayloadBefore at ok; split at ok; · cases (EIO.pure_ok ok).1
  obtain ⟨result, ran, status, _, size, rfl⟩ := received ok
  obtain ⟨response, u, v, checked⟩ := framed ran
  have good := (Hydra.Transport.Grpc.status_ok_iff _).mp status
  exact ⟨Nat.le_of_not_gt ‹_›, size, response, u, v, result, checked, good, rfl,
    ((Hydra.Transport.Grpc.unaryResult_session checked).resolve_right (fun bad => bad.1 good)).2⟩

/-- A status surfaced by any upload method has a checked, data-free
response witness. -/
public theorem unaryPayloadBefore_refusal {host serviceName methodName : String}
    {address : Std.Net.SocketAddressV4} {deadline : Nat} {request : ByteArray} {status : _root_.Grpc.Status}
    (failed : unaryPayloadBefore host address deadline limits serviceName methodName request before =
      .ok (.error (.status status)) after) :
    ∃ response u v result,
      Hydra.Transport.Grpc.unaryResult limits.replyBytes response u = .ok result v ∧
      result.status = status ∧ status.code ≠ .ok ∧ response.data.isEmpty = true ∧
      result.message = ByteArray.empty := by
  apply Triple.of_ok failed; unfold unaryPayloadBefore receive; vcgen <;> try grind
  · rename_i hcall _ hx hstatus hx1 hx2; cases hx; cases hx1; cases hx2
    obtain ⟨_, _, _, checked⟩ := framed hcall
    exact ⟨_, _, _, _, checked, rfl, (Hydra.Transport.Grpc.unaryResult_session checked).resolve_left
      fun good => hstatus ((Hydra.Transport.Grpc.status_ok_iff _).mpr good.1)⟩

/-- Observations from one successful unary client call. The peer can return
a reply unrelated to any solver run. -/
public def Accepted (limits : Limits) (call : ByteArray → IO (Except String Result))
    (s : Snapshot) (p : Snapshot.Plan) (before after : World) : Prop :=
  s.validate ⟨s.id, #[]⟩ = .ok () ∧ (encodeRequest s).size ≤ limits.requestBytes ∧
    ∃ reply, call (encodeRequest s) before = .ok (.ok reply) after ∧
      (reply.status.code == .ok) = true ∧
      headerValues reply.trailers "grpc-status" == #[_root_.Grpc.Metadata.ascii "0"] ∧
      reply.message.size ≤ limits.replyBytes ∧ decodeReply s reply.message = .ok p

/-- The returned plan passes the original caller's validator. -/
public theorem Accepted.valid (h : Accepted limits call s p before after) :
    s.validate p = .ok () :=
  decode_valid h.2.2.choose_spec.2.2.2.2

private theorem success (ok : planWith limits call s before = .ok (.ok p) after) :
    Accepted limits call s p before after := by
  apply Triple.of_ok ok; unfold planWith receive; vcgen
  all_goals simp only [Accepted, confirmedSuccess, Bind.bind, Except.bind, Except.mapError] at *
  all_goals grind

private theorem returned (h : Accepted limits call s p before after) :
    planWith limits call s before = .ok (.ok p) after := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h; apply Triple.ok_of; unfold planWith receive
  vcgen <;> simp_all [confirmedSuccess, Except.mapError, Bind.bind, Except.bind] <;> grind

/-- Exact success criterion for an arbitrary unary transport. -/
public theorem success_iff :
    planWith limits call s before = .ok (.ok p) after ↔ Accepted limits call s p before after :=
  ⟨success, returned⟩

variable {host : String} {address : Std.Net.SocketAddressV4} {deadline : Nat}

/-- The owned connection must return the payload accepted by this invocation. -/
public theorem remote_success_iff :
    planRemoteBefore host address deadline s limits before = .ok (.ok p) after ↔
      Accepted limits (attempt host address deadline limits) s p before after :=
  success_iff

/-- Endpoint resolution changes which connection supplies the advice. The
accepted reply still belongs to this attempt and passes the same checks. -/
public theorem endpoint_success_iff {endpoint : Hydra.Transport.Grpc.Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver} :
    planEndpointBefore endpoint deadline s limits resolve before = .ok (.ok p) after ↔
      Accepted limits (endpointAttempt endpoint deadline limits resolve) s p before after :=
  success_iff

/-- The same checks apply after the supplied channel's unary operation. -/
public theorem channel_success_iff {channel : Hydra.Transport.Grpc.UnaryChannel} :
    planOn channel s before = .ok (.ok p) after ↔
      Accepted .default (fun bytes => .ok <$> channel.call "hydra.scheduler.v1.Scheduler" "Plan" bytes)
        s p before after :=
  success_iff

/-- A failed transport action returns a cut even if the remote solver ran. -/
public theorem remote_cut {cause : IO.Error} (valid : s.validate ⟨s.id, #[]⟩ = .ok ())
    (fits : (encodeRequest s).size ≤ limits.requestBytes)
    (failed : attempt host address deadline limits (encodeRequest s) before = .error cause after) :
    planRemoteBefore host address deadline s limits before = .ok (.error (.transport cause)) after := by
  change planWith limits (attempt host address deadline limits) s before = _
  apply Triple.ok_of; unfold planWith receive
  vcgen <;> simp_all [confirmedSuccess, Except.mapError, Bind.bind, Except.bind] <;> grind

/-- A constant transport can reuse the response from any successful
invocation at the same snapshot. It ignores its input and leaves state
unchanged, independent of any planner. -/
public theorem replayable (ok : planWith limits call s before = .ok (.ok p) after) :
    ∃ reply : Result, ∀ world : World,
      planWith limits (fun _ => pure (.ok reply)) s world = .ok (.ok p) world := by
  obtain ⟨valid, fits, reply, _, status, trailers, size, decoded⟩ := success ok
  exact ⟨reply, fun _ => returned ⟨valid, fits, reply, EIO.pure_eq _ _, status, trailers, size, decoded⟩⟩

/-- A returned error identifies how far the caller got. Rejection records
the status actually supplied by the transport, which can be local. -/
public def Failed (limits : Limits) (call : ByteArray → IO (Except String Result))
    (s : Snapshot) (err : PlanError) (before after : World) : Prop :=
  let valid := s.validate ⟨s.id, #[]⟩ = .ok () ∧ (encodeRequest s).size ≤ limits.requestBytes
  let action := call (encodeRequest s) before
  match err with
  | .invalidRequest _ => before = after ∧ ¬ valid
  | .transport cause => valid ∧ action = .error cause after
  | .status status => valid ∧ ∃ response, action = .ok (.ok response) after ∧
      (response.status.code == .ok) = false ∧ response.status = status
  | .invalidReply _ => valid ∧ ∃ reply, action = .ok reply after ∧
      ∀ response, reply = .ok response → (response.status.code == .ok) = true ∧
        ¬ (confirmedSuccess response.trailers = true ∧ response.message.size ≤ limits.replyBytes ∧
          (decodeReply s response.message).isOk)

/-- Invert the running client's error at the transport boundary. -/
public theorem failure {err : PlanError}
    (bad : planWith limits call s before = .ok (.error err) after) :
    Failed limits call s err before after := by
  apply Triple.of_ok bad; unfold planWith receive; vcgen <;>
    simp only [Failed, confirmedSuccess, Bind.bind, Except.bind, Except.mapError, Except.isOk, Except.toBool] at * <;>
    grind

/-- Local rejection needs no property of the transport and leaves the
input world unchanged. -/
public theorem preflight (bad : ¬ (s.validate ⟨s.id, #[]⟩ = .ok () ∧
    (encodeRequest s).size ≤ limits.requestBytes)) :
    ∃ message, planWith limits call s before = .ok (.error (.invalidRequest message)) before := by
  unfold planWith; cases valid : s.validate ⟨s.id, #[]⟩ with
  | error cause => exact ⟨cause, EIO.pure_eq _ _⟩
  | ok value => cases value; simp only [ite_eq_left (Nat.lt_of_not_ge fun fits => bad ⟨valid, fits⟩)]; exact ⟨_, EIO.pure_eq _ _⟩

/-- Either transport supplies a legal caller observation on success. -/
public theorem Accepted.caller_trace (h : Accepted limits call s p before after) :
    (Placement.caller s).MTr .ready [.request s, .response p] (.accepted p) :=
  Placement.response_trace h.valid

/-- Selection only restricts the parent's request array. Cyclic visitation,
packing and oversized diagnostics do not change the offers or resource vector. -/
public theorem selected_filter {id : String} {cursor : Option String} {budget : Nat} {ordered : Bool}
    {window : Window} (selected : selectWindow s id cursor budget ordered = .ok window) :
    ∃ ids : Std.HashSet String,
      window.snapshot = { s with id, requests := s.requests.filter (ids.contains ·.id) } := by
  unfold selectWindow at selected; simp only [bind, Except.bind] at selected
  split at selected; · cases selected
  split at selected <;> cases selected; exact ⟨_, rfl⟩

private theorem planWindowWith_ok {plan : Snapshot → IO (Except PlanError Snapshot.Plan)}
    {parentId : String} {window : Snapshot} {res : Except String Snapshot.Plan}
    (ok : planWindowWith plan parentId window before = .ok res after) :
    (window.requests.isEmpty = true ∧ res = .ok ⟨parentId, #[]⟩ ∧ before = after) ∨
    (window.requests.isEmpty = false ∧ ∃ result, plan window before = .ok result after ∧
      res = (result.map fun advice => { advice with snapshotId := parentId }).mapError
        fun cause => s!"remote planner: {cause.message}") := by
  unfold planWindowWith at ok; split at ok
  · obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok; exact .inl ⟨‹_›, rfl, rfl⟩
  · obtain ⟨_, _, called, mapped⟩ := EIO.bind_ok ok; obtain ⟨rfl, rfl⟩ := EIO.pure_ok mapped
    exact .inr ⟨Bool.eq_false_iff.mpr ‹_›, _, called, rfl⟩

/-- Both an initial selection and a retry filtered by retained IDs use the
current parent snapshot. A successful answer is feasible for that parent.
Only a nonempty window witnesses a remote attempt. -/
public theorem window_success {window : Snapshot} {id : String} {ids : Std.HashSet String}
    (original : s.validate ⟨s.id, #[]⟩ = .ok ())
    (filtered : window = { s with id, requests := s.requests.filter (ids.contains ·.id) })
    (ok : planWindowWith (planWith limits call) s.id window before = .ok (.ok p) after) :
    (Placement.caller s).MTr .ready [.request s, .response p] (.accepted p) ∧
      ((window.requests.isEmpty = true ∧ p = ⟨s.id, #[]⟩ ∧ before = after) ∨
        (window.requests.isEmpty = false ∧ ∃ q,
          Accepted limits call window q before after ∧
          p = { q with snapshotId := s.id })) := by
  rcases planWindowWith_ok ok with ⟨empty, h, rfl⟩ | ⟨nonempty, result, called, h⟩
  · cases h; exact ⟨Placement.response_trace original, .inl ⟨empty, rfl, rfl⟩⟩
  · cases result with
    | error => cases h
    | ok q =>
      cases h; have accepted := success_iff.mp called; subst window
      exact ⟨Placement.response_trace (s.validate_of_restriction _ _ q original
        (fun _ m => by simp at m; exact Array.mem_toList_iff.mpr m.1) accepted.valid), .inr ⟨nonempty, q, accepted, rfl⟩⟩

/-- The client checked admissibility. Correlation with the producer of
the actual proposal remains necessary for a projected service exchange. -/
public theorem Accepted.delivered_iff (h : Accepted limits call s p before after)
    (produces : Placement.Service.Producer) :
    Placement.Service.Delivered produces s p ↔ produces s p := by
  rw [Placement.Service.exchange_iff]
  exact ⟨And.left, fun produced => ⟨produced, (s.validate_iff p).mp h.valid⟩⟩

/-- A successful proposal other than first fit can be replayed by a
constant transport. It still gives an accepted caller trace for the same
snapshot, with no corresponding first-fit exchange. -/
public theorem replay_not_first_fit {q : Snapshot.Plan}
    (ok : planWith limits call s before = .ok (.ok p) after)
    (planned : s.plan = .ok q) (different : p ≠ q) :
    (∃ reply : Result, ∀ world : World,
      planWith limits (fun _ => pure (.ok reply)) s world = .ok (.ok p) world) ∧
    (Placement.caller s).MTr .ready [.request s, .response p] (.accepted p) ∧
    ¬ Placement.Service.Delivered Placement.Service.firstFit s p :=
  ⟨replayable ok, (success_iff.mp ok).caller_trace, fun delivered => different
    (Except.ok.inj (((Placement.Service.firstFit_iff ..).mp delivered).symm.trans planned))⟩

/-- If transport raises after the local checks, the caller can observe
the attempted request followed by a cut. The peer's state is unconstrained. -/
public theorem cut_trace {host : String} {address : Std.Net.SocketAddressV4} {deadline : Nat}
    {cause : IO.Error} (valid : s.validate ⟨s.id, #[]⟩ = .ok ())
    (fits : (encodeRequest s).size ≤ limits.requestBytes)
    (failed : attempt host address deadline limits (encodeRequest s) before = .error cause after) :
    planRemoteBefore host address deadline s limits before = .ok (.error (.transport cause)) after ∧
      (Placement.caller s).MTr .ready [.request s, .cut] .cut :=
  ⟨remote_cut valid fits failed, .stepL RequestReply.request_step (.stepL ⟨.transportCut, rfl⟩ .refl)⟩


/-- Each returned failure carries its actual transport evidence and its
caller events. An invalid request is refused before attempting the call. -/
public theorem failure_trace {err : PlanError}
    (bad : planWith limits call s before = .ok (.error err) after) :
    Failed limits call s err before after ∧
      match err with
      | .invalidRequest _ =>
        (Placement.caller s).MTr .ready [.failed .invalidRequest] (.failed .invalidRequest)
      | .transport _ =>
        (Placement.caller s).MTr .ready [.request s, .cut] .cut
      | .status _ =>
        (Placement.caller s).MTr .ready [.request s, .failed .rejected] (.failed .rejected)
      | .invalidReply _ =>
        (Placement.caller s).MTr .ready [.request s, .failed .invalidReply] (.failed .invalidReply) := by
  refine ⟨failure bad, ?_⟩
  cases err <;> first
    | exact .stepL ⟨.invalidRequest, rfl⟩ .refl
    | exact .stepL RequestReply.request_step (.stepL ⟨.transportCut, rfl⟩ .refl)
    | exact .stepL RequestReply.request_step (.stepL ⟨.refused, rfl⟩ .refl)
    | exact .stepL RequestReply.request_step (.stepL ⟨.invalidReply, rfl⟩ .refl)

/-- The queue's window callback renders a typed failure only for a nonempty
window. Preserve its actual cause, transport evidence and caller projection
before attributing any effect to a planner. -/
public theorem window_failure {parentId message : String} {window : Snapshot}
    (bad : planWindowWith (planWith limits call) parentId window before =
      .ok (.error message) after) :
    window.requests.isEmpty = false ∧ ∃ err,
      planWith limits call window before = .ok (.error err) after ∧
      message = s!"remote planner: {err.message}" ∧
      Failed limits call window err before after ∧
      match err with
      | .invalidRequest _ =>
        (Placement.caller window).MTr .ready [.failed .invalidRequest] (.failed .invalidRequest)
      | .transport _ =>
        (Placement.caller window).MTr .ready [.request window, .cut] .cut
      | .status _ =>
        (Placement.caller window).MTr .ready [.request window, .failed .rejected] (.failed .rejected)
      | .invalidReply _ =>
        (Placement.caller window).MTr .ready [.request window, .failed .invalidReply] (.failed .invalidReply) := by
  rcases planWindowWith_ok bad with ⟨_, h, _⟩ | ⟨nonempty, result, called, h⟩
  · cases h
  · cases result with | ok => cases h | error err => cases h; exact ⟨nonempty, err, called, rfl, by cases err <;> exact failure_trace called⟩

variable {planner : Snapshot → IO (Except _root_.Grpc.Status Snapshot.Plan)}
  {serverLimits : Limits} {u v : World}

/-- A success from the registered request handler is a single application
request and the checked answer of the injected planner at those IO boundaries. -/
public theorem handler_produced {messages : Array ByteArray} {bytes : ByteArray}
    {status : _root_.Grpc.Status}
    (run : oneRequest (handlePlan planner serverLimits) messages u = .ok (bytes, status) v)
    (good : status.code = .ok) :
    ∃ input snapshot plan, messages = #[input] ∧ decodeRequest input = .ok snapshot ∧
      planner snapshot u = .ok (.ok plan) v ∧ snapshot.validate plan = .ok () ∧
      bytes = encodeReply plan := by
  obtain ⟨input, rfl, ok⟩ := oneRequest_ok run good
  rcases status with ⟨code, msg, det⟩; dsimp only at good; subst code
  apply Triple.of_ok ok; unfold handlePlan; vcgen
  all_goals try cases ‹Except String PUnit›
  all_goals simp_all [_root_.Grpc.Status.ok, _root_.Grpc.Status.resourceExhausted,
    _root_.Grpc.Status.invalidArgument, _root_.Grpc.Status.internal]
  · exact absurd ‹(_root_.Grpc.StatusCode.ok == _root_.Grpc.StatusCode.ok) = false› (by decide)
  · grind

end

/-- The transport's invocation identifier can relate the caller's two IO
boundaries to the serving handler's boundaries. -/
public abbrev Correlation := ByteArray → Result → World → World → World → World → Prop

/-- Pair each success with its invocation on the complete input, retaining
the reply payload. Enforcing this link is a transport obligation. -/
public def Paired (call : ByteArray → IO (Except String Result))
    (planner : Snapshot → IO (Except _root_.Grpc.Status Snapshot.Plan))
    (serverLimits : Limits) (related : Correlation) : Prop :=
  ∀ input reply a b, call input a = .ok (.ok reply) b → (reply.status.code == .ok) = true →
    ∃ u v, related input reply a b u v ∧
      oneRequest (handlePlan planner serverLimits) #[input] u = .ok (reply.message, .ok) v

/-- The request round trip is specific to this caller. Only validated
outputs of this planner at this input need a reply round trip. -/
public def Faithful (planner : Snapshot → IO (Except _root_.Grpc.Status Snapshot.Plan)) (s : Snapshot) : Prop :=
  decodeRequest (encodeRequest s) = .ok s ∧
  ∀ u v plan, planner s u = .ok (.ok plan) v → s.validate plan = .ok () →
    decodeReply s (encodeReply plan) = .ok plan

/-- A paired success has a projected service exchange using this exact
planner invocation as the producer, even for a nondeterministic planner. -/
public theorem Accepted.delivered {related : Correlation}
    (h : Accepted limits call s p before after)
    (paired : Paired call planner serverLimits related) (codec : Faithful planner s) :
    ∃ reply u v, call (encodeRequest s) before = .ok (.ok reply) after ∧
      related (encodeRequest s) reply before after u v ∧
      oneRequest (handlePlan planner serverLimits) #[encodeRequest s] u = .ok (reply.message, .ok) v ∧
      planner s u = .ok (.ok p) v ∧
      Placement.Service.Delivered (fun input answer => planner input u = .ok (.ok answer) v) s p := by
  obtain ⟨_, _, reply, sent, good, _, _, decoded⟩ := h
  obtain ⟨u, v, link, handled⟩ := paired _ _ _ _ sent good
  obtain ⟨input, snapshot, plan, single, parsed, produced, valid, encoded⟩ := handler_produced handled rfl
  obtain rfl : encodeRequest s = input := by simpa using single
  cases codec.1.symm.trans parsed; rw [encoded] at decoded; cases (codec.2 _ _ _ produced valid).symm.trans decoded
  exact ⟨reply, u, v, sent, link, handled, produced, (Placement.Service.exchange_iff ..).mpr ⟨produced, (s.validate_iff _).mp valid⟩⟩

/-- Under the same premises a replay differing from first fit cannot
be paired with the reference planner for the submitted snapshot. -/
public theorem Accepted.first_fit {related : Correlation}
    (h : Accepted limits call s p before after)
    (paired : Paired call firstFitPlanner serverLimits related)
    (codec : Faithful firstFitPlanner s) : s.plan = .ok p := by
  obtain ⟨_, _, _, _, _, _, produced, _⟩ := h.delivered paired codec
  unfold firstFitPlanner at produced; cases h : s.plan <;> simp_all [EIO.pure_ok_iff]

end Hydra.Scheduler.Grpc.Unary
