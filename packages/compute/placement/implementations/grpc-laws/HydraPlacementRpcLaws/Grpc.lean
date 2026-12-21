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

private theorem decode_valid {bytes : ByteArray} (ok : decodeReply s bytes = .ok p) :
    s.validate p = .ok () := by
  unfold decodeReply at ok; simp only [bind, Except.bind] at ok
  repeat' first | contradiction | split at ok
  cases ok; assumption

private theorem received {action : IO (Except String Result)} {bytes : ByteArray}
    (ok : receive limits action before = .ok (.ok bytes) after) :
    ∃ reply, action before = .ok (.ok reply) after ∧
      (reply.status.code == .ok) = true ∧ confirmedSuccess reply.trailers = true ∧
      reply.message.size ≤ limits.replyBytes ∧ reply.message = bytes := by
  apply Triple.of_ok ok; unfold receive; vcgen <;> grind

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

/-- The same checks apply after the supplied channel's unary operation. -/
public theorem channel_success_iff {channel : Hydra.Transport.Grpc.UnaryChannel} :
    planOn channel s before = .ok (.ok p) after ↔
      Accepted .default (fun bytes => .ok <$> channel.call "hydra.scheduler.v1.Scheduler" "Plan" bytes)
        s p before after :=
  success_iff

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

end Hydra.Scheduler.Grpc.Unary
