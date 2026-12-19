module

public import HydraPlacementRpc.Grpc
public import HydraPlacementSession.Protocol.Placement.Service
public import HydraPlacementRpcLaws.Grpc
public import HydraTransportLaws.Grpc.Unary
import HydraFoundationProof.WP
import all HydraPlacementRpc.Grpc
import all HydraPlacementRpc.RemotePlanner
import all HydraPlacementRpcLaws.Grpc
import all HydraPlacementSession.Protocol.Placement
import all HydraSessions.RequestReply
import all HydraTransport.Grpc

/-! Interpret the actual unary client at the placement caller. Attempting
a transport action need not send bytes. A valid reply need not come from
a particular service. -/

namespace Hydra.Scheduler.Grpc.Unary

open Hydra.Protocol
open Hydra.Scheduler.Envelope (Limits)

local notation "World" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Hydra.WP.World} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem eio_throw_ne_ok {ε α : Type} {e : ε} {a : α} {s t : Hydra.WP.World}
    (h : (throw e : EIO ε α) s = .ok a t) : False := by
  apply Hydra.WP.Triple.of_ok h
  vcgen

end

variable {s : Snapshot} {p : Snapshot.Plan} {limits : Limits} {before after : World}
  {call : ByteArray → IO (Except String _root_.Grpc.CallResult)}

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
  unfold selectWindow at selected
  simp only [bind, Except.bind] at selected
  split at selected
  · cases selected
  · split at selected <;> cases selected
    exact ⟨_, rfl⟩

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
  unfold planWindowWith at ok
  split at ok
  · obtain ⟨ho, rfl⟩ := eio_pure_ok ok
    cases ho
    exact ⟨Placement.response_trace original, Or.inl ⟨by assumption, rfl, rfl⟩⟩
  rename_i nonempty
  obtain ⟨result, _, called, mapped⟩ := io_bind_ok.mp ok
  cases result with
  | error => cases (eio_pure_ok mapped).1
  | ok q =>
    obtain ⟨hm, rfl⟩ := eio_pure_ok mapped
    cases hm
    have accepted := success_iff.mp called
    refine ⟨Placement.response_trace ?_, Or.inr ⟨Bool.eq_false_iff.mpr nonempty, q, accepted, rfl⟩⟩
    subst window
    apply s.validate_of_restriction _ _ q original _ accepted.valid
    intro request member
    simp at member ⊢
    exact member.1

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
    (∃ reply : _root_.Grpc.CallResult, ∀ world : World,
      planWith limits (fun _ => pure (.ok reply)) s world = .ok (.ok p) world) ∧
    (Placement.caller s).MTr .ready [.request s, .response p] (.accepted p) ∧
    ¬ Placement.Service.Delivered Placement.Service.firstFit s p := by
  have accepted := success_iff.mp ok
  refine ⟨replayable ok, accepted.caller_trace, fun delivered => different ?_⟩
  exact Except.ok.inj (((Placement.Service.firstFit_iff ..).mp delivered).symm.trans planned)

/-- If transport raises after the local checks, the caller can observe
the attempted request followed by a cut. The peer's state is unconstrained. -/
public theorem cut_trace {host : String} {address : Std.Net.SocketAddressV4} {deadline : Nat}
    {cause : IO.Error} (valid : s.validate ⟨s.id, #[]⟩ = .ok ())
    (fits : (encodeRequest s).size ≤ limits.requestBytes)
    (failed : attempt host address deadline limits (encodeRequest s) before = .error cause after) :
    planRemoteBefore host address deadline s limits before = .ok (.error (.transport cause)) after ∧
      (Placement.caller s).MTr .ready [.request s, .cut] .cut :=
  ⟨remote_cut valid fits failed,
    .stepL RequestReply.request_step (.stepL ⟨.transportCut, rfl⟩ .refl)⟩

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
  cases err with
  | invalidRequest => exact .stepL ⟨.invalidRequest, rfl⟩ .refl
  | transport => exact .stepL RequestReply.request_step (.stepL ⟨.transportCut, rfl⟩ .refl)
  | status => exact .stepL RequestReply.request_step (.stepL ⟨.refused, rfl⟩ .refl)
  | invalidReply => exact .stepL RequestReply.request_step (.stepL ⟨.invalidReply, rfl⟩ .refl)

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
  unfold planWindowWith at bad
  split at bad
  · obtain ⟨hb, rfl⟩ := eio_pure_ok bad
    cases hb
  rename_i nonempty
  obtain ⟨result, _, called, mapped⟩ := io_bind_ok.mp bad
  cases result with
  | ok => cases (eio_pure_ok mapped).1
  | error err =>
    obtain ⟨hm, rfl⟩ := eio_pure_ok mapped
    cases hm
    refine ⟨Bool.eq_false_iff.mpr nonempty, err, called, rfl, ?_⟩
    cases err <;> exact failure_trace called

open Hydra.Scheduler.Grpc (encodeReply decodeReply)
open Hydra.Transport.Grpc (oneRequest oneRequest_ok)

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
  unfold handlePlan at ok
  split at ok
  · obtain ⟨ho, _⟩ := eio_pure_ok ok; cases ho; cases good
  cases parsed : decodeRequest input with
  | error => rw [parsed] at ok; obtain ⟨ho, _⟩ := eio_pure_ok ok; cases ho; cases good
  | ok snapshot =>
    rw [parsed] at ok
    dsimp only at ok
    cases pre : snapshot.validate ⟨snapshot.id, #[]⟩ <;> rw [pre] at ok
    · obtain ⟨ho, _⟩ := eio_pure_ok ok; cases ho; cases good
    obtain ⟨result, middle, planned, rest⟩ := io_bind_ok.mp ok
    cases result with
    | error denied =>
      dsimp only at rest
      split at rest
      · obtain ⟨hr, _⟩ := eio_pure_ok rest; cases hr; cases good
      · rename_i nonOk
        obtain ⟨hr, rfl⟩ := eio_pure_ok rest
        cases hr
        rw [good] at nonOk
        exact (nonOk rfl).elim
    | ok plan =>
      dsimp only at rest
      cases valid : snapshot.validate plan with
      | error => rw [valid] at rest; obtain ⟨hr, _⟩ := eio_pure_ok rest; cases hr; cases good
      | ok checked =>
        cases checked
        rw [valid] at rest
        dsimp only at rest
        split at rest
        · obtain ⟨hr, _⟩ := eio_pure_ok rest; cases hr; cases good
        · obtain ⟨hr, rfl⟩ := eio_pure_ok rest
          cases hr
          exact ⟨input, snapshot, plan, rfl, parsed, planned, valid, rfl⟩

/-- The transport's invocation identifier can relate the caller's two IO
boundaries to the serving handler's boundaries. -/
public abbrev Correlation := ByteArray → _root_.Grpc.CallResult → World → World → World → World → Prop

/-- Pair each success with its invocation on the complete input, retaining
the reply payload. Enforcing this link is a transport obligation. -/
public def Paired (call : ByteArray → IO (Except String _root_.Grpc.CallResult))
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
  have same : encodeRequest s = input := by simpa using single
  subst input
  cases codec.1.symm.trans parsed
  rw [encoded] at decoded
  cases (codec.2 _ _ _ produced valid).symm.trans decoded
  exact ⟨reply, u, v, sent, link, handled, produced,
    (Placement.Service.exchange_iff ..).mpr ⟨produced, (s.validate_iff _).mp valid⟩⟩

/-- Under the same premises a replay differing from first fit cannot
be paired with the reference planner for the submitted snapshot. -/
public theorem Accepted.first_fit {related : Correlation}
    (h : Accepted limits call s p before after)
    (paired : Paired call firstFitPlanner serverLimits related)
    (codec : Faithful firstFitPlanner s) : s.plan = .ok p := by
  obtain ⟨_, _, _, _, _, _, produced, _⟩ := h.delivered paired codec
  unfold firstFitPlanner at produced
  cases planned : s.plan <;> rw [planned] at produced
  · cases (eio_pure_ok produced).1
  · obtain ⟨hp, _⟩ := eio_pure_ok produced
    cases hp
    rfl

end Hydra.Scheduler.Grpc.Unary
