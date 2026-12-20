module

public import HydraPlacementRpc.Grpc
public import Grpc.Health
public import Grpc.Server
public import HydraFoundationProof.WP
public import HydraPlacementRpc.Grpc.Generated
public import HydraPlacement.Snapshot
public import HydraPlacementRpc.RemotePlanner
public import HydraTransportLaws.Grpc.Unary
import Std.Data.HashSet.Basic
import all HydraPlacementRpc.Grpc
import all HydraPlacementRpc.RemotePlanner
import all Grpc.Health
import all Grpc.Server

namespace Hydra.Scheduler.Grpc.Unary

open Hydra.Scheduler.Envelope (Limits)
open Hydra.WP

local notation "Result" => _root_.Grpc.CallResult

variable {limits : Limits} {before after : World} {s : Snapshot} {p : Snapshot.Plan}
  {call : ByteArray → IO (Except String Result)}

private theorem framed {host serviceName methodName : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {bytes : ByteArray} {result : Result}
    (ok : callNativeBefore host address deadline limits serviceName methodName bytes before =
      .ok (.ok result) after) : Framed limits.replyBytes result :=
  Hydra.Transport.Grpc.UnaryEndpoint.callCheckedAddressBefore_framed ok

private theorem decode_valid {bytes : ByteArray} (ok : decodeReply s bytes = .ok p) :
    s.validate p = .ok () := by
  unfold decodeReply at ok
  simp only [bind, Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    assumption
  · cases ok

/-- A local request rejection precedes any connection attempt. The receive
path cannot report it, even on malformed replies or transport failure. -/
public theorem unaryPayloadBefore_invalidRequest {host serviceName methodName cause : String}
    {address : Std.Net.SocketAddressV4} {deadline : Nat} {bytes : ByteArray}
    (failed : unaryPayloadBefore host address deadline limits serviceName methodName bytes before =
      .ok (.error (.invalidRequest cause)) after) :
    limits.requestBytes < bytes.size ∧
      cause = "scheduler request is too large" ∧ before = after := by
  unfold unaryPayloadBefore at failed
  split at failed
  · obtain ⟨hf, rfl⟩ := EIO.pure_ok failed
    cases hf
    exact ⟨by assumption, rfl, rfl⟩
  unfold receive at failed
  obtain ⟨value, _, _, rest⟩ := EIO.bind_ok failed
  cases value with
  | error => cases (EIO.pure_ok rest).1
  | ok result =>
    cases result with
    | error => cases (EIO.pure_ok rest).1
    | ok reply =>
      simp only at rest
      split at rest <;> try cases (EIO.pure_ok rest).1
      split at rest <;> try cases (EIO.pure_ok rest).1
      split at rest <;> cases (EIO.pure_ok rest).1

private theorem received {action : IO (Except String Result)} {bytes : ByteArray}
    (ok : receive limits action before = .ok (.ok bytes) after) :
    ∃ reply, action before = .ok (.ok reply) after ∧
      (reply.status.code == .ok) = true ∧ confirmedSuccess reply.trailers = true ∧
      reply.message.size ≤ limits.replyBytes ∧ reply.message = bytes := by
  unfold receive at ok
  rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq] at ok
  cases h : action before with
  | error => rw [h] at ok; dsimp only at ok; cases (EIO.pure_ok ok).1
  | ok result =>
    rw [h] at ok
    dsimp only at ok
    cases result with
    | error => cases (EIO.pure_ok ok).1
    | ok reply =>
      simp only at ok
      split at ok <;> try cases (EIO.pure_ok ok).1
      split at ok <;> try cases (EIO.pure_ok ok).1
      split at ok <;> cases (EIO.pure_ok ok).1
      obtain ⟨hok, rfl⟩ := EIO.pure_ok ok
      cases hok
      exact ⟨reply, rfl, by assumption, by assumption, by omega, rfl⟩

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
  obtain ⟨response, u, v, checked⟩ :=
    Hydra.Transport.Grpc.UnaryEndpoint.callCheckedBefore_framed ok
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
  unfold unaryPayloadBefore at ok
  split at ok
  · cases (EIO.pure_ok ok).1
  obtain ⟨result, ran, status, _, size, rfl⟩ := received ok
  obtain ⟨response, u, v, checked⟩ := framed ran
  have good := (Hydra.Transport.Grpc.status_ok_iff _).mp status
  have body := (Hydra.Transport.Grpc.unaryResult_session checked).resolve_right (fun bad => bad.1 good)
  exact ⟨Nat.le_of_not_gt (by assumption), size, response, u, v, result, checked, good, rfl, body.2⟩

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
  unfold unaryPayloadBefore at failed
  split at failed
  · cases (EIO.pure_ok failed).1
  unfold receive at failed
  rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq] at failed
  cases run : callNativeBefore host address deadline limits serviceName methodName request before with
  | error => rw [run] at failed; dsimp only at failed; cases (EIO.pure_ok failed).1
  | ok outcome =>
    rw [run] at failed
    dsimp only at failed
    cases outcome with
    | error => cases (EIO.pure_ok failed).1
    | ok result =>
      simp only at failed
      split at failed
      · split at failed <;> try cases (EIO.pure_ok failed).1
        split at failed <;> cases (EIO.pure_ok failed).1
      · rename_i bad
        obtain ⟨hf, rfl⟩ := EIO.pure_ok failed
        cases hf
        obtain ⟨response, u, v, checked⟩ := framed run
        have empty := (Hydra.Transport.Grpc.unaryResult_session checked).resolve_left
          fun good => bad ((Hydra.Transport.Grpc.status_ok_iff _).mpr good.1)
        exact ⟨_, _, _, _, checked, rfl, empty⟩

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
    s.validate p = .ok () := by
  obtain ⟨_, _, _, _, _, _, _, decoded⟩ := h
  exact decode_valid decoded

private theorem success (ok : planWith limits call s before = .ok (.ok p) after) :
    Accepted limits call s p before after := by
  unfold planWith at ok
  cases valid : s.validate ⟨s.id, #[]⟩ with
  | error => rw [valid] at ok; cases (EIO.pure_ok ok).1
  | ok value =>
    cases value
    simp only [valid] at ok
    split at ok
    · cases (EIO.pure_ok ok).1
    · rename_i bound
      obtain ⟨result, middle, got, done⟩ := EIO.bind_ok ok
      cases result with
      | error => cases (EIO.pure_ok done).1
      | ok bytes =>
        obtain ⟨reply, sent, status, trailers, size, rfl⟩ := received got
        dsimp only [Bind.bind, Except.bind] at done
        cases decoded : decodeReply s reply.message with
        | error => rw [decoded] at done; cases (EIO.pure_ok done).1
        | ok =>
          rw [decoded] at done
          obtain ⟨hd, rfl⟩ := EIO.pure_ok done
          cases hd
          exact ⟨valid, Nat.le_of_not_gt bound, reply, sent, status, trailers, size, decoded⟩

private theorem returned (h : Accepted limits call s p before after) :
    planWith limits call s before = .ok (.ok p) after := by
  obtain ⟨valid, fits, reply, sent, status, trailers, size, decoded⟩ := h
  unfold planWith
  simp only [valid, ite_eq_right (Nat.not_lt.mpr fits)]
  refine EIO.bind_ok_iff.mpr ⟨.ok reply.message, after, ?_, ?_⟩
  · unfold receive
    rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq, sent]
    change confirmedSuccess reply.trailers = true at trailers
    simp only [status, trailers, ite_true, ite_eq_right (Nat.not_lt.mpr size)]
    exact EIO.pure_eq _ _
  · dsimp only [Bind.bind, Except.bind]
    rw [decoded]
    exact EIO.pure_eq _ _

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
  unfold planWith
  simp only [valid, ite_eq_right (Nat.not_lt.mpr fits)]
  refine EIO.bind_ok_iff.mpr ⟨.error (.transport cause), after, ?_, EIO.pure_eq _ _⟩
  unfold receive
  rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq, failed]
  exact EIO.pure_eq _ _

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
  unfold planWith at bad
  cases valid : s.validate ⟨s.id, #[]⟩ with
  | error =>
    rw [valid] at bad
    obtain ⟨heq, rfl⟩ := EIO.pure_ok bad
    cases heq
    simp [Failed, valid]
  | ok value =>
    cases value
    simp only [valid] at bad
    split at bad
    · rename_i large
      obtain ⟨heq, rfl⟩ := EIO.pure_ok bad
      cases heq
      simp [Failed, Nat.not_le.mpr large]
    rename_i fits
    have ready := And.intro valid (Nat.le_of_not_gt fits)
    obtain ⟨payload, mid, got, done⟩ := EIO.bind_ok bad
    unfold receive at got
    rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq] at got
    cases h : call (encodeRequest s) before with
    | error =>
      rw [h] at got
      dsimp only at got
      obtain ⟨hg, rfl⟩ := EIO.pure_ok got
      cases hg
      obtain ⟨hd, rfl⟩ := EIO.pure_ok done
      cases hd
      exact ⟨ready, h⟩
    | ok result =>
      rw [h] at got
      dsimp only at got
      cases result with
      | error =>
        obtain ⟨hg, rfl⟩ := EIO.pure_ok got
        cases hg
        obtain ⟨hd, rfl⟩ := EIO.pure_ok done
        cases hd
        exact ⟨ready, _, h, fun _ same => by cases same⟩
      | ok response =>
        simp only at got
        split at got
        · rename_i status
          split at got
          · rename_i trailer
            split at got
            · rename_i large
              obtain ⟨hg, rfl⟩ := EIO.pure_ok got
              cases hg
              obtain ⟨hd, rfl⟩ := EIO.pure_ok done
              cases hd
              refine ⟨ready, _, h, ?_⟩
              intro _ same
              cases same
              exact ⟨status, fun ok => Nat.not_le.mpr large ok.2.1⟩
            · obtain ⟨hg, rfl⟩ := EIO.pure_ok got
              cases hg
              dsimp only [Bind.bind, Except.bind] at done
              cases decoded : decodeReply s response.message with
              | error =>
                rw [decoded] at done
                obtain ⟨hd, rfl⟩ := EIO.pure_ok done
                cases hd
                refine ⟨ready, _, h, ?_⟩
                intro _ same
                cases same
                exact ⟨status, by simp [decoded, Except.isOk, Except.toBool]⟩
              | ok => rw [decoded] at done; cases (EIO.pure_ok done).1
          · rename_i missing
            obtain ⟨hg, rfl⟩ := EIO.pure_ok got
            cases hg
            obtain ⟨hd, rfl⟩ := EIO.pure_ok done
            cases hd
            refine ⟨ready, _, h, ?_⟩
            intro _ same
            cases same
            exact ⟨status, fun ok => missing ok.1⟩
        · rename_i refused
          obtain ⟨hg, rfl⟩ := EIO.pure_ok got
          cases hg
          obtain ⟨hd, rfl⟩ := EIO.pure_ok done
          cases hd
          exact ⟨ready, response, h, Bool.eq_false_iff.mpr refused, rfl⟩

/-- Local rejection needs no property of the transport and leaves the
input world unchanged. -/
public theorem preflight (bad : ¬ (s.validate ⟨s.id, #[]⟩ = .ok () ∧
    (encodeRequest s).size ≤ limits.requestBytes)) :
    ∃ message, planWith limits call s before = .ok (.error (.invalidRequest message)) before := by
  unfold planWith
  cases valid : s.validate ⟨s.id, #[]⟩ with
  | error cause => exact ⟨cause, EIO.pure_eq _ _⟩
  | ok value =>
    cases value
    have large := Nat.lt_of_not_ge (fun fits => bad ⟨valid, fits⟩)
    simp only [ite_eq_left large]
    exact ⟨_, EIO.pure_eq _ _⟩

end Hydra.Scheduler.Grpc.Unary
