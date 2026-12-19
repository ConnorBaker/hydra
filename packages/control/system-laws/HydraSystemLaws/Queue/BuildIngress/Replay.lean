module

public import HydraSystemLaws.Queue.BuildIngress.Correlation
public import HydraTransport.Grpc.Replay
public import HydraTransportLaws.Grpc.Replay
import all HydraSystemLaws.Queue.BuildIngress.Correlation
import all HydraTransport.Grpc.Replay

/-! Attribute one recorded BuildIngress response to an owned call.
The trusted recorder pairs the client incarnation and handle with an
accepted socket, independently of stream numbers and message bytes. -/

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Transport.Grpc

local notation "World" => ST.Internal.Void IO.RealWorld
variable {scope : Scope} {service : Service} {client : Client} {input : ByteArray}
  {method : Method} {limit : Nat} {s t : World}

/-- Require a valid request challenge read from the server recording,
exact native headers and request frame, and both directions of h2c replay.
Supply the independently identified accept occurrence for this call. -/
public def Received.replay (got : Received client method input limit)
    (peer : Nat) (record : Replay.Capture) : Option ByteArray := do
  let some source ← Correlation.check record.request.headers | none
  guard (Correlation.valid source)
  let expected : Replay.Request := ⟨got.handle.stream,
    (defaultHeaders s!"127.0.0.1:{client.port}" method.name).push (Correlation.field source),
    _root_.Grpc.Message.encodeId input, true, false⟩
  guard (record.request = expected)
  guard (Replay.check peer record got.wire)
  return source

/-- The recorder observed the installed handler for each recorded
callback before transport faults. Allow intervening socket and recorder
IO between those calls. The final callback runs from `s` to `t`. -/
public def Captured (record : Replay.Capture) (scope : Scope) (service : Service) (s t : World) : Prop :=
  (∀ call ∈ record.prefixes.toList, ∃ a b,
    Correlation.serve (streamHandler scope service) call.1.stream call.1.headers
      call.1.data call.1.ended call.1.sent a = .ok call.2 b) ∧
  Correlation.serve (streamHandler scope service) record.request.stream record.request.headers
    record.request.data record.request.ended record.request.sent s = .ok record.reply t

/-- Every preceding invocation belongs to this owned stream and challenge.
It saw a proper prefix of the original frame and returned a silent reply. -/
public def Received.PrefixCalls (got : Received client method input limit) (record : Replay.Capture)
    (scope : Scope) (service : Service) : Prop :=
  ∀ call ∈ record.prefixes.toList, call.1.data.size < (_root_.Grpc.Message.encodeId input).size ∧
    ∃ a b, Correlation.serve (streamHandler scope service) got.handle.stream
      ((defaultHeaders s!"127.0.0.1:{client.port}" method.name).push (Correlation.field got.challenge))
      ((_root_.Grpc.Message.encodeId input).extract 0 call.1.data.size) false false a =
        .ok { finished := false } b

/-- Replay supplies the intact tagged response needed for the native
correlation theorem. The request challenge must match even on refusal.
Neither freshness of the challenge nor completeness of logging follows. -/
public theorem Received.replayed (got : Received client method input limit)
    {peer : Nat} {record : Replay.Capture} {source : ByteArray}
    (logged : Captured record scope service s t)
    (ok : got.replay peer record = some source) :
    record.peer = peer ∧
    Replay.server record.reads record.reply = some (record.prefixes.map Prod.fst, record.request, record.writes) ∧
    record.Waiting ∧
    got.PrefixCalls record scope service ∧
    Replay.client record.writes = some got.wire ∧
    record.request.stream = got.handle.stream ∧
    record.request.data = _root_.Grpc.Message.encodeId input ∧
    Correlation.check record.request.headers = some (some source) ∧
    got.Tagged source scope service (_root_.Grpc.Message.encodeId input) s t ∧
    source = got.challenge ∧ got.FromCallback scope service (_root_.Grpc.Message.encodeId input) s t := by
  unfold replay at ok
  cases h : Correlation.check record.request.headers with
  | none => rw [h] at ok; cases ok
  | some tag =>
    cases tag with
    | none => rw [h] at ok; cases ok
    | some token =>
      simp [h, Option.bind_eq_some_iff] at ok
      obtain ⟨valid, request, replayed, rfl⟩ := ok
      obtain ⟨same, sent, waiting, received, wire⟩ := Replay.checked replayed
      obtain ⟨prior, logged⟩ := logged
      rw [request] at logged
      have tagged : got.Tagged token scope service (_root_.Grpc.Message.encodeId input) s t :=
        ⟨valid, record.reply, logged, wire⟩
      obtain ⟨owner, callback⟩ := got.owner tagged
      refine ⟨same, sent, waiting, ?_, received, by rw [request], by rw [request], rfl,
        tagged, owner, callback⟩
      intro call member
      obtain ⟨a, b, invoked⟩ := prior call member
      obtain ⟨stream, headers, ended, sent, length, bytes, idle⟩ := waiting call member
      rw [stream, headers, ended, sent, idle, bytes, request, owner] at invoked
      rw [request] at length
      exact ⟨length, a, b, invoked⟩

end Hydra.Controller.BuildIngress.Native
