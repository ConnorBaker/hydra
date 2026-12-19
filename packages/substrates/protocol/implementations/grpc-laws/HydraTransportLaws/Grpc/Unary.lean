module

public import HydraTransport.Grpc
public import HydraSessions.AuthorityCall.Unary
import HydraFoundationProof.WP
import all HydraTransport.Grpc
import all HydraSessions.AuthorityCall.Unary

namespace Hydra.Transport.Grpc

open Hydra.Protocol.AuthorityCall (Received received_iff receiveOne?)
open Hydra.WP Std.WP

/-- Forward a sole message unchanged, including errors and side effects. -/
public theorem oneRequest_singleton (handle : _root_.Grpc.UnaryHandler) (bytes : ByteArray) :
    oneRequest handle #[bytes] = handle bytes := by rfl

/-- A cardinality error cannot invoke the application handler. -/
public theorem oneRequest_rejected (handle : _root_.Grpc.UnaryHandler) (messages : Array ByteArray)
    (invalid : messages.size ≠ 1) :
    oneRequest handle messages =
      pure (ByteArray.empty, .invalidArgument "expected one request message") := by
  simp [oneRequest, receiveOne?, invalid]

/-- Classify the handler action before it runs. The request branch preserves
the whole application action, including failures after effects. -/
public theorem oneRequest_session (handle : _root_.Grpc.UnaryHandler) (messages : Array ByteArray) :
    (∃ q, Received messages q ∧ oneRequest handle messages = handle q) ∨
    ((¬ ∃ q, Received messages q) ∧ oneRequest handle messages =
      pure (ByteArray.empty, .invalidArgument "expected one request message")) := by
  cases h : receiveOne? messages with
  | some q => exact .inl ⟨q.val, received_iff.mpr q.property, by simp [oneRequest, h]⟩
  | none =>
    refine .inr ⟨?_, by simp [oneRequest, h]⟩
    rintro ⟨q, rq⟩
    have eq := received_iff.mp rq
    have : (receiveOne? messages).isSome = true := by simp [receiveOne?, eq]
    simp [h] at this

/-- Success preserves the sole input, application reply and both IO boundaries. -/
public theorem oneRequest_ok {messages : Array ByteArray} {handle : _root_.Grpc.UnaryHandler}
    {status : _root_.Grpc.Status} {reply : ByteArray} {s t : ST.Internal.Void IO.RealWorld}
    (run : oneRequest handle messages s = .ok (reply, status) t)
    (good : status.code = .ok) :
    ∃ bytes, messages = #[bytes] ∧ handle bytes s = .ok (reply, status) t := by
  rcases oneRequest_session handle messages with ⟨q, received, action⟩ | ⟨_, rejected⟩
  · rw [action] at run
    exact ⟨q, received_iff.mp received, run⟩
  · rw [rejected] at run
    have hbad : status = .invalidArgument "expected one request message" :=
      Triple.of_ok run (Triple.pure _ fun _ _ h _ => by simp_all)
    rw [hbad] at good
    cases good

end Hydra.Transport.Grpc
