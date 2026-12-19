module

public import HydraTransport.Grpc
public import HydraSessions.AuthorityCall.Unary
public import HydraTransportLaws.Grpc.Reply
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

/-- Equational specification for `UnaryEndpoint.callBodyBefore`. -/
public theorem UnaryEndpoint.callBodyBefore_eq (spec : UnaryEndpoint) (endpoint : Endpoint)
    (deadline : Nat) (request : ByteArray) (resolve : AddressResolver := systemResolve) :
    spec.callBodyBefore endpoint deadline request resolve =
      endpoint.withConnectionBefore deadline
        (maxReceivedWireBytes := some spec.maxReceivedWireBytes) (resolve := resolve)
        (fun connection => do
          let response ← boundedUnaryResponse connection spec.maxReceivedWireBytes
            spec.service spec.method endpoint.authority request
          unaryBody spec.label spec.maxReplyBytes response) := by rfl

section
set_option experimental.vcgen true

private theorem mappedFrame {limit : Nat}
    {action : IO (Except String { r : _root_.Grpc.CallResult // Framed limit r })}
    {result : _root_.Grpc.CallResult} {before after : Token}
    (ok : (do
      let checked ← action
      return checked.map Subtype.val : IO (Except String _root_.Grpc.CallResult)) before =
      .ok (.ok result) after) : Framed limit result := by
  apply Triple.of_ok ok
  vcgen
  rename_i checked _ _ hmap _
  cases checked with
  | error => cases hmap
  | ok checked =>
    cases hmap
    exact checked.property

end

/-- An accepted checked endpoint call carries framing evidence from `unaryResult`. -/
public theorem UnaryEndpoint.callCheckedBefore_framed
    {spec : UnaryEndpoint} {endpoint : Endpoint} {deadline : Nat} {request : ByteArray}
    {authority : String} {resolve : AddressResolver} {result : _root_.Grpc.CallResult}
    {before after : Token}
    (ok : spec.callCheckedBefore endpoint deadline request authority resolve before =
      .ok (.ok result) after) :
    Framed spec.maxReplyBytes result :=
  mappedFrame ok

/-- An accepted checked address call carries framing evidence from `unaryResult`. -/
public theorem UnaryEndpoint.callCheckedAddressBefore_framed
    {spec : UnaryEndpoint} {host : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {request : ByteArray} {result : _root_.Grpc.CallResult}
    {before after : Token}
    (ok : spec.callCheckedAddressBefore host address deadline request before =
      .ok (.ok result) after) :
    Framed spec.maxReplyBytes result :=
  mappedFrame ok

/-- Pair a `CallResult`-returning unary call with a singleton invocation of
`oneRequest handle` returning the same reply body and status code. -/
@[expose] public def PairedUnary (call : ByteArray → IO _root_.Grpc.CallResult)
    (handle : _root_.Grpc.UnaryHandler) (input : ByteArray) (a b u v : Token) : Prop :=
  ∀ reply, call input a = .ok reply b →
    ∃ status, oneRequest handle #[input] u = .ok (reply.message, status) v ∧
      status.code = reply.status.code

/-- An OK `PairedUnary` call reduces directly to an OK invocation of `handle`. -/
public theorem PairedUnary.handler_ok {call : ByteArray → IO _root_.Grpc.CallResult}
    {handle : _root_.Grpc.UnaryHandler} {input : ByteArray} {a b u v : Token}
    {reply : _root_.Grpc.CallResult}
    (paired : PairedUnary call handle input a b u v)
    (called : call input a = .ok reply b) (good : reply.status.code = .ok) :
    ∃ status, handle input u = .ok (reply.message, status) v ∧ status.code = .ok := by
  obtain ⟨status, ran, eq⟩ := paired reply called
  rw [oneRequest_singleton] at ran
  exact ⟨status, ran, eq.trans good⟩

/-- A non-OK `PairedUnary` call reduces directly to a non-OK invocation of `handle`. -/
public theorem PairedUnary.refusal {call : ByteArray → IO _root_.Grpc.CallResult}
    {handle : _root_.Grpc.UnaryHandler} {input : ByteArray} {a b u v : Token}
    {reply : _root_.Grpc.CallResult}
    (paired : PairedUnary call handle input a b u v)
    (called : call input a = .ok reply b) (bad : reply.status.code ≠ .ok) :
    ∃ status, handle input u = .ok (reply.message, status) v ∧
      status.code = reply.status.code ∧ status.code ≠ .ok := by
  obtain ⟨status, ran, eq⟩ := paired reply called
  rw [oneRequest_singleton] at ran
  exact ⟨status, ran, eq, eq ▸ bad⟩

/-- Pair a body-only unary call (`IO ByteArray`) with an OK singleton
invocation of `oneRequest handle` returning that exact payload. -/
@[expose] public def PairedUnaryBody (call : ByteArray → IO ByteArray)
    (handle : _root_.Grpc.UnaryHandler) (input : ByteArray) (a b u v : Token) : Prop :=
  ∀ bytes, call input a = .ok bytes b →
    ∃ status, oneRequest handle #[input] u = .ok (bytes, status) v ∧ status.code = .ok

/-- A `PairedUnaryBody` call reduces directly to an OK invocation of `handle`. -/
public theorem PairedUnaryBody.handler_ok {call : ByteArray → IO ByteArray}
    {handle : _root_.Grpc.UnaryHandler} {input : ByteArray} {a b u v : Token}
    {bytes : ByteArray}
    (paired : PairedUnaryBody call handle input a b u v)
    (called : call input a = .ok bytes b) :
    ∃ status, handle input u = .ok (bytes, status) v ∧ status.code = .ok := by
  obtain ⟨status, ran, good⟩ := paired bytes called
  rw [oneRequest_singleton] at ran
  exact ⟨status, ran, good⟩

/-- Pair a non-OK `CallResult` with a singleton invocation of `oneRequest handle`
emitting a matching status code, without assuming body equality. -/
@[expose] public def PairedUnaryStatus (call : ByteArray → IO _root_.Grpc.CallResult)
    (handle : _root_.Grpc.UnaryHandler) (input : ByteArray) (a b u v : Token) : Prop :=
  ∀ reply, call input a = .ok reply b → reply.status.code ≠ .ok →
    ∃ body status, oneRequest handle #[input] u = .ok (body, status) v ∧
      status.code = reply.status.code

/-- A refused `PairedUnaryStatus` call reduces directly to a matching invocation of `handle`. -/
public theorem PairedUnaryStatus.refusal {call : ByteArray → IO _root_.Grpc.CallResult}
    {handle : _root_.Grpc.UnaryHandler} {input : ByteArray} {a b u v : Token}
    {reply : _root_.Grpc.CallResult}
    (paired : PairedUnaryStatus call handle input a b u v)
    (called : call input a = .ok reply b) (bad : reply.status.code ≠ .ok) :
    ∃ body status, handle input u = .ok (body, status) v ∧
      status.code = reply.status.code := by
  obtain ⟨body, status, ran, eq⟩ := paired reply called bad
  rw [oneRequest_singleton] at ran
  exact ⟨body, status, ran, eq⟩

end Hydra.Transport.Grpc
