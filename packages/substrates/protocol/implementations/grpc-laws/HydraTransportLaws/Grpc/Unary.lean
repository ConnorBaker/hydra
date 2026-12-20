module

public import HydraTransport.Grpc
public import HydraTransport.Proto.Canonical
public import HydraSessions.AuthorityCall.Unary
public import HydraSessions.AuthorityCall
public import HydraTransportLaws.Grpc.Reply
import HydraFoundationProof.WP
import all HydraTransport.Grpc
import all HydraTransport.Proto.Canonical
import all HydraTransport.Proto.Strict
import all HydraSessions.AuthorityCall.Unary

namespace Hydra.Transport.Grpc

open Hydra.Protocol.AuthorityCall (Answered Received Value answered_iff received_iff receiveOne?)
open Hydra.Transport.Proto (CanonicalCodec)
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
    {status : _root_.Grpc.Status} {reply : ByteArray} {s t : Token}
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

/-- Specification of a typed unary gRPC handler: decode request bytes, execute
an authority action returning either a refusal status or a typed reply, and
encode the reply bytes. -/
public structure UnaryHandlerSpec (Req Resp : Type) where
  /-- Decode raw request bytes into a typed request. -/
  decode : ByteArray → Except String Req
  /-- Execute the decoded request, returning a refusal status or a typed reply. -/
  action : Req → IO (Except _root_.Grpc.Status Resp)
  /-- Encode a typed reply into response bytes. -/
  encode : Resp → ByteArray

/-- Build a `_root_.Grpc.UnaryHandler` from a `UnaryHandlerSpec`.
Request decode failures return `INVALID_ARGUMENT`, uncaught IO errors
return `UNAVAILABLE`, `.error` statuses with code `.ok` are sanitized to
`INTERNAL`, and successful replies return `.ok`. -/
@[expose] public def UnaryHandlerSpec.handler {Req Resp : Type}
    (spec : UnaryHandlerSpec Req Resp) : _root_.Grpc.UnaryHandler := fun bytes => do
  match spec.decode bytes with
  | .error msg => return (ByteArray.empty, .invalidArgument msg)
  | .ok req =>
    match ← (spec.action req).toBaseIO with
    | .error _ => return (ByteArray.empty, .unavailable "unary handler operation failed")
    | .ok (.error status) =>
      if status.code == .ok then
        return (ByteArray.empty, .internal "handler returned OK as an error")
      return (ByteArray.empty, status)
    | .ok (.ok resp) =>
      return (spec.encode resp, .ok)

/-- Convenience wrapper building a `UnaryHandlerSpec` from a non-failing
handler `Req → IO Resp`. -/
@[expose] public def UnaryHandlerSpec.ofIO {Req Resp : Type}
    (decode : ByteArray → Except String Req)
    (action : Req → IO Resp)
    (encode : Resp → ByteArray) : UnaryHandlerSpec Req Resp where
  decode := decode
  action := fun req => Except.ok <$> action req
  encode := encode

/-- Exact causes of a non-OK response emitted by `UnaryHandlerSpec.handler`. -/
public inductive UnaryHandlerSpec.Refusal {Req Resp : Type}
    (spec : UnaryHandlerSpec Req Resp) (input : ByteArray) (u v : Token) :
    _root_.Grpc.Status → Prop where
  /-- Request decoding failed before running `spec.action`. -/
  | invalidRequest (msg : String) (bad : spec.decode input = .error msg) (unchanged : u = v) :
      UnaryHandlerSpec.Refusal spec input u v (.invalidArgument msg)
  /-- `spec.action` raised an IO error. -/
  | ioError (req : Req) (decoded : spec.decode input = .ok req)
      (cause : IO.Error) (failed : spec.action req u = .error cause v) :
      UnaryHandlerSpec.Refusal spec input u v (.unavailable "unary handler operation failed")
  /-- `spec.action` returned an explicit non-OK refusal status. -/
  | rejected (req : Req) (decoded : spec.decode input = .ok req)
      (status : _root_.Grpc.Status) (denied : spec.action req u = .ok (.error status) v)
      (bad : status.code ≠ .ok) :
      UnaryHandlerSpec.Refusal spec input u v status
  /-- `spec.action` returned `.error` with `.ok` status, sanitized to `INTERNAL`. -/
  | invalidStatus (req : Req) (decoded : spec.decode input = .ok req)
      (status : _root_.Grpc.Status) (denied : spec.action req u = .ok (.error status) v)
      (okCode : status.code = .ok) :
      UnaryHandlerSpec.Refusal spec input u v (.internal "handler returned OK as an error")

/-- An OK invocation of `oneRequest spec.handler` witnesses a singleton request,
successful request decoding, an OK `spec.action` execution across the exact
same IO boundaries, and the encoded reply. -/
public theorem UnaryHandlerSpec.handler_ok {Req Resp : Type}
    {spec : UnaryHandlerSpec Req Resp} {messages : Array ByteArray}
    {bytes : ByteArray} {status : _root_.Grpc.Status} {u v : Token}
    (run : oneRequest spec.handler messages u = .ok (bytes, status) v)
    (good : status.code = .ok) :
    ∃ input req resp, messages = #[input] ∧ spec.decode input = .ok req ∧
      spec.action req u = .ok (.ok resp) v ∧ bytes = spec.encode resp ∧
      status = .ok := by
  obtain ⟨input, rfl, ok⟩ := oneRequest_ok run good
  unfold UnaryHandlerSpec.handler at ok
  cases hdec : spec.decode input with
  | error msg =>
    rw [hdec] at ok
    obtain ⟨hpair, _⟩ := EIO.pure_ok ok
    cases hpair
    cases good
  | ok req =>
    rw [hdec] at ok
    dsimp only at ok
    obtain ⟨res, w, raw, rest⟩ := EIO.bind_ok ok
    have hraw := EIO.lift_BaseIO_ok raw
    cases res with
    | error cause =>
      obtain ⟨hpair, _⟩ := EIO.pure_ok rest
      cases hpair
      cases good
    | ok outcome =>
      have hact : spec.action req u = .ok outcome w := EIO.toBaseIO_eq_ok.mp hraw
      cases outcome with
      | error st =>
        dsimp only at rest
        split at rest
        · obtain ⟨hpair, _⟩ := EIO.pure_ok rest
          cases hpair
          cases good
        · obtain ⟨hpair, rfl⟩ := EIO.pure_ok rest
          cases hpair
          rename_i badStatus
          exact (badStatus ((status_ok_iff _).mpr good)).elim
      | ok resp =>
        obtain ⟨hpair, rfl⟩ := EIO.pure_ok rest
        cases hpair
        exact ⟨input, req, resp, rfl, hdec, hact, rfl, rfl⟩

/-- Convenience specialization of `UnaryHandlerSpec.handler_ok` for `ofIO`. -/
public theorem UnaryHandlerSpec.ofIO_ok {Req Resp : Type}
    {decode : ByteArray → Except String Req} {action : Req → IO Resp}
    {encode : Resp → ByteArray} {messages : Array ByteArray}
    {bytes : ByteArray} {status : _root_.Grpc.Status} {u v : Token}
    (run : oneRequest (UnaryHandlerSpec.ofIO decode action encode).handler messages u =
      .ok (bytes, status) v)
    (good : status.code = .ok) :
    ∃ input req resp, messages = #[input] ∧ decode input = .ok req ∧
      action req u = .ok resp v ∧ bytes = encode resp ∧ status = .ok := by
  obtain ⟨input, req, resp, hmsg, hdec, hact, henc, hst⟩ :=
    UnaryHandlerSpec.handler_ok run good
  change (Except.ok <$> action req) u = .ok (.ok resp) v at hact
  rw [map_eq_pure_bind] at hact
  obtain ⟨resp', _, hcall, hpure⟩ := EIO.bind_ok hact
  obtain ⟨hok, rfl⟩ := EIO.pure_ok hpure
  cases hok
  exact ⟨input, req, resp, hmsg, hdec, hcall, henc, hst⟩

/-- A non-OK invocation of `spec.handler` emits an empty body and one of
the classified `UnaryHandlerSpec.Refusal` branches. -/
public theorem UnaryHandlerSpec.handler_refused {Req Resp : Type}
    {spec : UnaryHandlerSpec Req Resp} {input body : ByteArray}
    {status : _root_.Grpc.Status} {u v : Token}
    (run : spec.handler input u = .ok (body, status) v)
    (bad : status.code ≠ .ok) :
    body = ByteArray.empty ∧ UnaryHandlerSpec.Refusal spec input u v status := by
  unfold UnaryHandlerSpec.handler at run
  cases hdec : spec.decode input with
  | error msg =>
    rw [hdec] at run
    obtain ⟨hpair, rfl⟩ := EIO.pure_ok run
    cases hpair
    exact ⟨rfl, .invalidRequest msg hdec rfl⟩
  | ok req =>
    rw [hdec] at run
    dsimp only at run
    obtain ⟨res, w, raw, rest⟩ := EIO.bind_ok run
    have hraw := EIO.lift_BaseIO_ok raw
    cases res with
    | error cause =>
      obtain ⟨hpair, rfl⟩ := EIO.pure_ok rest
      cases hpair
      exact ⟨rfl, .ioError req hdec cause (EIO.toBaseIO_eq_error.mp hraw)⟩
    | ok outcome =>
      have hact : spec.action req u = .ok outcome w := EIO.toBaseIO_eq_ok.mp hraw
      cases outcome with
      | error st =>
        dsimp only at rest
        split at rest
        · rename_i okBeq
          obtain ⟨hpair, rfl⟩ := EIO.pure_ok rest
          cases hpair
          exact ⟨rfl, .invalidStatus req hdec st hact ((status_ok_iff _).mp okBeq)⟩
        · rename_i notOkBeq
          obtain ⟨hpair, rfl⟩ := EIO.pure_ok rest
          cases hpair
          exact ⟨rfl, .rejected req hdec _ hact (fun h => notOkBeq ((status_ok_iff _).mpr h))⟩
      | ok resp =>
        obtain ⟨hpair, _⟩ := EIO.pure_ok rest
        cases hpair
        exact (bad rfl).elim

/-- Specification of a nonce-echoing unary gRPC client with a post-call clock check. -/
public structure NonceClientSpec (Req Resp : Type) where
  /-- Target endpoint configuration used for deadline calculation and transport calls. -/
  endpoint : Endpoint
  /-- Number of random challenge bytes drawn per invocation. -/
  nonceBytes : USize := 32
  /-- Encode the request together with its fresh challenge nonce. -/
  encodeRequest : ByteArray → Req → ByteArray
  /-- Perform the bounded unary fetch under the computed deadline. -/
  fetch : Endpoint → Nat → ByteArray → IO ByteArray
  /-- Decode and validate the reply against the submitted challenge nonce. -/
  decodeReply : ByteArray → ByteArray → Option Resp

/-- Execute one nonce-echoing unary call, returning `none` on transport errors,
expired deadlines, or replies failing validation. -/
@[expose] public def NonceClientSpec.call {Req Resp : Type} (spec : NonceClientSpec Req Resp)
    (req : Req) : IO (Option Resp) := do
  let attempt : OptionT IO Resp := do
    let deadline ← OptionT.lift spec.endpoint.deadline
    let nonce ← OptionT.lift (IO.getRandomBytes spec.nonceBytes)
    let bytes ← OptionT.lift (spec.fetch spec.endpoint deadline (spec.encodeRequest nonce req))
    let reply := spec.decodeReply nonce bytes
    guard ((← OptionT.lift IO.monoMsNow) < deadline)
    OptionT.mk (pure reply)
  try attempt.run catch _ => pure none

section
set_option experimental.vcgen true

private theorem tryCatch_some {α : Type} {action : IO (Option α)} {s t : Token} {a : α}
    (ok : (tryCatch action fun _ => pure none) s = .ok (some a) t) :
    action s = .ok (some a) t := by
  apply Triple.of_ok ok
  vcgen <;> subst_vars
  · assumption
  · rename_i hCatch; cases hCatch

end

private theorem optionLift_bind {α β : Type} {x : IO α} {f : α → OptionT IO β}
    {v : Option β} {s t : Token}
    (ok : (OptionT.lift x >>= f).run s = .ok v t) :
    ∃ a u, x s = .ok a u ∧ (f a).run u = .ok v t := by
  change ((do let a ← x; pure (some a)) >>= fun | some a => (f a).run | none => pure none) s = .ok v t at ok
  obtain ⟨a?, u, hx, hf⟩ := EIO.bind_ok ok
  obtain ⟨a, w, hx', hpure⟩ := EIO.bind_ok hx
  obtain ⟨hEq, rfl⟩ := EIO.pure_ok hpure
  cases hEq
  exact ⟨a, w, hx', hf⟩

private theorem optionGuard_bind {p : Prop} [Decidable p] {α : Type}
    {f : Unit → OptionT IO α} {v : α} {s t : Token}
    (ok : (guard p >>= f).run s = .ok (some v) t) :
    p ∧ (f ()).run s = .ok (some v) t := by
  by_cases hp : p
  · refine ⟨hp, ?_⟩
    simp only [guard, hp, ↓reduceIte, bind, OptionT.bind, pure, OptionT.pure, OptionT.run, OptionT.mk] at ok
    obtain ⟨o, u, h1, h2⟩ := EIO.bind_ok ok
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok h1
    cases hEq
    exact h2
  · simp only [guard, hp, ↓reduceIte, bind, OptionT.bind, failure, Alternative.failure,
      OptionT.fail, pure, OptionT.run, OptionT.mk] at ok
    obtain ⟨o, u, h1, h2⟩ := EIO.bind_ok ok
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok h1
    cases hEq
    cases (EIO.pure_ok h2).1

/-- A successful nonce-echoing client call exposes its exact deadline, drawn
nonce, bounded fetch result, final clock reading strictly before the deadline,
and decoded reply. -/
public theorem NonceClientSpec.client_ok {Req Resp : Type} {spec : NonceClientSpec Req Resp}
    {req : Req} {resp : Resp} {s t : Token}
    (ok : spec.call req s = .ok (some resp) t) :
    ∃ limit u nonce a bytes b after,
      (liftM spec.endpoint.deadline : IO Nat) s = .ok limit u ∧
      IO.getRandomBytes spec.nonceBytes u = .ok nonce a ∧
      spec.fetch spec.endpoint limit (spec.encodeRequest nonce req) a = .ok bytes b ∧
      (liftM IO.monoMsNow : IO Nat) b = .ok after t ∧
      after < limit ∧ spec.decodeReply nonce bytes = some resp := by
  unfold NonceClientSpec.call at ok
  have body := tryCatch_some ok
  obtain ⟨limit, u, start, rest⟩ := optionLift_bind body
  obtain ⟨nonce, a, draw, rest⟩ := optionLift_bind rest
  obtain ⟨bytes, b, sent, rest⟩ := optionLift_bind rest
  dsimp only at rest
  obtain ⟨after, v, clock, rest⟩ := optionLift_bind (f := fun after => (do
    guard (after < limit)
    OptionT.mk (pure (spec.decodeReply nonce bytes)) : OptionT IO Resp)) rest
  obtain ⟨early, rest⟩ := optionGuard_bind
    (f := fun _ => OptionT.mk (pure (spec.decodeReply nonce bytes))) rest
  obtain ⟨decoded, rfl⟩ := EIO.pure_ok rest
  exact ⟨limit, u, nonce, a, bytes, b, after, start, draw, sent, clock, early, decoded⟩

/-- Even an otherwise acceptable reply cannot succeed once the final clock
sample reaches or exceeds the call's deadline. -/
public theorem NonceClientSpec.expired {Req Resp : Type} {spec : NonceClientSpec Req Resp}
    {req : Req} {limit after : Nat} {nonce bytes : ByteArray} {s w a b t : Token}
    (start : (liftM spec.endpoint.deadline : IO Nat) s = .ok limit w)
    (draw : IO.getRandomBytes spec.nonceBytes w = .ok nonce a)
    (sent : spec.fetch spec.endpoint limit (spec.encodeRequest nonce req) a = .ok bytes b)
    (last : (liftM IO.monoMsNow : IO Nat) b = .ok after t)
    (late : limit ≤ after) :
    ∀ resp v, spec.call req s ≠ .ok (some resp) v := by
  intro resp v ok
  obtain ⟨_, _, _, _, _, _, _, pre, rand, actual, clock, early, _⟩ :=
    NonceClientSpec.client_ok ok
  rw [start] at pre
  cases pre
  rw [draw] at rand
  cases rand
  rw [sent] at actual
  cases actual
  rw [last] at clock
  cases clock
  exact (Nat.not_lt_of_le late) early

private theorem delivered_of_handler_ok {Req Resp : Type}
    {spec : UnaryHandlerSpec Req Resp}
    {reqCodec : CanonicalCodec Req}
    {respCodec : CanonicalCodec Resp}
    {req : Req} {resp : Resp} {bytes : ByteArray} {status : _root_.Grpc.Status} {u v : Token}
    (ran : oneRequest spec.handler #[reqCodec.encode req] u = .ok (bytes, status) v)
    (good : status.code = .ok)
    (reqRoundtrip : spec.decode (reqCodec.encode req) = .ok req)
    (respRoundtrip : ∀ r, spec.action req u = .ok (.ok r) v →
      respCodec.decode (spec.encode r) = .ok r)
    (decoded : respCodec.decodeCanonical bytes = .ok resp) :
    spec.action req u = .ok (.ok resp) v ∧
    ∀ old : Value Req Resp,
      Answered (fun q r => q = req ∧ spec.action q u = .ok (.ok r) v) req old [resp] resp := by
  obtain ⟨input, req', resp', single, hdec, hact, hbytes, _⟩ :=
    UnaryHandlerSpec.handler_ok ran good
  have hinput : input = reqCodec.encode req := by simpa using single.symm
  subst hinput
  cases reqRoundtrip.symm.trans hdec
  unfold CanonicalCodec.decodeCanonical Hydra.Transport.Proto.Strict.decodeCanonical at decoded
  cases hrep : respCodec.decode bytes with
  | error => simp [hrep, bind, Except.bind] at decoded
  | ok r =>
    simp only [hrep, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, beq_iff_eq] at decoded
    split at decoded
    · cases decoded
      have hround := respRoundtrip resp' hact
      rw [← hbytes] at hround
      cases hround.symm.trans hrep
      exact ⟨hact, fun _ => answered_iff.mpr ⟨rfl, rfl, hact⟩⟩
    · cases decoded

/-- Compose a `PairedUnary` correlation witness with a `UnaryHandlerSpec` and
canonical request/reply codecs to obtain the exact `spec.action` invocation
and an `AuthorityCall.Answered` synchronous exchange for `req` and `resp`. -/
public theorem PairedUnary.delivered {Req Resp : Type}
    {call : ByteArray → IO _root_.Grpc.CallResult}
    {spec : UnaryHandlerSpec Req Resp}
    {reqCodec : CanonicalCodec Req}
    {respCodec : CanonicalCodec Resp}
    {req : Req} {resp : Resp} {reply : _root_.Grpc.CallResult} {a b u v : Token}
    (paired : PairedUnary call spec.handler (reqCodec.encode req) a b u v)
    (called : call (reqCodec.encode req) a = .ok reply b)
    (good : reply.status.code = .ok)
    (reqRoundtrip : spec.decode (reqCodec.encode req) = .ok req)
    (respRoundtrip : ∀ r, spec.action req u = .ok (.ok r) v →
      respCodec.decode (spec.encode r) = .ok r)
    (decoded : respCodec.decodeCanonical reply.message = .ok resp) :
    spec.action req u = .ok (.ok resp) v ∧
    ∀ old : Value Req Resp,
      Answered (fun q r => q = req ∧ spec.action q u = .ok (.ok r) v) req old [resp] resp := by
  obtain ⟨status, ran, okStatus⟩ := paired.handler_ok called good
  rw [← oneRequest_singleton spec.handler (reqCodec.encode req)] at ran
  exact delivered_of_handler_ok ran okStatus reqRoundtrip respRoundtrip decoded

/-- Compose a `PairedUnaryBody` correlation witness with a `UnaryHandlerSpec`
and canonical request/reply codecs to obtain the exact `spec.action` invocation
and an `AuthorityCall.Answered` synchronous exchange for `req` and `resp`. -/
public theorem PairedUnaryBody.delivered {Req Resp : Type}
    {call : ByteArray → IO ByteArray}
    {spec : UnaryHandlerSpec Req Resp}
    {reqCodec : CanonicalCodec Req}
    {respCodec : CanonicalCodec Resp}
    {req : Req} {resp : Resp} {bytes : ByteArray} {a b u v : Token}
    (paired : PairedUnaryBody call spec.handler (reqCodec.encode req) a b u v)
    (called : call (reqCodec.encode req) a = .ok bytes b)
    (reqRoundtrip : spec.decode (reqCodec.encode req) = .ok req)
    (respRoundtrip : ∀ r, spec.action req u = .ok (.ok r) v →
      respCodec.decode (spec.encode r) = .ok r)
    (decoded : respCodec.decodeCanonical bytes = .ok resp) :
    spec.action req u = .ok (.ok resp) v ∧
    ∀ old : Value Req Resp,
      Answered (fun q r => q = req ∧ spec.action q u = .ok (.ok r) v) req old [resp] resp := by
  obtain ⟨status, ran, okStatus⟩ := paired.handler_ok called
  rw [← oneRequest_singleton spec.handler (reqCodec.encode req)] at ran
  exact delivered_of_handler_ok ran okStatus reqRoundtrip respRoundtrip decoded

end Hydra.Transport.Grpc
