module

public import HydraFoundationProof.WP
public import HydraSessions.AuthorityCall.Reply
public import HydraSessions.AuthorityCall.Unary
public import HydraSessions.AuthorityCall
public import HydraTransport.Grpc
public import HydraTransport.Grpc.Callback
public import HydraTransport.Grpc.Replay
public import HydraTransport.Grpc.Routes
public import HydraTransport.Proto.Canonical
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Callback
import all HydraTransport.Grpc.Replay
import all HydraTransport.Grpc.Routes
import all HydraTransport.Proto.Canonical
import all HydraTransport.Proto.Strict
import all HydraSessions.AuthorityCall.Unary
import all Grpc.Server
import all Grpc.Client
import all Grpc.Metadata
import all Init.Control.Id
import all Init.Data.Nat.ToString

namespace Hydra.Transport.Grpc

open Hydra.Protocol.AuthorityCall (Answered Received Value answered_iff received_iff receiveOne?)
open Hydra.Transport.Proto (CanonicalCodec)
open Hydra.WP Std.WP

public abbrev Token := Hydra.WP.World

/-- One call to the configured decoder on the entire data buffer, with
no remaining bytes and the caller's exact IO boundaries. -/
public def Decoded (limit : Nat) (response : H2.Response) (payload : ByteArray) (s t : Token) : Prop :=
  ∃ encoding trailing,
    _root_.Grpc.Message.decodeOneIO (Bytes.Slice.ofByteArray response.data) true encoding limit s =
      .ok (.ok (payload, trailing)) t ∧ trailing.isEmpty = true

section
set_option experimental.vcgen true

public theorem unaryBody_decoded {limit : Nat} {response : H2.Response} {s t : Token}
    {label : String} {payload : ByteArray}
    (run : unaryBody label limit response s = .ok payload t) :
    Decoded limit response payload s t := by
  apply Triple.of_ok run; unfold unaryBody; vcgen
  · subst_vars; exact ⟨_, _, by assumption, by assumption⟩

public theorem status_ok_iff (code : _root_.Grpc.StatusCode) :
    (code == .ok) = true ↔ code = .ok := by
  cases code <;> constructor <;> intro eq <;> cases eq <;> rfl

/-- Classify the returned observation before any interpretation of the payload.
The empty array in a failure record represents absent data. -/
public theorem unaryResult_session {limit : Nat} {response : H2.Response} {s t : Token}
    {result : _root_.Grpc.CallResult}
    (run : unaryResult limit response s = .ok result t) :
    (result.status.code = .ok ∧ Decoded limit response result.message s t) ∨
    (result.status.code ≠ .ok ∧ response.data.isEmpty = true ∧ result.message = ByteArray.empty) := by
  apply Triple.of_ok run; unfold unaryResult; vcgen; all_goals try grind
  · subst_vars; exact .inl ⟨(status_ok_iff _).mp (by assumption), unaryBody_decoded (by assumption)⟩
  · subst_vars; simp_all [status_ok_iff]

end

/-- A successful callback can be explained by one projected exchange
exactly when the retained request permits the returned payload. -/
public theorem unaryResult_answered {limit : Nat} {response : H2.Response} {s t : Token}
    {Request : Type} (answers : Request → ByteArray → Prop)
    (request : Request) (old : Value Request ByteArray) {result : _root_.Grpc.CallResult}
    (run : unaryResult limit response s = .ok result t) (good : result.status.code = .ok) :
    (∃ payload, Decoded limit response payload s t ∧
      Answered answers request old [payload] result.message) ↔ answers request result.message := by
  obtain ⟨_, decoded⟩ | ⟨bad, _⟩ := unaryResult_session run
  · exact ⟨fun ⟨_, _, trace⟩ => (answered_iff.mp trace).2,
      fun permitted => ⟨result.message, decoded, answered_iff.mpr ⟨rfl, permitted⟩⟩⟩
  · exact (bad good).elim

/-- Forward a sole message unchanged, including errors and side effects. -/
public theorem oneRequest_singleton (handle : _root_.Grpc.UnaryHandler) (bytes : ByteArray) :
    oneRequest handle #[bytes] = handle bytes := by rfl

/-- Classify the handler action before it runs. The request branch preserves
the whole application action, including failures after effects. -/
public theorem oneRequest_session (handle : _root_.Grpc.UnaryHandler) (messages : Array ByteArray) :
    (∃ q, Received messages q ∧ oneRequest handle messages = handle q) ∨
    ((¬ ∃ q, Received messages q) ∧ oneRequest handle messages =
      pure (ByteArray.empty, .invalidArgument "expected one request message")) := by
  cases h : receiveOne? messages with
  | some q => exact .inl ⟨q.val, received_iff.mpr q.property, by simp [oneRequest, h]⟩
  | none =>
    refine .inr ⟨fun ⟨q, rq⟩ => ?_, by simp [oneRequest, h]⟩
    have : (receiveOne? messages).isSome = true := by simp [receiveOne?, received_iff.mp rq]
    simp [h] at this

/-- Success preserves the sole input, application reply and both IO boundaries. -/
public theorem oneRequest_ok {messages : Array ByteArray} {handle : _root_.Grpc.UnaryHandler}
    {status : _root_.Grpc.Status} {reply : ByteArray} {s t : Token}
    (run : oneRequest handle messages s = .ok (reply, status) t)
    (good : status.code = .ok) :
    ∃ bytes, messages = #[bytes] ∧ handle bytes s = .ok (reply, status) t := by
  rcases oneRequest_session handle messages with ⟨q, received, action⟩ | ⟨_, rejected⟩
  · rw [action] at run; exact ⟨q, received_iff.mp received, run⟩
  · rw [rejected] at run
    have hbad : status = .invalidArgument "expected one request message" :=
      Triple.of_ok run (Triple.pure _ fun _ _ h _ => by simp_all)
    rw [hbad] at good; cases good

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
  apply Triple.of_ok ok; vcgen
  rename_i checked _ _ hmap _; cases checked with
  | error => cases hmap
  | ok checked => cases hmap; exact checked.property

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
  obtain ⟨status, ran, eq⟩ := paired reply called; exact ⟨status, ran, eq.trans good⟩

/-- A non-OK `PairedUnary` call reduces directly to a non-OK invocation of `handle`. -/
public theorem PairedUnary.refusal {call : ByteArray → IO _root_.Grpc.CallResult}
    {handle : _root_.Grpc.UnaryHandler} {input : ByteArray} {a b u v : Token}
    {reply : _root_.Grpc.CallResult}
    (paired : PairedUnary call handle input a b u v)
    (called : call input a = .ok reply b) (bad : reply.status.code ≠ .ok) :
    ∃ status, handle input u = .ok (reply.message, status) v ∧
      status.code = reply.status.code ∧ status.code ≠ .ok := by
  obtain ⟨status, ran, eq⟩ := paired reply called; exact ⟨status, ran, eq, eq ▸ bad⟩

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
    ∃ status, handle input u = .ok (bytes, status) v ∧ status.code = .ok :=
  paired bytes called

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
      status.code = reply.status.code :=
  paired reply called bad

/-- Exact causes of a non-OK response emitted by `UnaryHandlerSpec.handler`. -/
public inductive UnaryHandlerSpec.Refusal {Req Resp : Type}
    (spec : UnaryHandlerSpec Req Resp) (input : ByteArray) (u v : Token) :
    _root_.Grpc.Status → Prop where
  /-- Request exceeded `spec.maxRequestBytes` before decoding. -/
  | requestTooLarge (limit : Nat) (bound : spec.maxRequestBytes = some limit)
      (over : limit < input.size) (unchanged : u = v) :
      UnaryHandlerSpec.Refusal spec input u v
        (.resourceExhausted "unary request exceeds its size limit")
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
  /-- Encoded reply exceeded `spec.maxReplyBytes`. -/
  | replyTooLarge (req : Req) (resp : Resp) (limit : Nat)
      (decoded : spec.decode input = .ok req)
      (ran : spec.action req u = .ok (.ok resp) v)
      (bound : spec.maxReplyBytes = some limit)
      (over : limit < (spec.encode resp).size) :
      UnaryHandlerSpec.Refusal spec input u v
        (.resourceExhausted "unary reply exceeds its size limit")

/-- An OK invocation of `oneRequest spec.handler` witnesses a singleton request,
successful request decoding, an OK `spec.action` execution across the exact
same IO boundaries, the encoded reply, and satisfaction of any configured size bounds. -/
public theorem UnaryHandlerSpec.handler_ok_bounded {Req Resp : Type}
    {spec : UnaryHandlerSpec Req Resp} {messages : Array ByteArray}
    {bytes : ByteArray} {status : _root_.Grpc.Status} {u v : Token}
    (run : oneRequest spec.handler messages u = .ok (bytes, status) v)
    (good : status.code = .ok) :
    ∃ input req resp, messages = #[input] ∧
      (∀ limit, spec.maxRequestBytes = some limit → input.size ≤ limit) ∧
      spec.decode input = .ok req ∧
      spec.action req u = .ok (.ok resp) v ∧ bytes = spec.encode resp ∧
      (∀ limit, spec.maxReplyBytes = some limit → bytes.size ≤ limit) ∧
      status = .ok := by
  obtain ⟨input, rfl, ok⟩ := oneRequest_ok run good
  unfold UnaryHandlerSpec.handler at ok
  have reqOk : (∀ limit, spec.maxRequestBytes = some limit → input.size ≤ limit) ∧
      ((match spec.decode input with
        | .error msg => pure (ByteArray.empty, _root_.Grpc.Status.invalidArgument msg)
        | .ok req => do
          match ← (spec.action req).toBaseIO with
          | .error _ =>
            return (ByteArray.empty, _root_.Grpc.Status.unavailable "unary handler operation failed")
          | .ok (.error status) =>
            if status.code == _root_.Grpc.StatusCode.ok then
              return (ByteArray.empty, _root_.Grpc.Status.internal "handler returned OK as an error")
            return (ByteArray.empty, status)
          | .ok (.ok resp) =>
            let payload := spec.encode resp
            if let some limit := spec.maxReplyBytes then
              if payload.size > limit then
                return (ByteArray.empty, _root_.Grpc.Status.resourceExhausted "unary reply exceeds its size limit")
            return (payload, _root_.Grpc.Status.ok)) : IO (ByteArray × _root_.Grpc.Status)) u =
        EST.Out.ok (bytes, status) v := by
    cases hlim : spec.maxRequestBytes with
    | none => simp only [hlim] at ok; exact ⟨(fun _ h => by cases h), ok⟩
    | some limit =>
      simp only [hlim] at ok
      by_cases hgt : input.size > limit
      · simp only [hgt, ↓reduceIte] at ok
        obtain ⟨hpair, _⟩ := EIO.pure_ok ok; cases hpair; cases good
      · simp only [hgt, ↓reduceIte] at ok
        exact ⟨fun _ h => by cases h; omega, ok⟩
  obtain ⟨reqBound, ok⟩ := reqOk
  cases hdec : spec.decode input with
  | error => rw [hdec] at ok; obtain ⟨hpair, _⟩ := EIO.pure_ok ok; cases hpair; cases good
  | ok req =>
    rw [hdec] at ok; dsimp only at ok
    obtain ⟨res, w, raw, rest⟩ := EIO.bind_ok ok
    have hraw := EIO.lift_BaseIO_ok raw
    cases res with
    | error => obtain ⟨hpair, _⟩ := EIO.pure_ok rest; cases hpair; cases good
    | ok outcome =>
      have hact : spec.action req u = .ok outcome w := EIO.toBaseIO_eq_ok.mp hraw
      cases outcome with
      | error st =>
        dsimp only at rest; split at rest
        · obtain ⟨hpair, _⟩ := EIO.pure_ok rest; cases hpair; cases good
        · obtain ⟨hpair, _⟩ := EIO.pure_ok rest; cases hpair
          rename_i badStatus
          exact (badStatus ((status_ok_iff _).mpr good)).elim
      | ok resp =>
        dsimp only at rest
        cases hrl : spec.maxReplyBytes with
        | none =>
          simp only [hrl] at rest
          obtain ⟨hpair, rfl⟩ := EIO.pure_ok rest; cases hpair
          exact ⟨input, req, resp, rfl, reqBound, hdec, hact, rfl,
            (fun _ h => by cases h), rfl⟩
        | some limit =>
          simp only [hrl] at rest
          by_cases hgt : (spec.encode resp).size > limit
          · simp only [hgt, ↓reduceIte] at rest
            obtain ⟨hpair, _⟩ := EIO.pure_ok rest; cases hpair; cases good
          · simp only [hgt, ↓reduceIte] at rest
            obtain ⟨hpair, rfl⟩ := EIO.pure_ok rest; cases hpair
            exact ⟨input, req, resp, rfl, reqBound, hdec, hact, rfl,
              fun _ h => by cases h; omega, rfl⟩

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
  obtain ⟨input, req, resp, hmsg, _, hdec, hact, hbytes, _, hst⟩ :=
    UnaryHandlerSpec.handler_ok_bounded run good
  exact ⟨input, req, resp, hmsg, hdec, hact, hbytes, hst⟩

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
  apply Triple.of_ok ok; vcgen <;> subst_vars
  · assumption
  · rename_i hCatch; cases hCatch

end

private theorem optionLift_bind {α β : Type} {x : IO α} {f : α → OptionT IO β}
    {v : Option β} {s t : Token}
    (ok : (OptionT.lift x >>= f).run s = .ok v t) :
    ∃ a u, x s = .ok a u ∧ (f a).run u = .ok v t := by
  change ((do let a ← x; pure (some a)) >>= fun | some a => (f a).run | none => pure none) s = .ok v t at ok
  obtain ⟨_, _, hx, hf⟩ := EIO.bind_ok ok
  obtain ⟨a, w, hx', hpure⟩ := EIO.bind_ok hx
  obtain ⟨hEq, rfl⟩ := EIO.pure_ok hpure; cases hEq; exact ⟨a, w, hx', hf⟩

private theorem optionGuard_bind {p : Prop} [Decidable p] {α : Type}
    {f : Unit → OptionT IO α} {v : α} {s t : Token}
    (ok : (guard p >>= f).run s = .ok (some v) t) :
    p ∧ (f ()).run s = .ok (some v) t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, bind, OptionT.bind, pure, OptionT.pure, OptionT.run, OptionT.mk] at ok
    obtain ⟨_, _, h1, h2⟩ := EIO.bind_ok ok; obtain ⟨hEq, rfl⟩ := EIO.pure_ok h1; cases hEq; exact ⟨hp, h2⟩
  · simp only [guard, hp, ↓reduceIte, bind, OptionT.bind, failure, Alternative.failure,
      OptionT.fail, pure, OptionT.run, OptionT.mk] at ok
    obtain ⟨_, _, h1, h2⟩ := EIO.bind_ok ok; obtain ⟨hEq, rfl⟩ := EIO.pure_ok h1; cases hEq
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
  obtain ⟨limit, u, start, rest⟩ := optionLift_bind (tryCatch_some ok)
  obtain ⟨nonce, a, draw, rest⟩ := optionLift_bind rest
  obtain ⟨bytes, b, sent, rest⟩ := optionLift_bind rest
  dsimp only at rest
  obtain ⟨after, _, clock, rest⟩ := optionLift_bind (f := fun after => (do
    guard (after < limit); OptionT.mk (pure (spec.decodeReply nonce bytes)) : OptionT IO Resp)) rest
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
  obtain ⟨_, _, _, _, _, _, _, pre, rand, actual, clock, early, _⟩ := NonceClientSpec.client_ok ok
  rw [start] at pre; cases pre; rw [draw] at rand; cases rand
  rw [sent] at actual; cases actual; rw [last] at clock; cases clock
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
  obtain ⟨input, _, resp', single, hdec, hact, hbytes, _⟩ := UnaryHandlerSpec.handler_ok ran good
  have hinput : input = reqCodec.encode req := by simpa using single.symm
  subst hinput; cases reqRoundtrip.symm.trans hdec
  unfold CanonicalCodec.decodeCanonical Hydra.Transport.Proto.Strict.decodeCanonical at decoded
  cases hrep : respCodec.decode bytes with
  | error => simp [hrep, bind, Except.bind] at decoded
  | ok r =>
    simp only [hrep, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, beq_iff_eq] at decoded
    split at decoded
    · cases decoded
      have hround := respRoundtrip resp' hact
      rw [← hbytes] at hround; cases hround.symm.trans hrep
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
  obtain ⟨_, ran, okStatus⟩ := paired.handler_ok called good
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
  obtain ⟨_, ran, okStatus⟩ := paired.handler_ok called
  exact delivered_of_handler_ok ran okStatus reqRoundtrip respRoundtrip decoded

/-- Bundles a bounded unary endpoint specification with canonical request and reply codecs. -/
public structure TypedUnaryRpc (Req Resp : Type) where
  /-- Wire-level endpoint metadata and size limits. -/
  endpoint : UnaryEndpoint
  /-- Canonical codec for outgoing requests. -/
  requestCodec : CanonicalCodec Req
  /-- Canonical codec for incoming replies. -/
  replyCodec : CanonicalCodec Resp

/-- Decompose a `UnaryEndpoint.receiveChecked` invocation into its transport
error, framing/decoding error, non-OK gRPC status, or framed OK decoded reply. -/
public theorem receiveChecked_observed {α : Type} {limit : Nat}
    {call : IO (Except String _root_.Grpc.CallResult)}
    (framed_of : ∀ {result u v}, call u = .ok (.ok result) v → Framed limit result)
    {decode : ByteArray → Except String α} {answer : Except UnaryError α} {u t : Token}
    {R : Except UnaryError α → Prop}
    (rest : UnaryEndpoint.receiveChecked call decode u = .ok answer t)
    (onOk : ∀ {a result}, answer = .ok a → call u = .ok (.ok result) t →
      Framed limit result → result.status.code = .ok → decode result.message = .ok a → R answer)
    (onStatus : ∀ {status result}, answer = .error (.rpc status) →
      call u = .ok (.ok result) t → Framed limit result →
      result.status = status → status.code ≠ .ok → R answer)
    (onTransport : ∀ {cause}, answer = .error (.transport cause.toString) →
      call u = .error cause t → R answer)
    (onInvalidReply : ∀ {msg}, answer = .error (.invalidReply msg) → R answer) :
    R answer := by
  unfold UnaryEndpoint.receiveChecked at rest
  obtain ⟨view, _, seen, last⟩ := EIO.bind_ok rest
  have hraw := EIO.lift_BaseIO_ok seen
  cases view with
  | error cause =>
    have herr : call u = .error cause _ := EIO.toBaseIO_eq_error.mp hraw
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok last
    exact onTransport rfl herr
  | ok checked =>
    have hok : call u = .ok checked _ := EIO.toBaseIO_eq_ok.mp hraw
    cases checked with
    | error msg =>
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok last
      exact onInvalidReply rfl
    | ok result =>
      have framed := framed_of hok
      obtain ⟨hproj, rfl⟩ := EIO.pure_ok last
      by_cases hgood : (result.status.code == _root_.Grpc.StatusCode.ok) = true
      · have code : result.status.code = .ok := (status_ok_iff _).mp hgood
        cases hdec : decode result.message with
        | error msg =>
          have hEq : answer = .error (.invalidReply msg) := by
            simpa [projectChecked, hgood, hdec, Except.mapError] using hproj.symm
          exact onInvalidReply hEq
        | ok a =>
          have hEq : answer = .ok a := by
            simpa [projectChecked, hgood, hdec, Except.mapError] using hproj.symm
          exact onOk hEq hok framed code hdec
      · have codeNe : result.status.code ≠ .ok := fun h => hgood ((status_ok_iff _).mpr h)
        have hEq : answer = .error (.rpc result.status) := by
          simpa [projectChecked, hgood] using hproj.symm
        exact onStatus hEq hok framed rfl codeNe

/-- Decompose a `UnaryEndpoint.receiveCheckedBefore` call using
`UnaryEndpoint.callCheckedBefore_framed`. -/
public theorem UnaryEndpoint.receiveCheckedBefore_observed {α : Type}
    {spec : UnaryEndpoint} {endpoint : Endpoint} {deadline : Nat} {request : ByteArray}
    {authority : String} {resolve : AddressResolver}
    {decode : ByteArray → Except String α} {answer : Except UnaryError α} {u t : Token}
    {R : Except UnaryError α → Prop}
    (rest : spec.receiveCheckedBefore endpoint deadline request decode authority resolve u = .ok answer t)
    (onOk : ∀ {a result}, answer = .ok a →
      spec.callCheckedBefore endpoint deadline request authority resolve u = .ok (.ok result) t →
      Framed spec.maxReplyBytes result → result.status.code = .ok →
      decode result.message = .ok a → R answer)
    (onStatus : ∀ {status result}, answer = .error (.rpc status) →
      spec.callCheckedBefore endpoint deadline request authority resolve u = .ok (.ok result) t →
      Framed spec.maxReplyBytes result → result.status = status →
      status.code ≠ .ok → R answer)
    (onTransport : ∀ {cause}, answer = .error (.transport cause.toString) →
      spec.callCheckedBefore endpoint deadline request authority resolve u = .error cause t →
      R answer)
    (onInvalidReply : ∀ {msg}, answer = .error (.invalidReply msg) → R answer) :
    R answer :=
  receiveChecked_observed UnaryEndpoint.callCheckedBefore_framed rest
    onOk onStatus onTransport onInvalidReply

/-- Decompose a `Hydra.Transport.Grpc.receiveChecked` call (returning `CallError`)
into its transport error, framing/decoding error, non-OK gRPC status, or framed OK reply. -/
public theorem CallError.receiveChecked_observed {α : Type} {limit : Nat}
    {call : IO (Except String _root_.Grpc.CallResult)}
    (framed_of : ∀ {result u v}, call u = .ok (.ok result) v → Framed limit result)
    {decode : ByteArray → Except String α} {answer : Except CallError α} {u t : Token}
    {R : Except CallError α → Prop}
    (rest : receiveChecked call decode u = .ok answer t)
    (onOk : ∀ {a result}, answer = .ok a → call u = .ok (.ok result) t →
      Framed limit result → result.status.code = .ok → decode result.message = .ok a → R answer)
    (onStatus : ∀ {status result}, answer = .error (.status status) →
      call u = .ok (.ok result) t → Framed limit result →
      result.status = status → status.code ≠ .ok → R answer)
    (onTransport : ∀ {cause}, answer = .error (.transport cause) →
      call u = .error cause t → R answer)
    (onInvalidReply : ∀ {msg}, answer = .error (.invalidReply msg) →
      (call u = .ok (.error msg) t ∨
        ∃ result, call u = .ok (.ok result) t ∧ Framed limit result ∧
          result.status.code = .ok ∧ decode result.message = .error msg) → R answer) :
    R answer := by
  unfold receiveChecked at rest
  obtain ⟨view, _, seen, last⟩ := EIO.bind_ok rest
  have hraw := EIO.lift_BaseIO_ok seen
  cases view with
  | error cause =>
    have herr : call u = .error cause _ := EIO.toBaseIO_eq_error.mp hraw
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok last
    exact onTransport rfl herr
  | ok checked =>
    have hok : call u = .ok checked _ := EIO.toBaseIO_eq_ok.mp hraw
    cases checked with
    | error msg =>
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok last
      exact onInvalidReply rfl (.inl hok)
    | ok result =>
      have framed := framed_of hok
      dsimp only at last
      split at last
      · rename_i hgood
        have code : result.status.code = .ok := (status_ok_iff _).mp hgood
        cases hdec : decode result.message with
        | error msg =>
          rw [hdec] at last
          obtain ⟨rfl, rfl⟩ := EIO.pure_ok last
          exact onInvalidReply rfl (.inr ⟨result, hok, framed, code, hdec⟩)
        | ok a =>
          rw [hdec] at last
          obtain ⟨rfl, rfl⟩ := EIO.pure_ok last
          exact onOk rfl hok framed code hdec
      · rename_i hbad
        have codeNe : result.status.code ≠ .ok := fun h => hbad ((status_ok_iff _).mpr h)
        obtain ⟨rfl, rfl⟩ := EIO.pure_ok last
        exact onStatus rfl hok framed rfl codeNe

end Hydra.Transport.Grpc

namespace Hydra.Transport.Grpc.Channel

open Std.WP
open Hydra.WP hiding World

local notation "World" => ST.Internal.Void IO.RealWorld

/-- The next client stream expected before checking `wentAway` and allocating a stream. -/
public def expected (channel : UnaryChannel) (before : World) : UInt32 :=
  ((channel.connection.state.get : BaseIO H2.ConnState) before).val.nextClientStreamId

/-- One async request-send and response-await exchange run in a single `.block`. -/
public def Exchanged (channel : UnaryChannel) (service method : String)
    (request : ByteArray) (expected : UInt32) (response : H2.Response)
    (mid received : World) : Prop :=
  (channel.exchangeAsync service method request expected).block .default mid = .ok response received

section
set_option experimental.vcgen true

/-- Decompose a `UnaryChannel.call` whose request fits the channel size limit
into its pre-send stream checks, single async exchange, and response decoding. -/
private theorem call_checked_of_fits
    {channel : UnaryChannel} {service method : String} {request : ByteArray}
    {result : _root_.Grpc.CallResult} {before after : World}
    (call : channel.call service method request before = .ok result after)
    (fits : request.size ≤ _root_.Grpc.Message.defaultMaxMsgSize) :
    ∃ state mid,
      (channel.connection.state.get : BaseIO H2.ConnState) before = ⟨state, mid⟩ ∧
      state.wentAway = false ∧ expected channel before = state.nextClientStreamId ∧
      let stream := expected channel before
      stream.toNat < 2^31 ∧ stream.toNat % 2 = 1 ∧ state.getStream stream = none ∧
      ∃ response received,
        Exchanged channel service method request stream response mid received ∧
        unaryResult _root_.Grpc.Message.defaultMaxMsgSize response received = .ok result after ∧
        (result.status.code = .ok →
          Decoded _root_.Grpc.Message.defaultMaxMsgSize response result.message received after) := by
  apply Triple.of_ok call; unfold UnaryChannel.call; simp only [Nat.not_lt.mpr fits, ↓reduceIte]
  vcgen; simp_all
  · rename_i state mid hget response received _ _ haway hvalid hexch hres _ _
    subst_vars
    have hexp : expected channel before = state.nextClientStreamId := by simp [expected, hget]
    refine ⟨hexp, by simp [hexp, hvalid.1], by simp [hexp, hvalid.2.1], by simp [hexp, hvalid.2.2],
      response, received, hexp ▸ hexch, hres, fun good =>
        ((unaryResult_session hres).resolve_right fun bad => bad.1 good).2⟩

/-- Decompose a successful `UnaryChannel.call` (`status.code = .ok`) into its
request size bound, pre-send stream checks, single async exchange, and decoded
unary response. -/
public theorem call_checked
    {channel : UnaryChannel} {service method : String} {request : ByteArray}
    {result : _root_.Grpc.CallResult} {before after : World}
    (call : channel.call service method request before = .ok result after)
    (ok : result.status.code = .ok) :
    request.size ≤ _root_.Grpc.Message.defaultMaxMsgSize ∧
    ∃ state mid,
      (channel.connection.state.get : BaseIO H2.ConnState) before = ⟨state, mid⟩ ∧
      state.wentAway = false ∧ expected channel before = state.nextClientStreamId ∧
      let stream := expected channel before
      stream.toNat < 2^31 ∧ stream.toNat % 2 = 1 ∧ state.getStream stream = none ∧
      ∃ response received,
        Exchanged channel service method request stream response mid received ∧
        unaryResult _root_.Grpc.Message.defaultMaxMsgSize response received = .ok result after ∧
        Decoded _root_.Grpc.Message.defaultMaxMsgSize response result.message received after := by
  have fits : request.size ≤ _root_.Grpc.Message.defaultMaxMsgSize := by
    by_contra oversized
    have gt : request.size > _root_.Grpc.Message.defaultMaxMsgSize := Nat.lt_of_not_le oversized
    apply Triple.of_ok call; unfold UnaryChannel.call; simp only [gt, ↓reduceIte]; vcgen
    · rename_i hres _; cases hres; simp_all [_root_.Grpc.Status.resourceExhausted, eq_comm]
  obtain ⟨state, mid, read, openConn, exp, s1, s2, s3, response, received, exch, unary, dec⟩ :=
    call_checked_of_fits call fits
  exact ⟨fits, state, mid, read, openConn, exp, s1, s2, s3, response, received, exch, unary, dec ok⟩

end

end Hydra.Transport.Grpc.Channel

namespace Hydra.Transport.Grpc.Routes

open _root_.Grpc (Server ServiceMethod MethodHandler)
open _root_.Grpc.Server (findHandler)
open Hydra.WP Std.WP

/-- A registered method resolves to its own handler independently of the
other registrations when the complete table has unique paths. -/
public theorem Unique.resolves {server : Server} (unique : Unique server)
    {entry : ServiceMethod} (installed : entry ∈ server.methods) :
    lookup server (path entry) = some entry.handler := by
  unfold Unique at unique; rw [← Array.mem_toList_iff] at installed
  unfold lookup findHandler; rw [← Array.forIn_toList]
  generalize server.methods.toList = methods at *
  induction methods with
  | nil => cases installed
  | cons first rest ih =>
    rw [List.map_cons, List.nodup_cons] at unique; rw [List.forIn_cons]
    rcases List.mem_cons.mp installed with rfl | later
    · simp [path]
    · have ne : path first ≠ path entry := fun h => unique.1 (List.mem_map.mpr ⟨entry, later, h.symm⟩)
      unfold path at ne; simpa [path, ne] using ih unique.2 later

/-- Distinct pairs need not route independently. A later guard cannot
replace the first handler at the same rendered path. -/
public theorem shadow (first second : MethodHandler) :
    let server : Server := ⟨#[⟨"A/B", "C", first⟩, ⟨"A", "B/C", second⟩], 1024⟩
    ¬Unique server ∧ lookup server "/A/B/C" = some first :=
  ⟨fun h => (List.nodup_cons.mp h).1 (List.mem_singleton.mpr rfl), rfl⟩

/-- `_root_.Grpc.Server.empty` has no registered methods. -/
public theorem empty_methods : _root_.Grpc.Server.empty.methods = #[] := by rfl

/-- Looking up the route of a unary handler registered on any server with no
prior methods returns that exact `oneRequest`-wrapped handler. -/
public theorem lookup_registerUnary_of_empty {base : Server} (empty : base.methods = #[])
    (service method : String) (handler : _root_.Grpc.UnaryHandler) :
    lookup (Hydra.Transport.Grpc.registerUnary base service method handler)
      s!"/{service}/{method}" =
      some (.clientStream (Hydra.Transport.Grpc.oneRequest handler)) := by
  rcases base with ⟨methods, maxMsgSize⟩; cases empty
  simp [lookup, findHandler, Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream]

/-- Looking up the route of a unary handler registered on `Server.empty`
returns its `oneRequest`-wrapped handler. -/
public theorem lookup_registerUnary_empty (service method : String)
    (handler : _root_.Grpc.UnaryHandler) :
    lookup (Hydra.Transport.Grpc.registerUnary _root_.Grpc.Server.empty service method handler)
      s!"/{service}/{method}" =
      some (.clientStream (Hydra.Transport.Grpc.oneRequest handler)) :=
  lookup_registerUnary_of_empty rfl service method handler

/-- An invocation of the client-stream method selected by `lookup` on `server`. -/
@[expose] public def Ran (server : Server) (routePath : String) (messages : Array ByteArray)
    (payload : ByteArray) (status : _root_.Grpc.Status) (s t : Token) : Prop :=
  ∃ handle, lookup server routePath = some (.clientStream handle) ∧
    handle messages s = .ok (payload, status) t

/-- Under unique route paths, `Ran` at a registered client-stream entry reduces
to invoking that entry's handler directly. -/
public theorem Ran.of_unique {server : Server} (unique : Unique server)
    {service method : String} {handle : _root_.Grpc.Stream.ClientStreamHandler}
    (installed : (⟨service, method, .clientStream handle⟩ : ServiceMethod) ∈ server.methods)
    {messages : Array ByteArray} {payload : ByteArray} {status : _root_.Grpc.Status}
    {s t : Token} :
    Ran server s!"/{service}/{method}" messages payload status s t ↔
      handle messages s = .ok (payload, status) t := by
  have found := Unique.resolves unique installed; unfold path at found; dsimp only at found
  simp only [Ran, found, Option.some.injEq, MethodHandler.clientStream.injEq, exists_eq_left']

/-- On a server with unique paths and a `registerUnary`-wrapped entry, an OK
`Ran` invocation reduces to a singleton request passed to `handle`. -/
public theorem Ran.ok_iff_oneRequest {server : Server} (unique : Unique server)
    {service method : String} {handle : _root_.Grpc.UnaryHandler}
    (installed : (⟨service, method, .clientStream (Hydra.Transport.Grpc.oneRequest handle)⟩ :
      ServiceMethod) ∈ server.methods)
    {messages : Array ByteArray} {payload : ByteArray} {status : _root_.Grpc.Status}
    {s t : Token} :
    (Ran server s!"/{service}/{method}" messages payload status s t ∧ status.code = .ok) ↔
      (∃ bytes, messages = #[bytes] ∧ handle bytes s = .ok (payload, status) t ∧
        status.code = .ok) := by
  rw [Ran.of_unique unique installed]
  exact ⟨fun ⟨run, good⟩ => let ⟨b, h, r⟩ := oneRequest_ok run good; ⟨b, h, r, good⟩,
    fun ⟨_, h, r, good⟩ => ⟨h ▸ r, good⟩⟩

/-- Register a list of `(service, method, handler)` unary endpoints on `base`. -/
@[expose] public def registerUnaryList (base : Server)
    (entries : List (String × String × _root_.Grpc.UnaryHandler)) : Server :=
  entries.foldl (fun server (service, method, handler) =>
    Hydra.Transport.Grpc.registerUnary server service method handler) base

private theorem mem_registerUnaryList_base (base : Server)
    (entries : List (String × String × _root_.Grpc.UnaryHandler))
    {m : ServiceMethod} (hm : m ∈ base.methods) :
    m ∈ (registerUnaryList base entries).methods := by
  induction entries generalizing base with
  | nil => exact hm
  | cons _ _ ih =>
    apply ih; simp only [Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream]
    exact Array.mem_push.mpr (.inl hm)

private theorem mem_registerUnaryList (base : Server)
    (entries : List (String × String × _root_.Grpc.UnaryHandler))
    {service method : String} {handler : _root_.Grpc.UnaryHandler}
    (hmem : (service, method, handler) ∈ entries) :
    (⟨service, method, .clientStream (Hydra.Transport.Grpc.oneRequest handler)⟩ :
      ServiceMethod) ∈ (registerUnaryList base entries).methods := by
  induction entries generalizing base with
  | nil => cases hmem
  | cons _ tail ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact mem_registerUnaryList_base _ tail (Array.mem_push.mpr (.inr rfl))
    · exact ih _ htail

private theorem unique_registerUnaryList_aux (base : Server)
    (entries : List (String × String × _root_.Grpc.UnaryHandler))
    (distinct : (base.methods.toList.map path ++ entries.map fun e => s!"/{e.1}/{e.2.1}").Nodup) :
    Unique (registerUnaryList base entries) := by
  induction entries generalizing base with
  | nil => change Unique base; simpa [Unique] using distinct
  | cons head tail ih =>
    apply ih
    have eqList :
        (Hydra.Transport.Grpc.registerUnary base head.1 head.2.1 head.2.2).methods.toList.map path ++
          tail.map (fun e => s!"/{e.1}/{e.2.1}") =
        base.methods.toList.map path ++ (s!"/{head.1}/{head.2.1}" :: tail.map (fun e => s!"/{e.1}/{e.2.1}")) := by
      simp [Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream,
        Array.toList_push, path, List.append_assoc]
    rw [eqList]; exact distinct

/-- Registering a list of `(service, method, handler)` entries with pairwise
distinct rendered paths onto a server with no prior methods yields `Unique`
routing and every entry resolves via `lookup`. -/
private theorem unique_registerUnary_list_of_empty {base : Server} (empty : base.methods = #[])
    (entries : List (String × String × _root_.Grpc.UnaryHandler))
    (distinct : (entries.map fun e => s!"/{e.1}/{e.2.1}").Nodup) :
    let server := registerUnaryList base entries
    Unique server ∧
    ∀ service method handler, (service, method, handler) ∈ entries →
      lookup server s!"/{service}/{method}" =
        some (.clientStream (Hydra.Transport.Grpc.oneRequest handler)) := by
  have uniq := unique_registerUnaryList_aux base entries (by simpa [empty] using distinct)
  refine ⟨uniq, fun _ _ _ hmem => ?_⟩
  have found := Unique.resolves uniq (mem_registerUnaryList base entries hmem)
  unfold path at found; exact found

/-- Registering a list of `(service, method, handler)` entries with pairwise
distinct rendered paths onto `_root_.Grpc.Server.empty` yields `Unique` routing
and every entry resolves via `lookup`. -/
public theorem unique_registerUnary_list
    (entries : List (String × String × _root_.Grpc.UnaryHandler))
    (distinct : (entries.map fun e => s!"/{e.1}/{e.2.1}").Nodup) :
    let server := registerUnaryList _root_.Grpc.Server.empty entries
    Unique server ∧
    ∀ service method handler, (service, method, handler) ∈ entries →
      lookup server s!"/{service}/{method}" =
        some (.clientStream (Hydra.Transport.Grpc.oneRequest handler)) :=
  unique_registerUnary_list_of_empty empty_methods entries distinct

private theorem statusCode {status : _root_.Grpc.Status}
    (ok : _root_.Grpc.Metadata.statusHeaders status = _root_.Grpc.Metadata.statusHeaders .ok) :
    status.code = .ok := by
  have first : _root_.Grpc.Metadata.ascii (toString status.code.toUInt32) = _root_.Grpc.Metadata.ascii "0" := by
    have h := congrArg (fun headers => headers[0]?.map (·.value)) ok
    unfold _root_.Grpc.Metadata.statusHeaders at h; dsimp only at h
    split at h <;> split at h <;> split at h <;> exact Option.some.inj h
  cases code : status.code
  · rfl
  all_goals rw [code] at first; exact absurd first (by decide)

/-- Invert a successful buffered dispatch at half-close. The request decoder,
selected handler and response encoder are successive IO actions of this
callback. Associating this invocation with a client is a separate premise. -/
public theorem callback {server : Server} {stream : UInt32} {headers : Array Hpack.HeaderField}
    {wire : ByteArray} {response : H2.StreamResponse} {a b : World} {target : String}
    {handler : _root_.Grpc.Stream.ClientStreamHandler}
    (path : requestPath headers = target)
    (found : lookup server target = some (.clientStream handler))
    (run : server.handlerFor none false stream headers wire true false a = .ok response b)
    (ok : response.trailers = _root_.Grpc.Metadata.statusHeaders .ok) :
    ∃ messages payload status entered exited reqAlg respAlg,
      _root_.Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray wire) true reqAlg server.maxMsgSize
        a = .ok (.ok messages) entered ∧
      handler messages entered = .ok (payload, status) exited ∧ status.code = .ok ∧
      _root_.Grpc.Message.encodeIO payload respAlg exited = .ok response.body b ∧
      response.finished = true := by
  unfold lookup at found
  simp only [_root_.Grpc.Server.handlerFor, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨fields, t, parsed, rest⟩ := EIO.bind_ok run
  have selected : fields.1 = requestPath headers ∧ a = t := by
    clear run rest ok path found; unfold requestPath; rw [← Array.forIn_toList] at parsed
    generalize headers.toList = xs at *
    generalize init : ("", "", "", "identity", "identity") = initial at parsed
    rw [show "" = initial.1 from congrArg Prod.fst init]; clear init
    induction xs generalizing initial a with
    | nil => rw [List.forIn_nil] at parsed; obtain ⟨h1, h2⟩ := EIO.pure_ok parsed; exact ⟨congrArg Prod.fst h1.symm, h2⟩
    | cons x xs ih =>
      rw [List.forIn_cons] at parsed; obtain ⟨step, u, first, tail⟩ := EIO.bind_ok parsed
      rw [List.foldl_cons]; split at first
      · rename_i yes; simp only [yes, ↓reduceIte]
        (repeat' split at first) <;>
          · obtain ⟨hstep, hu⟩ := EIO.pure_ok first; subst hstep hu; dsimp only at tail
            have saved := ih _ tail; exact saved
      · rename_i no; simp only [no]
        (repeat' split at first) <;>
          · obtain ⟨hstep, hu⟩ := EIO.pure_ok first; subst hstep hu; dsimp only at tail
            have saved := ih _ tail; exact saved
  obtain ⟨selected, rfl⟩ := selected; rw [selected, path, found] at rest; dsimp only at rest
  split at rest
  · have := (EIO.pure_ok rest).1; subst this; contradiction
  cases clock : _root_.Grpc.Metadata.parseTimeoutMs fields.2.2.1 <;> rw [clock] at rest <;> dsimp only at rest
  case' some => split at rest; · have := (EIO.pure_ok rest).1; subst this; contradiction
  all_goals
    split at rest
    · have hres := (EIO.pure_ok rest).1; subst hres; dsimp only at ok; have := statusCode ok; contradiction
    obtain ⟨decoded, _, read, continuation⟩ := EIO.bind_ok rest
    cases decoded with
    | error =>
      have hres := (EIO.pure_ok continuation).1; subst hres; dsimp only at ok
      have rejected := statusCode ok; split at rejected <;> contradiction
    | ok =>
      obtain ⟨_, _, pureStep, dispatch⟩ := EIO.bind_ok continuation
      obtain ⟨hmsg, hpur⟩ := EIO.pure_ok pureStep; subst hmsg hpur
      split at dispatch
      all_goals
        obtain ⟨⟨payload, status⟩, _, handled, reply⟩ := EIO.bind_ok dispatch
        split at reply
        · rename_i failed; obtain ⟨_, _, _, h1⟩ := EIO.bind_ok reply
          have hres := (EIO.pure_ok h1).1; subst hres
          rw [statusCode (status := status) ok] at failed; contradiction
        obtain ⟨body, _, encoded, final⟩ := EIO.bind_ok reply
        obtain ⟨hres, hlast⟩ := EIO.pure_ok final; subst hres hlast
        exact ⟨_, _, _, _, _, _, _, read, handled, statusCode (status := status) ok, encoded, rfl⟩

end Hydra.Transport.Grpc.Routes

namespace Hydra.Transport.Grpc.Replay

open H2

section
local instance : DecidableEq Hpack.HeaderField := fun a b => by
  cases a; cases b; simp only [Hpack.HeaderField.mk.injEq]; exact inferInstance

local instance : DecidableEq H2.Response := fun a b => by
  cases a; cases b; simp only [H2.Response.mk.injEq]; exact inferInstance

local instance : DecidableEq StreamResponse := fun a b => by
  cases a; cases b; simp only [StreamResponse.mk.injEq]; exact inferInstance

local instance (c : Capture) : Decidable c.Waiting := by unfold Capture.Waiting; infer_instance

/-- An accepted recording gives both directions of frame replay and
an intact response, including trailers and compressed payload. -/
public theorem checked {peer c wire} (ok : check peer c wire) :
    c.peer = peer ∧ server c.reads c.reply = some (c.prefixes.map Prod.fst, c.request, c.writes) ∧
    c.Waiting ∧
    client c.writes = some wire ∧ wire = Gzip.asResponse c.reply := by
  obtain ⟨same, request, waiting, sent, got⟩ := of_decide_eq_true ok
  exact ⟨same, request, waiting, got, Option.some.inj (got.symm.trans sent)⟩

end

end Hydra.Transport.Grpc.Replay
