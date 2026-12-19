module

import HydraFoundationProof.WP
public import HydraEvaluationRpc.Grpc
public import HydraEvaluationRpcLaws.ReportRanges.Fallback
import all HydraEvaluationApi.Journal
import all HydraEvaluationRpc.Grpc
import all HydraEvaluationRpc.Grpc.Client
import all HydraEvaluationRpcLaws.ReportRanges.Fallback
import all HydraEvaluationLaws.ReportRanges.Poll
import all HydraEvaluationLaws.ReportRanges.Refinement
import all Grpc.Server

/-! Pair qualified journal range calls at the unary payload boundary.
The callback and client can enforce different reconstruction budgets. -/

open Hydra.Evaluator.Grpc (ReadEnv ReadM ReadError)
open Hydra.Evaluator.ReportRanges (World)

section
open scoped Hydra.WP
set_option experimental.vcgen true

private theorem readM_pure_bind {α β : Type} (a : α) (k : α → ReadM β) (env : ReadEnv) :
    (Pure.pure a >>= k).run env = (k a).run env :=
  pure_bind (m := IO) (Except.ok a) (ExceptT.bindCont fun x => (k x).run env)

private theorem readM_throw_bind {α β : Type} (e : ReadError) (k : α → ReadM β) (env : ReadEnv) :
    (throw e >>= k).run env = Pure.pure (f := IO) (Except.error e) :=
  pure_bind (m := IO) (Except.error e) (ExceptT.bindCont fun x => (k x).run env)

private theorem readM_read_bind {α : Type} (k : ReadEnv → ReadM α) (env : ReadEnv) :
    (read >>= k).run env = (k env).run env :=
  pure_bind (m := IO) (Except.ok env) (ExceptT.bindCont fun x => (k x).run env)

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : World} {b : β} :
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

private theorem eio_pure_refl {ε α : Type} (a : α) (s : World) :
    (Pure.pure a : EIO ε α) s = .ok a s :=
  Hydra.WP.Triple.ok_of (by vcgen)

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem readM_bind_ok {α β : Type} {env : ReadEnv} {x : ReadM α} {k : α → ReadM β}
    {v : Except ReadError β} {s t : World}
    (ok : (x >>= k).run env s = .ok v t) :
    (∃ a m, x.run env s = .ok (.ok a) m ∧ (k a).run env m = .ok v t) ∨
      (∃ e, x.run env s = .ok (.error e) t ∧ v = .error e) := by
  obtain ⟨a, m, hx, hk⟩ := io_bind_ok.mp ok
  cases a with
  | ok a' => exact .inl ⟨a', m, hx, hk⟩
  | error e =>
    obtain ⟨rfl, rfl⟩ := eio_pure_ok hk
    exact .inr ⟨e, hx, rfl⟩

namespace Hydra.Evaluator.Grpc.Qualified

open PageWire
open ReportRanges (World Returns)

private theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {y}
    (ok : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => cases ok
  | ok a => exact ⟨a, rfl, ok⟩

private theorem extracted {kind : ReadMethod} {id : JournalAuthority.Id} {bytes echo body}
    (ok : ReadMethod.extract kind id bytes = .ok (echo, body)) :
    bytes = kind.echo id.val body ∧ body.size ≤ maxPageBytes := by
  unfold ReadMethod.extract at ok
  cases kind <;> repeat obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok
  all_goals
    simp only at ok
    split at ok
    · rename_i bound
      cases ok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bound
      exact ⟨bound.2.symm, bound.1⟩
    · cases ok

private theorem callRead_qualified {endpoint : Endpoint} {deadline : Nat} {kind : ReadMethod}
    {id : JournalAuthority.Id} {packet : ByteArray}
    (small : packet.size ≤ maxRequestBytes) :
    callRead endpoint deadline kind (some id) packet =
      (readUnary endpoint deadline kind.qualified (ReadMethod.wrap kind id.val packet)
          (maxPageBytes + kind.allowance) >>=
        ExceptT.bindCont fun bs =>
          Pure.pure (f := IO) ((ReadMethod.extract kind id bs).mapError ReadError.invalidReply)) := by
  unfold callRead callReadM
  rw [ite_eq_right (Nat.not_lt_of_le small)]
  dsimp only
  rw [readM_read_bind]
  dsimp only [ReaderT.run, liftInvalidReply, liftReadIO, ExceptT.mk]
  change (ExceptT.run (ReaderT.run (readUnaryM kind.qualified (ReadMethod.wrap kind id.val packet)
      (maxPageBytes + kind.allowance)) { endpoint := endpoint, deadline := deadline, authority := some id }) >>=
    ExceptT.bindCont fun bs =>
      Pure.pure (f := IO) ((ReadMethod.extract kind id bs).mapError ReadError.invalidReply)) = _
  rw [show ExceptT.run (ReaderT.run (readUnaryM kind.qualified (ReadMethod.wrap kind id.val packet)
      (maxPageBytes + kind.allowance)) { endpoint := endpoint, deadline := deadline, authority := some id }) =
      readUnary endpoint deadline kind.qualified (ReadMethod.wrap kind id.val packet)
        (maxPageBytes + kind.allowance) from by
    unfold readUnary readUnaryM
    rw [readM_read_bind, readM_read_bind]
    rfl]

/-- Qualified success fixes the unary payload, request and IO boundary,
independently of the method's inner codec. -/
public theorem received {endpoint : Endpoint} {deadline : Nat} {kind : ReadMethod}
    {id : JournalAuthority.Id} {packet body : ByteArray} {echo : Option String} {s t : World}
    (call : Returns (callRead endpoint deadline kind (some id) packet) s (.ok (echo, body)) t) :
    Returns (readUnary endpoint deadline kind.qualified (ReadMethod.wrap kind id.val packet)
      (maxPageBytes + kind.allowance)) s (.ok (kind.echo id.val body)) t := by
  unfold Returns at call
  by_cases hbig : maxRequestBytes < packet.size
  · unfold callRead callReadM at call
    rw [ite_eq_left (by simp [hbig]), readM_throw_bind] at call
    cases (eio_pure_ok call).1
  · rw [callRead_qualified (Nat.le_of_not_lt hbig)] at call
    obtain ⟨reply, w, unary, done⟩ := io_bind_ok.mp call
    cases reply with
    | error => cases (eio_pure_ok done).1
    | ok bs =>
      dsimp only [ExceptT.bindCont] at done
      cases h : ReadMethod.extract kind id bs with
      | error =>
        simp [h, Except.mapError] at done
        cases (eio_pure_ok done).1
      | ok pair =>
        simp [h, Except.mapError] at done
        obtain ⟨hp, rfl⟩ := eio_pure_ok done
        cases hp
        rw [(extracted h).1] at unary
        exact unary

/-- The newly installed qualified handler answered this singleton packet. -/
public def Served (listener : _root_.Grpc.Server) (kind : ReadMethod) (packet bytes : ByteArray)
    (before after : World) : Prop :=
  ∃ handler, listener.methods.back? = some ⟨service, kind.qualified, .clientStream handler⟩ ∧
    handler #[packet] before = .ok (bytes, .ok) after

/-- Strip the authority wrapper without assuming the inner reader succeeded. -/
public theorem invoked {base : _root_.Grpc.Server} {kind : ReadMethod} {server id : JournalAuthority.Id}
    {handle : _root_.Grpc.UnaryHandler} {packet bytes body : ByteArray} {before after : World}
    (served : Served (registerRead base kind (some server) handle) kind packet bytes before after)
    (envelope : kind.unwrap packet = .ok (id.val, body)) :
    server = id ∧ ∃ reply, handle body before = .ok (reply, .ok) after ∧
      bytes = kind.echo id.val reply := by
  obtain ⟨handler, installed, run⟩ := served
  delta registerRead at installed
  change (Array.push (_ : Array _root_.Grpc.ServiceMethod) _).back? = _ at installed
  rw [Array.back?_push] at installed
  cases installed
  change ((if _ then _ else _) : IO _) before = _ at run
  split at run
  · cases (eio_pure_ok run).1
  erw [envelope] at run
  simp only at run
  split at run
  case isFalse => cases (eio_pure_ok run).1
  rename_i authority
  have same : server = id := Subtype.ext (beq_iff_eq.mp authority)
  subst server
  obtain ⟨⟨reply, status⟩, t, answer, returned⟩ := io_bind_ok.mp run
  change ((if _ then _ else _) : IO _) t = _ at returned
  split at returned
  · obtain ⟨hp, rfl⟩ := eio_pure_ok returned
    cases hp
    exact ⟨rfl, reply, answer, rfl⟩
  cases (eio_pure_ok returned).1
  contradiction

/-- Pair one qualified request with its callback. The inner codec must
preserve this request and distinguish the validated slices in this reply. -/
public def PairedSlice {α : Type} (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (kind : ReadMethod) (request : ByteArray) (listener : _root_.Grpc.Server)
    (requestOk : Prop) (encode : α → ByteArray) (validate : Nat → α → Except String Unit)
    (clientBudget serverBudget : Nat) : Prop :=
  let packet := ReadMethod.wrap kind id.val request
  ∀ s t bytes, Returns (readUnary endpoint deadline kind.qualified packet (maxPageBytes + kind.allowance))
      s (.ok bytes) t →
    (∃ a b, Served listener kind packet bytes a b) ∧
    kind.unwrap packet = .ok (id.val, request) ∧ requestOk ∧
    ∀ client provider,
      validate clientBudget client = .ok () → validate serverBudget provider = .ok () →
      bytes = kind.echo id.val (encode client) → bytes = kind.echo id.val (encode provider) →
      client = provider

/-- A canonical, validated client slice determines which validated reply
the paired handler could have encoded. Recover the handler's IO boundaries. -/
public theorem PairedSlice.invocation {α : Type} {endpoint : Endpoint} {deadline : Nat}
    {server id : JournalAuthority.Id} {kind : ReadMethod} {request : ByteArray}
    {base : _root_.Grpc.Server} {handle : _root_.Grpc.UnaryHandler} {requestOk : Prop}
    {encode : α → ByteArray} {validate : Nat → α → Except String Unit}
    {clientBudget serverBudget : Nat} {s t : World} {echo : Option String} {client : α}
    (paired : PairedSlice endpoint deadline id kind request (registerRead base kind (some server) handle)
      requestOk encode validate clientBudget serverBudget)
    (call : Returns (callRead endpoint deadline kind (some id) request) s (.ok (echo, encode client)) t)
    (valid : validate clientBudget client = .ok ()) :
    server = id ∧ requestOk ∧ ∃ a b reply, handle request a = .ok (reply, .ok) b ∧
      ∀ provider, validate serverBudget provider = .ok () → reply = encode provider → client = provider := by
  obtain ⟨⟨a, b, served⟩, envelope, decoded, unique⟩ := paired _ _ _ (received call)
  obtain ⟨same, reply, answer, encoded⟩ := invoked served envelope
  refine ⟨same, decoded, a, b, reply, answer, ?_⟩
  rintro provider checked rfl
  exact unique _ _ valid checked rfl encoded

private theorem readerResult {α : Type} (op : IO α) {s t : World} {r : Except IO.Error α}
    (got : (liftM op.toBaseIO : IO (Except IO.Error α)) s = .ok r t) :
    (∃ e, r = .error e) ∨ ∃ v, r = .ok v ∧ op s = .ok v t := by
  apply Hydra.WP.Triple.of_ok got
  vcgen
  all_goals grind

private theorem lift_toBaseIO_ok {α : Type} {op : IO α} {a : α} {s t : World}
    (h : op s = .ok a t) : (liftM op.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok a) t := by
  apply Hydra.WP.Triple.ok_of
  vcgen
  all_goals (rw [h] at *; simp_all)

private theorem lift_toBaseIO_error {α : Type} {op : IO α} {e : IO.Error} {s t : World}
    (h : op s = .error e t) : (liftM op.toBaseIO : IO (Except IO.Error α)) s = .ok (.error e) t := by
  apply Hydra.WP.Triple.ok_of
  vcgen
  all_goals (rw [h] at *; simp_all)

private theorem checkedReply (check : Except String Unit) (encoded : ByteArray) (tooLarge : String)
    {reply : ByteArray} {s t : World}
    (sent : (do
      if let .error message := check then
        return (ByteArray.empty, _root_.Grpc.Status.internal message)
      if encoded.size > maxPageBytes then
        return (ByteArray.empty, _root_.Grpc.Status.resourceExhausted tooLarge)
      return (encoded, _root_.Grpc.Status.ok) : IO _) s = .ok (reply, .ok) t) :
    check = .ok () ∧ reply = encoded ∧ s = t := by
  cases check with
  | error =>
    simp only at sent
    cases (eio_pure_ok sent).1
  | ok =>
    simp only at sent
    split at sent
    · cases (eio_pure_ok sent).1
    · obtain ⟨hp, rfl⟩ := eio_pure_ok sent
      cases hp
      exact ⟨rfl, rfl, rfl⟩

public theorem associated {Req Header Seal : Type} {endpoint : Endpoint} {deadline : Nat}
    {server id : JournalAuthority.Id} {kind : ReadMethod} {request payload : ByteArray}
    {base listener : _root_.Grpc.Server} {requestTooLarge readFailed notFound tooLarge rangeTooLarge : String}
    {decodeRequest : ByteArray → Except String Req}
    {readChunk : Req → IO (Journal.BlobChunkResult Header Seal)}
    {validateServer : Req → Journal.BlobChunk Header Seal → Except String Unit}
    {validateClient : Nat → Journal.BlobChunk Header Seal → Except String Unit}
    {encode : Journal.BlobChunk Header Seal → ByteArray}
    {req : Req} {clientBudget serverBudget : Nat}
    {s t : World} {echo : Option String} {c : Journal.BlobChunk Header Seal}
    (paired : PairedSlice endpoint deadline id kind request listener
      (decodeRequest request = .ok req) encode validateClient clientBudget serverBudget)
    (installed : listener = registerBlobChunks base kind (some server) requestTooLarge readFailed
      notFound tooLarge rangeTooLarge decodeRequest readChunk validateServer encode)
    (agree : ∀ raw, validateClient serverBudget raw = validateServer req raw)
    (call : Returns (callRead endpoint deadline kind (some id) request) s (.ok (echo, payload)) t)
    (valid : validateClient clientBudget c = .ok ())
    (encoded : encode c = payload) :
    server = id ∧ validateClient serverBudget c = .ok () ∧
      ∃ a b, Returns (readChunk req) a (.chunk c) b := by
  subst installed
  subst encoded
  obtain ⟨same, requestOk, a, b, reply, answer, unique⟩ := paired.invocation call valid
  split at answer
  · cases (eio_pure_ok answer).1
  erw [requestOk] at answer
  simp only at answer
  obtain ⟨result, u, got, sent⟩ := io_bind_ok.mp answer
  rcases readerResult (readChunk req) got with ⟨_, rfl⟩ | ⟨found, rfl, h⟩
  · cases (eio_pure_ok sent).1
  · cases found with
    | absent | tooLarge => cases (eio_pure_ok sent).1
    | chunk raw =>
      simp only at sent
      obtain ⟨checked, rfl, sameState⟩ := checkedReply
        (validateServer req raw) (encode raw) rangeTooLarge sent
      rw [← agree raw] at checked
      subst u
      have eq := unique _ checked rfl
      subst raw
      exact ⟨same, checked, a, b, h⟩

public theorem pull_ok {Header ε α : Type}
    {exhausted : ε} {step : Journal.PullSession Header → IO (Except ε (Sum (Journal.PullSession Header) α))}
    {P : Nat → Journal.PullSession Header → World → Prop}
    {n : Nat} {s : Journal.PullSession Header} {a b : World} {res : α}
    (run : (Journal.PullSession.pull.go exhausted step n s) a = .ok (.ok res) b)
    (onDone : ∀ m cur u, step cur u = .ok (.ok (.inr res)) b → P (m + 1) cur u)
    (onNext : ∀ m cur u v next, step cur u = .ok (.ok (.inl next)) v → P m next v → P (m + 1) cur u) :
    P n s a := by
  induction n generalizing s a with
  | zero =>
    unfold Journal.PullSession.pull.go at run
    cases (eio_pure_ok run).1
  | succ m ih =>
    unfold Journal.PullSession.pull.go at run
    obtain ⟨stepRes, u, hStep, rest⟩ := io_bind_ok.mp run
    rcases stepRes with failure | ⟨next | done⟩
    · cases (eio_pure_ok rest).1
    · exact onNext m s a u next hStep (ih rest)
    · obtain ⟨hr, rfl⟩ := eio_pure_ok rest
      cases hr
      exact onDone m s a hStep

public theorem pull_error {Header ε α : Type}
    {exhausted e : ε} {step : Journal.PullSession Header → IO (Except ε (Sum (Journal.PullSession Header) α))}
    {n : Nat} {s : Journal.PullSession Header} {a b : World}
    (positive : 0 < n)
    (err : step s a = .ok (.error e) b) :
    (Journal.PullSession.pull.go exhausted step n s) a = .ok (.error e) b := by
  cases n with
  | zero => cases positive
  | succ m =>
    unfold Journal.PullSession.pull.go
    exact io_bind_ok.mpr ⟨_, _, err, eio_pure_refl _ _⟩

public theorem pull_step_ok {Header ε α : Type}
    {exhausted : ε} {step : Journal.PullSession Header → IO (Except ε (Sum (Journal.PullSession Header) α))}
    {n : Nat} {s next : Journal.PullSession Header} {a u b : World} {res : Except ε α}
    (nextStep : step s a = .ok (.ok (.inl next)) u)
    (tail : (Journal.PullSession.pull.go exhausted step n next) u = .ok res b) :
    (Journal.PullSession.pull.go exhausted step (n + 1) s) a = .ok res b := by
  unfold Journal.PullSession.pull.go
  exact io_bind_ok.mpr ⟨_, _, nextStep, tail⟩

-- checkedReply/readerResult moved above `associated`

end Hydra.Evaluator.Grpc.Qualified

namespace Hydra.Evaluator.Grpc.Chunk

open PageWire
open ReportRanges (World Fragment Returns)

variable {endpoint : Endpoint} {deadline ordinal offset clientBudget serverBudget : Nat}
  {attempt : Journal.Attempt} {id server : JournalAuthority.Id} {s t a b : World}
  {bytes : ByteArray} {f : Fragment}
  {base : _root_.Grpc.Server} {reader : Journal.ReportChunks ByteArray ByteArray}

private def body (attempt : Journal.Attempt) (ordinal offset : Nat) : ByteArray :=
  hydra_evaluator_v1.ReportChunkRequest.encode ⟨toString attempt.invocation, toString attempt.number,
    toString ordinal, toString offset, maxChunkBytes.toUInt32⟩

/-- The qualified request uses the client's full chunk limit, including at the last offset. -/
public def request (id : JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal offset : Nat) : ByteArray :=
  ReadMethod.wrap .chunk id.val (body attempt ordinal offset)

/-- An OK reply at this client's unary call, after deframing. -/
public def Received (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (ordinal offset : Nat) (s t : World) (bytes : ByteArray) : Prop :=
  Returns (readUnary endpoint deadline ReadMethod.chunk.qualified (request id attempt ordinal offset)
    (maxPageBytes + ReadMethod.chunk.allowance)) s (.ok bytes) t

/-- OK from the qualified method installed by registerChunks on the exact singleton request. -/
public def Served (base : _root_.Grpc.Server) (reader : Journal.ReportChunks ByteArray ByteArray)
    (server : JournalAuthority.Id) (serverBudget : Nat) (packet bytes : ByteArray) (a b : World) : Prop :=
  Qualified.Served (registerChunks base reader (some server) serverBudget) .chunk packet bytes a b

/-- Decoding the submitted request at the server's configured budget. -/
public def RequestCodec (id : JournalAuthority.Id) (attempt : Journal.Attempt)
    (ordinal offset serverBudget : Nat) : Prop :=
  ReadMethod.chunk.unwrap (request id attempt ordinal offset) = .ok (id.val, body attempt ordinal offset) ∧
  decodeChunkRequest (body attempt ordinal offset) serverBudget = .ok (attempt, ordinal, offset, maxChunkBytes)

/-- The registered handler actually reads the requested ordinal and offset, checks
the resulting chunk and sends precisely its qualified encoding. -/
public theorem recorded
    (served : Served base reader server serverBudget (request id attempt ordinal offset) bytes a b)
    (codec : RequestCodec id attempt ordinal offset serverBudget) :
    server = id ∧ ∃ raw,
      reader attempt ordinal offset maxChunkBytes maxMetadataBytes a = .ok (.chunk raw) b ∧
      raw.size ≤ serverBudget ∧ validateChunk attempt ordinal offset maxChunkBytes raw serverBudget = .ok () ∧
      bytes = ReadMethod.chunk.echo id.val (encodeChunk raw) := by
  unfold Served registerChunks at served
  obtain ⟨same, reply, answer, rfl⟩ := Qualified.invoked served codec.1
  subst server
  split at answer
  · cases (eio_pure_ok answer).1
  erw [codec.2] at answer
  simp only at answer
  obtain ⟨result, u, got, sent⟩ := io_bind_ok.mp answer
  rcases Qualified.readerResult (reader attempt ordinal offset maxChunkBytes maxMetadataBytes) got with
    ⟨_, rfl⟩ | ⟨found, rfl, h⟩
  · cases (eio_pure_ok sent).1
  · cases found with
    | absent | metadataTooLarge => cases (eio_pure_ok sent).1
    | chunk raw =>
      simp only at sent
      split at sent
      · cases (eio_pure_ok sent).1
      rename_i size
      obtain ⟨valid, rfl, sameState⟩ := Qualified.checkedReply
        (validateChunk attempt ordinal offset maxChunkBytes raw serverBudget)
        (encodeChunk raw) "chunk reply is too large" sent
      subst u
      exact ⟨rfl, _, h, Nat.le_of_not_gt size, valid, rfl⟩

private theorem validated {chunk : BytesChunk}
    (ok : decodeChunk attempt ordinal offset maxChunkBytes bytes clientBudget = .ok chunk) :
    validateChunk attempt ordinal offset maxChunkBytes chunk clientBudget = .ok () := by
  unfold decodeChunk at ok
  repeat obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok
  simp only at ok
  split at ok <;> repeat obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok
  all_goals cases ok; assumption

variable {read : Nat → IO (Except ReadError Fragment)}

/-- Each successful native fragment read has an actual qualified unary
response with exactly this encoded chunk at the same IO cut. -/
public theorem received
    (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget)
    (ok : Returns (read offset) s (.ok f) t) :
    validateChunk attempt ordinal offset maxChunkBytes f.chunk clientBudget = .ok () ∧
    Received endpoint deadline id attempt ordinal offset s t
      (ReadMethod.chunk.echo id.val (encodeChunk f.chunk)) := by
  rw [client] at ok
  unfold Returns readChunk readChunkM at ok
  dsimp only at ok
  rw [readM_read_bind] at ok
  obtain ⟨response, u, call, next⟩ := io_bind_ok.mp ok
  cases response with
  | error => cases (eio_pure_ok next).1
  | ok pair =>
    obtain ⟨echo, payload⟩ := pair
    dsimp only [ExceptT.bindCont] at next
    cases h : decodeChunk attempt ordinal offset maxChunkBytes payload clientBudget <;> rw [h] at next
    · unfold liftInvalidReply liftReadIO at next
      rcases readM_bind_ok next with ⟨_, _, h2, _⟩ | ⟨e, h2, hErr⟩
      · cases (eio_pure_ok h2).1
      · cases hErr
    · rename_i chunk
      unfold liftInvalidReply liftReadIO at next
      rcases readM_bind_ok next with ⟨chunk', u2, h2, hDone⟩ | ⟨e, h2, _⟩
      · obtain ⟨h2eq, rfl⟩ := eio_pure_ok h2
        cases h2eq
        by_cases hCan : ((some id).isSome && encodeChunk chunk != payload) = true
        · simp only [hCan, ↓reduceIte] at hDone
          rcases readM_bind_ok hDone with ⟨_, _, h3, _⟩ | ⟨e, h3, hErr⟩
          · cases (eio_pure_ok h3).1
          · cases hErr
        · simp only [hCan, Bool.false_eq_true, ↓reduceIte] at hDone
          obtain ⟨hd, rfl⟩ := eio_pure_ok hDone
          cases hd
          refine ⟨validated h, ?_⟩
          simp at hCan
          change callRead endpoint deadline .chunk (some id) (body attempt ordinal offset) s = _ at call
          rw [hCan]
          exact Qualified.received call
      · cases (eio_pure_ok h2).1

private theorem fits {chunk : BytesChunk}
    (valid : validateChunk attempt ordinal offset maxChunkBytes chunk clientBudget = .ok ()) :
    chunk.size ≤ clientBudget := by
  unfold validateChunk validateRangePosition validRangeSlice at valid
  simp only at valid
  split at valid
  case isFalse => cases valid
  split at valid
  · rename_i checks
    simp at checks
    exact checks.1
  · cases valid

/-- Codec premise for this payload only. Among chunks accepted under the
respective budgets there is no collision of the qualified encodings. -/
public def Unique (id : JournalAuthority.Id) (attempt : Journal.Attempt)
    (ordinal offset clientBudget serverBudget : Nat) (bytes : ByteArray) : Prop :=
  ∀ client provider,
    validateChunk attempt ordinal offset maxChunkBytes client clientBudget = .ok () →
    validateChunk attempt ordinal offset maxChunkBytes provider serverBudget = .ok () →
    bytes = ReadMethod.chunk.echo id.val (encodeChunk client) →
    bytes = ReadMethod.chunk.echo id.val (encodeChunk provider) →
    client = provider

/-- Match every successful unary reply for these coordinates to an
invocation of the registered handler on the exact request. This includes
replies the client might later reject. No decoded fragment or storage
result is assumed. -/
public def Paired (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (ordinal clientBudget : Nat)
    (base : _root_.Grpc.Server) (reader : Journal.ReportChunks ByteArray ByteArray)
    (server : JournalAuthority.Id) (serverBudget : Nat) : Prop :=
  ∀ offset s t bytes, Received endpoint deadline id attempt ordinal offset s t bytes →
    ∃ a b, Served base reader server serverBudget (request id attempt ordinal offset) bytes a b ∧
      RequestCodec id attempt ordinal offset serverBudget ∧
      Unique id attempt ordinal offset clientBudget serverBudget bytes

/-- A decoded native success corresponds to the actual callback on the
same attempt, ordinal and offset. Both budgets cover the full report. -/
public theorem associated
    (paired : Paired endpoint deadline id attempt ordinal clientBudget base reader server serverBudget)
    (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget)
    (ok : Returns (read offset) s (.ok f) t) :
    server = id ∧ f.chunk.size ≤ clientBudget ∧ f.chunk.size ≤ serverBudget ∧
      ∃ a b, Returns (reader attempt ordinal offset maxChunkBytes maxMetadataBytes) a (.chunk f.chunk) b := by
  obtain ⟨valid, call⟩ := received client ok
  obtain ⟨a, b, served, codec, unique⟩ := paired offset s t _ call
  obtain ⟨same, raw, invoked, bound, checked, reply⟩ := recorded served codec
  have eq := unique _ _ valid checked rfl reply
  subst raw
  exact ⟨same, fits valid, bound, a, b, invoked⟩

/-- Discharge the decoded delivery premise for the exact client selected
by the range fallback. A retry uses the same offset and deadline. -/
public theorem delivered
    (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget)
    (paired : Paired endpoint deadline id attempt ordinal clientBudget base reader server serverBudget) :
    ReportRanges.History.Delivered (Fallback.request (some id) attempt ordinal) read reader maxMetadataBytes := by
  intro offset before fragment after ok
  exact (associated paired client ok).2.2.2

/-- Assemble the serving premise used by the restart and acknowledgement
laws. Journal fidelity is independent of payload pairing. Each successful
callback may observe a different snapshot above the same protected cut. -/
public theorem ranged {state : Hydra.AuthorityPromotion.State Remote.PageHistory.Entry}
    {limit : Nat} {u v : World} {echo : Option String} {result : BytesResult}
    (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (budget : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (trace : Fallback.Exhausted endpoint deadline (some id) attempt ordinal limit t u)
    (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget)
    (pulled : Returns (ReportRanges.pull (Fallback.request (some id) attempt ordinal)
      (Fallback.fuel clientBudget) (retryRange (some id) read) ReadError.invalidReply)
      u (.ok (echo, result)) v)
    (paired : Paired endpoint deadline id attempt ordinal clientBudget base reader server serverBudget)
    (storage : ∀ offset a chunk b,
      Returns (reader attempt ordinal offset maxChunkBytes maxMetadataBytes) a (.chunk chunk) b →
      ∃ snap, Remote.PageHistory.Served state attempt snap ∧
        ReportRanges.History.readChunk (Fallback.request (some id) attempt ordinal)
          snap.source snap.rows snap.terminal offset = some chunk) :
    server = id ∧ echo = some id.val ∧
    Fallback.Ranged state reader maxMetadataBytes endpoint id attempt ordinal limit clientBudget s v := by
  obtain ⟨_, _, _, calls, _, done, _, label, _⟩ := ReportRanges.pull_trace pulled
  refine ⟨?_, label, valid, deadline, t, u, read, echo, result, budget, trace, client, pulled,
    delivered client paired, storage⟩
  cases calls with
  | start => cases done
  | step _ _ success _ =>
    rcases Fallback.retry_success success with direct | ⟨_, _, _, _, _, _, retried⟩
    · exact (associated paired client direct).1
    · exact (associated paired client retried).1

open ReportRanges

/-- Keep occurrences, even when several fragments have equal payloads. -/
public def covering (i : Nat) (fs : List Fragment) : List Fragment :=
  fs.reverse.filter fun g => g.chunk.offset ≤ i && i < g.chunk.offset + g.chunk.bytes.size

private theorem partition {r : Request} {fs : List Fragment} {session : Session r}
    (wire : History.Delivered r read reader maxMetadataBytes)
    (calls : Calls r read s fs session t) (i : Nat) :
    if h : i < session.bytes.size then
      ∃ g, covering i fs = [g] ∧
        g.chunk.bytes[i - g.chunk.offset]? = some session.bytes[i] ∧
        ∃ u v, Returns (reader r.attempt r.ordinal g.chunk.offset r.limit maxMetadataBytes)
          u (.chunk g.chunk) v
    else covering i fs = [] := by
  induction calls with
  | start => simp [Session.start, covering]
  | @step prior next g fs before after _ _ returned accepted ih =>
    have offset := (Session.checked accepted).2.2.2.1
    have appended : next.bytes = prior.bytes ++ g.chunk.bytes := by
      unfold Session.accept at accepted
      split at accepted
      · cases accepted
        change (if prior.header.isNone then ByteArray.empty ++ prior.bytes else prior.bytes)
          ++ g.chunk.bytes = _
        simp
      · contradiction
    rw [appended]
    have add : covering i (g :: fs) = covering i fs ++
        (if prior.bytes.size ≤ i ∧ i < prior.bytes.size + g.chunk.bytes.size then [g] else []) := by
      simp [covering, List.filter_cons, offset]
    rw [add]
    by_cases old : i < prior.bytes.size
    · rw [dite_eq_left old] at ih
      rw [dite_eq_left (by simp; omega), ByteArray.getElem_append_left old,
        ite_eq_right (by omega), List.append_nil]
      exact ih
    rw [dite_eq_right old] at ih
    rw [ih, List.nil_append]
    split
    · rename_i inside
      rw [ByteArray.size_append] at inside
      rw [ite_eq_left ⟨by omega, inside⟩]
      refine ⟨g, rfl, ?_, ?_⟩
      · rw [offset, ByteArray.getElem_append_right (by omega)]
        exact getElem?_pos _ _ (by omega)
      · rw [offset]
        exact wire _ _ _ _ returned
    · rename_i outside
      rw [ByteArray.size_append] at outside
      exact ite_eq_right (by omega)

/-- A completed qualified report pull returns one installed page. Each
byte comes from exactly one accepted reply occurrence with a matching
callback. A retry can invoke the callback more than once. -/
public theorem byte_coverage {limit : Nat} {u v : World} {echo : Option String} {result : BytesResult}
    (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (budget : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (trace : Fallback.Exhausted endpoint deadline (some id) attempt ordinal limit t u)
    (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget)
    (pulled : Returns (ReportRanges.pull (Fallback.request (some id) attempt ordinal)
      (Fallback.fuel clientBudget) (retryRange (some id) read) ReadError.invalidReply)
      u (.ok (echo, result)) v)
    (paired : Paired endpoint deadline id attempt ordinal clientBudget base reader server serverBudget) :
    ∃ fs session source marker,
      Calls (Fallback.request (some id) attempt ordinal) (retryRange (some id) read) u fs session v ∧
      (readerAtAuthority endpoint id clientBudget).reader.readPage attempt ordinal limit s =
        .ok (.page ⟨attempt, source, ordinal, #[⟨ordinal, session.bytes⟩], marker⟩) v ∧
      ∀ i (h : i < session.bytes.size), ∃ g, covering i fs = [g] ∧
        g.chunk.bytes[i - g.chunk.offset]? = some session.bytes[i] ∧
        ∃ a b, Returns (reader attempt ordinal g.chunk.offset maxChunkBytes maxMetadataBytes)
          a (.chunk g.chunk) b := by
  have linked := Fallback.linked valid budget trace client pulled
  obtain ⟨fs, session, page, calls, _, done, rfl, _, _⟩ := pull_trace pulled
  unfold Session.finish at done
  split at done
  · contradiction
  split at done
  · cases done
    refine ⟨fs, session, _, _, calls, linked, fun i h => ?_⟩
    exact (dite_eq_left h).mp (partition (Fallback.retry_delivered (delivered client paired)) calls i)
  · contradiction

end Hydra.Evaluator.Grpc.Chunk

namespace Hydra.Evaluator.Grpc.OpenSource

open PageWire
open ReportRanges (World Returns)

variable {endpoint : Endpoint} {deadline ordinal offset clientBudget serverBudget : Nat}
  {attempt : Journal.Attempt} {id server : JournalAuthority.Id} {s t a b : World}
  {bytes : ByteArray} {c : Journal.OpenSourceChunk} {echo : Option String}
  {base : _root_.Grpc.Server} {reader : Journal.OpenSourceChunks}

public def body (attempt : Journal.Attempt) (ordinal offset : Nat) : ByteArray :=
  hydra_evaluator_v1.OpenSourceChunkRequest.encode ⟨toString attempt.invocation, toString attempt.number,
    toString ordinal, toString offset, maxChunkBytes.toUInt32⟩

/-- The authority envelope sent for one slice of the open source. -/
public def request (id : JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal offset : Nat) : ByteArray :=
  ReadMethod.wrap .openSource id.val (body attempt ordinal offset)

/-- The two successful operations before the open source session checks the slice. -/
public def Decoded (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (ordinal offset budget : Nat) (s t : World)
    (echo : Option String) (c : Journal.OpenSourceChunk) : Prop :=
  ∃ payload, Returns (callRead endpoint deadline .openSource (some id) (body attempt ordinal offset))
      s (.ok (echo, payload)) t ∧
    decodeOpenSourceChunk attempt ordinal offset budget payload = .ok c

/-- The exact unary observation at the client's IO boundary. -/
public def Received (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (ordinal offset : Nat) (s t : World) (bytes : ByteArray) : Prop :=
  Returns (readUnary endpoint deadline ReadMethod.openSource.qualified (request id attempt ordinal offset)
    (maxPageBytes + ReadMethod.openSource.allowance)) s (.ok bytes) t

private theorem validated
    (ok : decodeOpenSourceChunk attempt ordinal offset clientBudget bytes = .ok c) :
    validateOpenSourceChunk attempt ordinal offset maxChunkBytes clientBudget c = .ok () ∧
      encodeOpenSourceChunk c = bytes := by
  unfold decodeOpenSourceChunk at ok
  repeat obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok
  simp only at ok
  split at ok
  · rename_i canonical
    cases ok
    exact ⟨by assumption, beq_iff_eq.mp canonical⟩
  · cases ok

/-- The client received exactly this canonical open source envelope. -/
public theorem received
    (decoded : Decoded endpoint deadline id attempt ordinal offset clientBudget s t echo c) :
    validateOpenSourceChunk attempt ordinal offset maxChunkBytes clientBudget c = .ok () ∧
    Received endpoint deadline id attempt ordinal offset s t
      (ReadMethod.openSource.echo id.val (encodeOpenSourceChunk c)) := by
  obtain ⟨payload, call, ok⟩ := decoded
  obtain ⟨checked, canonical⟩ := validated ok
  refine ⟨checked, ?_⟩
  rw [canonical]
  exact Qualified.received call

/-- The last method installed for this authority handled the singleton packet. -/
public def Served (base : _root_.Grpc.Server) (reader : Journal.OpenSourceChunks)
    (server : JournalAuthority.Id) (budget : Nat) (packet bytes : ByteArray)
    (before after : World) : Prop :=
  Qualified.Served (registerOpenSourceChunks base reader (some server) budget) .openSource packet bytes before after

/-- Invert the registered callback at its actual server budget. -/
public theorem recorded {base : _root_.Grpc.Server} {reader : Journal.OpenSourceChunks}
    {server id : JournalAuthority.Id} {budget ordinal offset limit : Nat}
    {attempt : Journal.Attempt} {request body bytes : ByteArray} {before after : World}
    (served : Served base reader server budget request bytes before after)
    (envelope : ReadMethod.openSource.unwrap request = .ok (id.val, body))
    (decoded : decodeOpenSourceRequest body budget = .ok (attempt, ordinal, offset, limit)) :
    server = id ∧ ∃ raw,
      reader attempt ordinal offset limit budget before = .ok (.chunk raw) after ∧
      validateOpenSourceChunk attempt ordinal offset limit budget raw = .ok () ∧
      bytes = ReadMethod.openSource.echo id.val (encodeOpenSourceChunk raw) := by
  unfold Served registerOpenSourceChunks registerBlobChunks at served
  obtain ⟨same, reply, answer, rfl⟩ := Qualified.invoked served envelope
  subst server
  split at answer
  · cases (eio_pure_ok answer).1
  dsimp only at answer
  rw [decoded] at answer
  simp only at answer
  obtain ⟨result, u, got, sent⟩ := io_bind_ok.mp answer
  rcases Qualified.readerResult (reader attempt ordinal offset limit budget) got with ⟨_, rfl⟩ | ⟨found, rfl, h⟩
  · cases (eio_pure_ok sent).1
  · cases found with
    | absent | tooLarge => cases (eio_pure_ok sent).1
    | chunk raw =>
      dsimp only at sent
      obtain ⟨valid, rfl, sameState⟩ := Qualified.checkedReply
        (validateOpenSourceChunk attempt ordinal offset limit budget raw)
        (encodeOpenSourceChunk raw) "open source range too large" sent
      subst u
      exact ⟨rfl, _, h, valid, rfl⟩

/-- Request decoding for this packet and uniqueness among checked answers
with this exact qualified encoding. The two peers can use different budgets. -/
public def Codec (id : JournalAuthority.Id) (attempt : Journal.Attempt)
    (ordinal offset clientBudget serverBudget : Nat) (bytes : ByteArray) : Prop :=
  ReadMethod.openSource.unwrap (request id attempt ordinal offset) = .ok (id.val, body attempt ordinal offset) ∧
  decodeOpenSourceRequest (body attempt ordinal offset) serverBudget = .ok (attempt, ordinal, offset, maxChunkBytes) ∧
  ∀ client provider,
    validateOpenSourceChunk attempt ordinal offset maxChunkBytes clientBudget client = .ok () →
    validateOpenSourceChunk attempt ordinal offset maxChunkBytes serverBudget provider = .ok () →
    bytes = ReadMethod.openSource.echo id.val (encodeOpenSourceChunk client) →
    bytes = ReadMethod.openSource.echo id.val (encodeOpenSourceChunk provider) →
    client = provider

/-- Pair successful unary payloads with the installed callback, including
responses that might later fail decoding or session checks. -/
public def Paired (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (ordinal clientBudget : Nat)
    (base : _root_.Grpc.Server) (reader : Journal.OpenSourceChunks)
    (server : JournalAuthority.Id) (serverBudget : Nat) : Prop :=
  ∀ offset s t bytes, Received endpoint deadline id attempt ordinal offset s t bytes →
    ∃ a b, Served base reader server serverBudget (request id attempt ordinal offset) bytes a b ∧
      Codec id attempt ordinal offset clientBudget serverBudget bytes

private theorem fits
    (valid : validateOpenSourceChunk attempt ordinal offset maxChunkBytes clientBudget c = .ok ()) :
    c.sourceSize ≤ clientBudget := by
  unfold validateOpenSourceChunk validateBoundedRange validateRangePosition
    validSnapshot validRangeSlice at valid
  split at valid
  case isFalse => cases valid
  split at valid
  · rename_i checks
    simp at checks
    exact checks.1.2
  · cases valid

/-- One decoded slice accepted at the current prefix came from the paired
reader at that offset. Both budgets cover its entire advertised source. -/
public theorem associated
    {prior next : ReportRanges.Session ⟨some id.val, attempt, ordinal, maxChunkBytes⟩}
    (paired : Paired endpoint deadline id attempt ordinal clientBudget base reader server serverBudget)
    (decoded : Decoded endpoint deadline id attempt ordinal prior.bytes.size clientBudget s t echo c)
    (accepted : prior.accept ⟨echo, ⟨c.attempt, c.nextOrdinal, c.offset,
      ⟨c.sourceSize, c.snapshot⟩, none, c.bytes⟩⟩ = some next) :
    server = id ∧ echo = some id.val ∧ c.attempt = attempt ∧ c.nextOrdinal = ordinal ∧
      c.offset = prior.bytes.size ∧ next.bytes.size = min (prior.bytes.size + maxChunkBytes) c.sourceSize ∧
      c.sourceSize ≤ clientBudget ∧ c.sourceSize ≤ serverBudget ∧
      ∃ a b, Returns (reader attempt ordinal prior.bytes.size maxChunkBytes serverBudget) a (.chunk c) b := by
  obtain ⟨valid, call⟩ := received decoded
  obtain ⟨a, b, served, envelope, requestOk, unique⟩ := paired _ _ _ _ call
  obtain ⟨same, raw, invoked, checked, reply⟩ := recorded served envelope requestOk
  have eq := unique _ _ valid checked rfl reply
  subst raw
  obtain ⟨label, found, position, start, _, length⟩ := ReportRanges.Session.checked accepted
  exact ⟨same, label, found, position, start, length, fits valid, fits checked, a, b, invoked⟩

end Hydra.Evaluator.Grpc.OpenSource

namespace Hydra.Evaluator.Grpc.TerminalRange

open PageWire
open ReportRanges (World Returns Session)

variable {endpoint : Endpoint} {deadline count offset clientBudget serverBudget : Nat}
  {attempt : Journal.Attempt} {id server : JournalAuthority.Id} {s t : World}
  {c : Journal.TerminalChunk} {echo : Option String}
  {base : _root_.Grpc.Server} {reader : Journal.TerminalChunks}

public def body (attempt : Journal.Attempt) (count offset : Nat) : ByteArray :=
  hydra_evaluator_v1.TerminalChunkRequest.encode ⟨toString attempt.invocation, toString attempt.number,
    toString count, toString offset, maxChunkBytes.toUInt32⟩

/-- The qualified client call and terminal decoder at the current byte offset. -/
public def Decoded (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (count offset budget : Nat) (s t : World)
    (echo : Option String) (c : Journal.TerminalChunk) : Prop :=
  ∃ payload, Returns (callRead endpoint deadline .terminal (some id) (body attempt count offset))
      s (.ok (echo, payload)) t ∧
    decodeTerminalChunk attempt count offset budget payload = .ok c

/-- Match each successful qualified unary reply to the installed terminal
handler. Require request decoding and uniqueness only at this packet and reply. -/
public def Paired (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (count clientBudget : Nat)
    (base : _root_.Grpc.Server) (reader : Journal.TerminalChunks)
    (server : JournalAuthority.Id) (serverBudget : Nat) : Prop :=
  ∀ offset, Qualified.PairedSlice endpoint deadline id .terminal (body attempt count offset)
    (registerTerminalChunks base reader (some server) serverBudget)
    (decodeTerminalRequest (body attempt count offset) serverBudget = .ok (attempt, count, offset, maxChunkBytes))
    encodeTerminalChunk (validateTerminalChunk attempt count offset maxChunkBytes) clientBudget serverBudget

private theorem fits
    (valid : validateTerminalChunk attempt count offset maxChunkBytes clientBudget c = .ok ()) :
    c.sourceSize + c.outcomeSize ≤ clientBudget := by
  unfold validateTerminalChunk validateBoundedRange validateRangePosition
    validSnapshot validRangeSlice at valid
  dsimp only at valid
  split at valid
  case isFalse => cases valid
  split at valid
  · rename_i checks
    simp at checks
    exact checks.1.2
  · cases valid

/-- The terminal reader returned this exact slice at the requested report
count. Both budgets cover the combined source and outcome. -/
public theorem associated
    (paired : Paired endpoint deadline id attempt count clientBudget base reader server serverBudget)
    (decoded : Decoded endpoint deadline id attempt count offset clientBudget s t echo c) :
    server = id ∧ c.sourceSize + c.outcomeSize ≤ clientBudget ∧
      c.sourceSize + c.outcomeSize ≤ serverBudget ∧
      ∃ a b, Returns (reader attempt count offset maxChunkBytes serverBudget) a (.chunk c) b := by
  obtain ⟨payload, call, ok⟩ := decoded
  have result : validateTerminalChunk attempt count offset maxChunkBytes clientBudget c = .ok () ∧
      encodeTerminalChunk c = payload := by
    unfold decodeTerminalChunk at ok
    repeat obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok
    simp only at ok
    split at ok
    · rename_i canonical
      cases ok
      exact ⟨by assumption, beq_iff_eq.mp canonical⟩
    · cases ok
  obtain ⟨valid, canonical⟩ := result
  obtain ⟨same, checked, invoked⟩ := Qualified.associated
    (listener := registerTerminalChunks base reader (some server) serverBudget)
    (decodeRequest := (decodeTerminalRequest · serverBudget))
    (req := (attempt, count, offset, maxChunkBytes))
    (paired offset) rfl (fun _ => rfl) call valid canonical
  exact ⟨same, fits valid, fits checked, invoked⟩

/-- At the final accepted slice, use the retained bytes and their split
to identify the source and outcome extracted by the client. -/
public theorem completed
    {prior next : Session ⟨some id.val, attempt, count, maxChunkBytes⟩}
    {source outcome : ByteArray}
    (paired : Paired endpoint deadline id attempt count clientBudget base reader server serverBudget)
    (decoded : Decoded endpoint deadline id attempt count prior.bytes.size clientBudget s t echo c)
    (accepted : prior.accept ⟨echo, ⟨c.attempt, c.reportCount, c.offset,
      ⟨c.sourceSize + c.outcomeSize, c.snapshot⟩, none, c.bytes⟩⟩ = some next)
    (done : next.bytes.size = c.sourceSize + c.outcomeSize)
    (prefixOk : prior.bytes = (source ++ outcome).extract 0 prior.bytes.size)
    (storage : ∀ a b raw,
      Returns (reader attempt count prior.bytes.size maxChunkBytes serverBudget) a (.chunk raw) b →
      raw.sourceSize = source.size ∧ raw.outcomeSize = outcome.size ∧
      raw.bytes = (source ++ outcome).extract prior.bytes.size (prior.bytes.size + maxChunkBytes)) :
    server = id ∧ echo = some id.val ∧
      next.bytes.extract 0 c.sourceSize = source ∧
      next.bytes.extract c.sourceSize (c.sourceSize + c.outcomeSize) = outcome := by
  obtain ⟨same, _, _, a, b, read⟩ := associated paired decoded
  obtain ⟨src, out, slice⟩ := storage a b c read
  obtain ⟨label, _, _, _, _, length⟩ := ReportRanges.Session.checked accepted
  have append : next.bytes = prior.bytes ++ c.bytes := by
    unfold ReportRanges.Session.accept at accepted
    split at accepted
    · cases accepted
      split
      · change ByteArray.empty ++ prior.bytes ++ c.bytes = _
        simp
      · rfl
    · contradiction
  rw [append, Journal.append_report_chunk_preserves_prefix _ _ _ _ _ prefixOk slice]
  have enough : (source ++ outcome).size ≤ prior.bytes.size + maxChunkBytes := by
    rw [ByteArray.size_append, ← src, ← out]
    change c.sourceSize + c.outcomeSize ≤ prior.bytes.size + maxChunkBytes
    rw [← done, length]
    exact Nat.min_le_left _ _
  have full {data : ByteArray} {n : Nat} (bound : data.size ≤ n) : data.extract 0 n = data := by
    ext1
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by simpa [← ByteArray.size_data] using bound)
  rw [full enough]
  change server = id ∧ echo = some id.val ∧
    (source ++ outcome).extract 0 (Journal.BlobChunk.sourceSize c) = source ∧
    (source ++ outcome).extract (Journal.BlobChunk.sourceSize c)
      (Journal.BlobChunk.sourceSize c + Journal.BlobChunk.outcomeSize c) = outcome
  rw [src, out]
  exact ⟨same, label, ByteArray.extract_append_eq_left rfl, ByteArray.extract_append_eq_right rfl rfl⟩

private theorem positive (budget : Nat) : 0 < rangeFuel budget := by
  unfold rangeFuel
  exact Nat.le_max_left _ _

variable {refused rpc : _root_.Grpc.Status} {u : World}
  {result : Except ReadError (Option String × BytesResult)}

private theorem ioStep {α β : Type} {x : IO α} {k : α → IO β} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := io_bind_ok

/-- At offset zero only NOT_FOUND runs the open-source fallback. A missing
method restores the earlier refusal. Other statuses survive unchanged. -/
public theorem first_status
    (small : (body attempt count 0).size ≤ maxRequestBytes)
    (unary : Returns (readUnary endpoint deadline ReadMethod.terminal.qualified
      (ReadMethod.wrap .terminal id.val (body attempt count 0)) (maxPageBytes + ReadMethod.terminal.allowance))
      s (.error (.status rpc)) t)
    (next : Returns (if rpc.code == .notFound then
        readOpenSource endpoint deadline attempt count (some id) clientBudget rpc
      else pure (.error (.status (if rpc.code == .unimplemented then refused else rpc)))) t result u) :
    Returns (readTerminal endpoint deadline attempt count (some id) clientBudget refused) s result u := by
  have call : Returns (callRead endpoint deadline .terminal (some id) (body attempt count 0))
      s (.error (.status rpc)) t := by
    unfold Returns
    rw [Qualified.callRead_qualified small]
    exact io_bind_ok.mpr ⟨_, _, unary, eio_pure_refl _ _⟩
  have pos : 0 < rangeFuel clientBudget := positive clientBudget
  unfold Returns readTerminal Journal.PullSession.pull
  cases hfuel : rangeFuel clientBudget with
  | zero => rw [hfuel] at pos; cases pos
  | succ m =>
    unfold Journal.PullSession.pull.go readTerminalStep
    refine ioStep.mpr ⟨result.map Sum.inr, u, ioStep.mpr ⟨_, _, call, ?_⟩, ?_⟩
    · simp only [Journal.PullSession.start]
      change ((if rpc.code == .notFound then _ else _) : IO _) t = _
      split
      · rename_i fallback
        rw [ite_eq_left fallback] at next
        exact ioStep.mpr ⟨result, u, next, eio_pure_refl _ _⟩
      · rename_i stop
        rw [ite_eq_right stop] at next
        obtain ⟨rfl, rfl⟩ := eio_pure_ok next
        exact eio_pure_refl _ _
    · cases result <;> exact eio_pure_refl _ _

local notation "AtCount" id:max attempt:max count:max =>
  Session (ReportRanges.Request.mk (some (Subtype.val id)) attempt count maxChunkBytes)

/-- A chain of qualified terminal calls ending in a unary error at a
positive byte offset. Count the failing request in the loop budget. -/
public inductive Interrupted (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (count budget : Nat) (failure : ReadError) (t : World) :
    AtCount id attempt count → Option Nat → World → Nat → Prop where
  /-- The exact request at the retained offset fails on the qualified route. -/
  | stop {prior : AtCount id attempt count} {boundary s}
      (later : prior.bytes.size ≠ 0)
      (small : (body attempt count prior.bytes.size).size ≤ maxRequestBytes)
      (unary : Returns (readUnary endpoint deadline ReadMethod.terminal.qualified
        (ReadMethod.wrap .terminal id.val (body attempt count prior.bytes.size))
        (maxPageBytes + ReadMethod.terminal.allowance)) s (.error failure) t) :
      Interrupted endpoint deadline id attempt count budget failure t prior boundary s 1
  /-- Advance only after decoding and accepting an incomplete slice with
  the same source/outcome boundary. -/
  | more {prior next : AtCount id attempt count} {boundary : Option Nat} {s u echo c n}
      (read : Decoded endpoint deadline id attempt count prior.bytes.size budget s u echo c)
      (same : boundary.any (· != c.sourceSize) = false)
      (accepted : prior.accept ⟨echo, ⟨c.attempt, c.reportCount, c.offset,
        ⟨c.sourceSize + c.outcomeSize, c.snapshot⟩, none, c.bytes⟩⟩ = some next)
      (partialRead : next.bytes.size ≠ c.sourceSize + c.outcomeSize)
      (tail : Interrupted endpoint deadline id attempt count budget failure t next (some c.sourceSize) u n) :
      Interrupted endpoint deadline id attempt count budget failure t prior boundary s (n + 1)

private theorem interrupted_go {Header α : Type} {exhausted failure : ReadError}
    {step : Journal.PullSession Header → IO (Except ReadError (Sum (Journal.PullSession Header) α))}
    {pack : AtCount id attempt count → Option Nat → Journal.PullSession Header}
    {prior : AtCount id attempt count} {boundary : Option Nat} {n fuel : Nat}
    (calls : Interrupted endpoint deadline id attempt count clientBudget failure t prior boundary s n)
    (within : n ≤ fuel) (sealed : prior.observedSeal = none)
    (onStop : ∀ (p : AtCount id attempt count) (b : Option Nat) (a : World),
      p.bytes.size ≠ 0 →
      Returns (callRead endpoint deadline .terminal (some id) (body attempt count p.bytes.size))
        a (.error failure) t →
      step (pack p b) a = .ok (.error failure) t)
    (onMore : ∀ (p q : AtCount id attempt count) (b : Option Nat) (a u : World) (tag : Option String) c,
      p.observedSeal = none →
      Decoded endpoint deadline id attempt count p.bytes.size clientBudget a u tag c →
      b.any (· != c.sourceSize) = false →
      p.accept ⟨tag, ⟨c.attempt, c.reportCount, c.offset,
        ⟨c.sourceSize + c.outcomeSize, c.snapshot⟩, none, c.bytes⟩⟩ = some q →
      q.bytes.size ≠ c.sourceSize + c.outcomeSize →
      step (pack p b) a = .ok (.ok (.inl (pack q (some c.sourceSize)))) u) :
    (Journal.PullSession.pull.go exhausted step fuel (pack prior boundary)) s =
      .ok (.error failure) t := by
  induction calls generalizing fuel with
  | @stop p b a later small unary =>
    have call : Returns (callRead endpoint deadline .terminal (some id) (body attempt count p.bytes.size))
        a (.error failure) t := by
      unfold Returns
      rw [Qualified.callRead_qualified small]
      exact ioStep.mpr ⟨_, _, unary, eio_pure_refl _ _⟩
    exact Qualified.pull_error within (onStop p b a later call)
  | @more p q b a u tag c n read same accepted partialRead _ ih =>
    cases fuel with
    | zero => cases within
    | succ m =>
      have qSealed : q.observedSeal = none := by
        unfold ReportRanges.Session.accept at accepted
        split at accepted
        · cases accepted; simp [sealed]
        · contradiction
      exact Qualified.pull_step_ok (onMore p q b a u tag c sealed read same accepted partialRead)
        (ih (Nat.le_of_succ_le_succ within) qSealed)

/-- A later unary error ends terminal reconstruction with the same error
and final IO state. No status at this point selects open-source recovery. -/
public theorem interrupted {failure : ReadError} {n : Nat}
    (calls : Interrupted endpoint deadline id attempt count clientBudget failure t (.start _) none s n)
    (within : n ≤ rangeFuel clientBudget) :
    Returns (readTerminal endpoint deadline attempt count (some id) clientBudget refused)
      s (.error failure) t := by
  unfold Returns readTerminal Journal.PullSession.pull
  rw [show Journal.PullSession.start ((none : Option ReportRanges.Header), (none : Option Nat)) =
      ⟨((Session.start ⟨some id.val, attempt, count, maxChunkBytes⟩).header, none),
        (Session.start ⟨some id.val, attempt, count, maxChunkBytes⟩).bytes⟩ from by
      simp [ReportRanges.Session.start, Journal.PullSession.start]]
  refine interrupted_go (pack := fun p b => ⟨(p.header, b), p.bytes⟩)
    calls within (by simp [ReportRanges.Session.start]) ?_ ?_
  · intro p b a later call
    unfold readTerminalStep
    refine ioStep.mpr ⟨_, _, call, ?_⟩
    cases failure <;> simp only [beq_eq_false_iff_ne.mpr later, Bool.false_and] <;> exact eio_pure_refl _ _
  · intro p q b a u tag c pSealed read same accepted partialRead
    obtain ⟨_, call, decoded⟩ := read
    unfold readTerminalStep
    refine ioStep.mpr ⟨_, _, call, ?_⟩
    have pEq : (⟨p.header, p.bytes, none⟩ : AtCount id attempt count) = p := by
      cases p; simp_all
    simp only [decoded, same, pEq, accepted, terminalPage?, beq_eq_false_iff_ne.mpr partialRead,
      Bool.false_eq_true, ↓reduceIte]
    exact eio_pure_refl _ _


/-- Observable refusals produced by the terminal reader, before transport. -/
public inductive Refusal (op : IO Journal.TerminalChunkResult) (before after : World) : _root_.Grpc.Status → Prop
  /-- The reader reported no terminal at the requested count. -/
  | absent (observed : op before = .ok .absent after) :
    Refusal op before after { code := .notFound, message := "no retained terminal at this report count" }
  /-- The reader declined the terminal under its reconstruction budget. -/
  | tooLarge (observed : op before = .ok .tooLarge after) :
    Refusal op before after (.resourceExhausted "terminal exceeds reconstruction limit")
  /-- The reader threw an IO exception. The public status hides the exception text. -/
  | failed (e : IO.Error) (observed : op before = .error e after) :
    Refusal op before after (.unavailable "terminal read failed")

/-- For a matching identity and accepted request, the installed handler
sends the reader's refusal with an empty payload, preserving the IO worlds. -/
public theorem refused_reply (base : _root_.Grpc.Server)
    (small : (body attempt count offset).size ≤ maxRequestBytes)
    (fitsPacket : (ReadMethod.wrap .terminal id.val (body attempt count offset)).size ≤
      maxRequestBytes + ReadMethod.terminal.allowance)
    (envelope : ReadMethod.terminal.unwrap (ReadMethod.wrap .terminal id.val (body attempt count offset)) =
      .ok (id.val, body attempt count offset))
    (decoded : decodeTerminalRequest (body attempt count offset) serverBudget =
      .ok (attempt, count, offset, maxChunkBytes))
    (observed : Refusal (reader attempt count offset maxChunkBytes serverBudget) s t rpc) :
    ∃ handler, (registerTerminalChunks base reader (some id) serverBudget).methods.back? =
        some ⟨service, ReadMethod.terminal.qualified, .clientStream handler⟩ ∧
      handler #[ReadMethod.wrap .terminal id.val (body attempt count offset)] s = .ok (ByteArray.empty, rpc) t := by
  delta registerTerminalChunks registerBlobChunks registerRead at *
  change ∃ handler, (Array.push (_ : Array _root_.Grpc.ServiceMethod) _).back? =
    some ⟨service, ReadMethod.terminal.qualified, .clientStream handler⟩ ∧ _
  rw [Array.back?_push]
  refine ⟨_, rfl, ?_⟩
  change ((if _ then _ else _) : IO _) s = _
  split
  · exact False.elim (Nat.not_lt_of_le fitsPacket (by assumption))
  erw [envelope]
  simp only [beq_self_eq_true, ↓reduceIte]
  refine ioStep.mpr ⟨(ByteArray.empty, rpc), t, ?_, ?_⟩
  · change ((if _ then _ else _) : IO _) s = _
    split
    · exact False.elim (Nat.not_lt_of_le small (by assumption))
    erw [decoded]
    simp only
    cases observed
    case' absent h => refine ioStep.mpr ⟨.ok .absent, t, Qualified.lift_toBaseIO_ok h, eio_pure_refl _ _⟩
    case' tooLarge h => refine ioStep.mpr ⟨.ok .tooLarge, t, Qualified.lift_toBaseIO_ok h, eio_pure_refl _ _⟩
    case' failed e h => refine ioStep.mpr ⟨.error e, t, Qualified.lift_toBaseIO_error h, eio_pure_refl _ _⟩
  · cases observed <;> exact eio_pure_refl _ _

end Hydra.Evaluator.Grpc.TerminalRange

namespace Hydra.Evaluator.Grpc.RecordRange

open PageWire
open ReportRanges (World Returns)

variable {endpoint : Endpoint} {deadline ordinal offset clientBudget serverBudget : Nat}
  {attempt : Journal.Attempt} {id server : JournalAuthority.Id} {s t : World}
  {field : Journal.RecordField} {c : Journal.RecordChunk} {echo : Option String}
  {base : _root_.Grpc.Server} {reader : Journal.RecordChunks}

private def body (attempt : Journal.Attempt) (ordinal : Nat) (field : Journal.RecordField)
    (offset : Nat) : ByteArray :=
  hydra_evaluator_v1.RecordChunkRequest.encode ⟨toString attempt.invocation, toString attempt.number,
    toString ordinal, component field, toString offset, maxChunkBytes.toUInt32⟩

/-- The native record call and its decoder use the same field and byte offset. -/
public def Decoded (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (ordinal : Nat) (field : Journal.RecordField)
    (offset budget : Nat) (s t : World) (echo : Option String) (c : Journal.RecordChunk) : Prop :=
  ∃ payload, Returns (callRead endpoint deadline .record (some id) (body attempt ordinal field offset))
      s (.ok (echo, payload)) t ∧
    decodeRecordChunk attempt ordinal field offset budget payload = .ok c

/-- Match successful replies to the installed callback on the same component request. -/
public def Paired (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (ordinal clientBudget : Nat)
    (base : _root_.Grpc.Server) (reader : Journal.RecordChunks)
    (server : JournalAuthority.Id) (serverBudget : Nat) : Prop :=
  ∀ field offset, Qualified.PairedSlice endpoint deadline id .record (body attempt ordinal field offset)
    (registerRecordChunks base reader (some server) serverBudget)
    (decodeRecordRequest (body attempt ordinal field offset) serverBudget =
      .ok (attempt, ordinal, field, offset, maxChunkBytes))
    encodeRecordChunk (validateRecordChunk attempt ordinal field offset maxChunkBytes) clientBudget serverBudget

/-- The report and the combination of source and observed outcome are charged separately. -/
public def Fits (budget : Nat) (c : Journal.RecordChunk) : Prop :=
  c.reportSize ≤ budget ∧ c.sourceSize + c.terminal.elim 0 (·.outcomeSize) ≤ budget

private theorem checked
    (valid : validateRecordChunk attempt ordinal field offset maxChunkBytes clientBudget c = .ok ()) :
    c.field = field ∧ c.offset = offset ∧ Fits clientBudget c := by
  unfold validateRecordChunk validateRangePosition validSnapshot validRangeSlice at valid
  simp only at valid
  split at valid
  case isFalse => cases valid
  rename_i position
  split at valid
  case isFalse => cases valid
  rename_i sameField
  split at valid
  case h_2 => cases valid
  split at valid
  case isFalse => cases valid
  rename_i checks
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at position sameField checks
  exact ⟨sameField, position.2, checks.1.1.2, checks.1.2⟩

private theorem decode_checked {payload : ByteArray}
    (ok : decodeRecordChunk attempt ordinal field offset clientBudget payload = .ok c) :
    validateRecordChunk attempt ordinal field offset maxChunkBytes clientBudget c = .ok () ∧
      encodeRecordChunk c = payload := by
  unfold decodeRecordChunk at ok
  repeat obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok
  simp only at ok
  split at ok <;> repeat obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok
  all_goals
    split at ok
    · rename_i canonical
      cases ok
      exact ⟨by assumption, beq_iff_eq.mp canonical⟩
    · cases ok

/-- Identify the exact component returned by the paired reader, including
the selected field, its own byte cursor and both reconstruction budgets. -/
public theorem associated
    (paired : Paired endpoint deadline id attempt ordinal clientBudget base reader server serverBudget)
    (decoded : Decoded endpoint deadline id attempt ordinal field offset clientBudget s t echo c) :
    server = id ∧ c.field = field ∧ c.offset = offset ∧ Fits clientBudget c ∧ Fits serverBudget c ∧
      ∃ a b, Returns (reader attempt ordinal field offset maxChunkBytes serverBudget) a (.chunk c) b := by
  obtain ⟨payload, call, ok⟩ := decoded
  obtain ⟨valid, canonical⟩ := decode_checked ok
  obtain ⟨same, verified, invoked⟩ := Qualified.associated
    (listener := registerRecordChunks base reader (some server) serverBudget)
    (decodeRequest := (decodeRecordRequest · serverBudget))
    (req := (attempt, ordinal, field, offset, maxChunkBytes))
    (paired field offset) rfl (fun _ => rfl) call valid canonical
  obtain ⟨selected, cursor, fits⟩ := checked valid
  exact ⟨same, selected, cursor, fits, (checked verified).2.2, invoked⟩

/-- A promised reader and the server can have different budgets. A
report is charged independently of the source and terminal together. -/
public theorem compatible {cap : Nat} (client : cap ≤ clientBudget) (provider : cap ≤ serverBudget)
    (admitted : Fits cap c) :
    Fits clientBudget c ∧ Fits serverBudget c ∧
    (∀ n ≤ cap, n ≤ rangeFuel clientBudget * maxChunkBytes ∧
      n ≤ rangeFuel serverBudget * maxChunkBytes) := by
  have covers : ∀ b, b ≤ rangeFuel b * maxChunkBytes := by
    intro b
    unfold rangeFuel maxChunkBytes
    omega
  exact ⟨⟨admitted.1.trans client, admitted.2.trans client⟩,
    ⟨admitted.1.trans provider, admitted.2.trans provider⟩,
    fun _ h => ⟨h.trans (client.trans (covers _)), h.trans (provider.trans (covers _))⟩⟩

open ReportRanges (Session Trace Fragment)

/-- A single protected read, shared by all component cursors. -/
public structure Pull where
  endpoint : Endpoint
  deadline : Nat
  id : JournalAuthority.Id
  attempt : Journal.Attempt
  ordinal : Nat
  clientBudget : Nat
  base : _root_.Grpc.Server
  reader : Journal.RecordChunks
  server : JournalAuthority.Id
  serverBudget : Nat

public def Pull.position (p : Pull) : ReportRanges.Request :=
  ⟨some p.id.val, p.attempt, p.ordinal, maxChunkBytes⟩

public def Pull.matched (p : Pull) : Prop :=
  Paired p.endpoint p.deadline p.id p.attempt p.ordinal p.clientBudget p.base p.reader p.server p.serverBudget

/-- Each component starts with a fresh cursor. Even the empty component
needs a first reply. The last slice supplies the stopping length. -/
public def Pull.finished (p : Pull) (kind : Journal.RecordField) (first : Journal.RecordChunk)
    (result : ByteArray) : Prop :=
  ∃ (later : List Fragment) (initial : Fragment) (state : Session p.position),
    Trace p.position (later ++ [initial]) state ∧
    state.bytes = result ∧
    initial.chunk.offset = 0 ∧
    (∃ last, (later ++ [initial]).head? = some last ∧ state.bytes.size = last.chunk.size) ∧
    ∀ f ∈ later ++ [initial], ∃ a b raw,
      Decoded p.endpoint p.deadline p.id p.attempt p.ordinal kind f.chunk.offset p.clientBudget
        a b f.echo raw ∧
      (f = initial → raw = first) ∧ raw.size? = some f.chunk.size ∧
      f.chunk.source = raw.snapshot ∧ f.chunk.bytes = raw.bytes

/-- Storage correspondence required of one selected field. A callback
must slice the retained value and identify its immutable snapshot. -/
public def Pull.stored (p : Pull) (kind : Journal.RecordField) (snapshot value : ByteArray) : Prop :=
  ∀ off a b raw,
    Returns (p.reader p.attempt p.ordinal kind off maxChunkBytes p.serverBudget) a (.chunk raw) b →
      raw.snapshot = snapshot ∧ raw.size? = some value.size ∧
      raw.bytes = value.extract off (off + maxChunkBytes)

variable {p : Pull} {result snapshot value : ByteArray}

public theorem Pull.exact_component (matched : p.matched)
    (finished : p.finished field c result) (stored : p.stored field snapshot value) :
    p.server = p.id ∧ Fits p.clientBudget c ∧ Fits p.serverBudget c ∧
    (∃ a b, Returns (p.reader p.attempt p.ordinal field 0 maxChunkBytes p.serverBudget) a (.chunk c) b) ∧
    result = value := by
  obtain ⟨later, initial, state, trace, rfl, zero, ⟨last, lastSeen, stop⟩, calls⟩ := finished
  have supply : ∀ f ∈ later ++ [initial], ReportRanges.Supplies p.position snapshot value f := by
    intro f member _ _ _
    obtain ⟨_, _, raw, decoded, _, size, src, bytes⟩ := calls f member
    obtain ⟨_, _, _, _, _, a, b, read⟩ := associated matched decoded
    obtain ⟨identity, width, contents⟩ := stored _ a b raw read
    exact ⟨src.trans identity, Option.some.inj (size.symm.trans width), bytes.trans contents⟩
  have mem := List.mem_of_mem_head? lastSeen
  obtain ⟨auth, key, index⟩ := trace.position mem
  have size := (supply last mem auth key index).2.1
  obtain ⟨_, _, raw, decoded, head, _⟩ := calls initial (by simp)
  obtain rfl := head rfl
  rw [zero] at decoded
  obtain ⟨same, _, _, client, provider, receipt⟩ := associated matched decoded
  exact ⟨same, client, provider, receipt,
    Journal.retained_report_of_complete_prefix _ _ (trace.prefix supply) (stop.trans size)⟩

/-- Reassembly preserves the marker from the first source read. If
that observation was open, no later seal can appear in the result. -/
public theorem Pull.exact_page {binding report outcome sourceBytes reportBytes outcomeBytes : ByteArray}
    {r : Journal.RecordChunk} (matched : p.matched)
    (source : p.finished .source c sourceBytes) (rows : p.finished .report r reportBytes)
    (bindingAt : p.stored .source snapshot binding) (reportAt : p.stored .report snapshot report)
    (sealed : ∀ marker, c.terminal = some marker →
      ∃ o, p.finished .outcome o outcomeBytes ∧ p.stored .outcome snapshot outcome) :
    recordPage p.attempt p.ordinal c.terminal sourceBytes reportBytes outcomeBytes =
      .page ⟨p.attempt, binding, p.ordinal, #[⟨p.ordinal, report⟩],
        c.terminal.map fun marker => ⟨marker.reportCount, outcome⟩⟩ := by
  rw [(exact_component matched source bindingAt).2.2.2.2, (exact_component matched rows reportAt).2.2.2.2]
  cases h : c.terminal with
  | none => rfl
  | some marker =>
    obtain ⟨o, complete, retained⟩ := sealed marker h
    rw [(exact_component matched complete retained).2.2.2.2]
    rfl


/-- All ranges of a record share these parameters, including the absolute deadline. -/
public structure Route where
  /-- Evaluator serving this record. -/
  endpoint : Endpoint
  /-- Absolute deadline shared across all ranges. -/
  deadline : Nat
  /-- Requested authority, absent on the legacy route. -/
  authority : Option JournalAuthority.Id
  /-- Invocation and attempt number of the retained journal. -/
  attempt : Journal.Attempt
  /-- Report position shared by all components. -/
  ordinal : Nat
  /-- Reader reconstruction allowance in bytes. -/
  budget : Nat

public def Route.position (r : Route) : ReportRanges.Request :=
  ⟨r.authority.map (·.val), r.attempt, r.ordinal, maxChunkBytes⟩

public def slice (echo : Option String) (c : Journal.RecordChunk) (offset size : Nat) : Fragment :=
  ⟨echo, ⟨c.attempt, c.ordinal, offset, ⟨size, c.snapshot⟩, none, c.bytes⟩⟩

/-- One call at the accepted prefix length with matching decoder and session checks. -/
public def Step (r : Route) (field : Journal.RecordField) (prior next : Session r.position)
    (h k : RecordHeader) (a b : World) (c : Journal.RecordChunk) (size : Nat) : Prop :=
  ∃ payload echo,
    Returns (callRead r.endpoint r.deadline .record r.authority
      (RecordRange.body r.attempt r.ordinal field prior.bytes.size)) a (.ok (echo, payload)) b ∧
    decodeRecordChunk r.attempt r.ordinal field prior.bytes.size r.budget payload = .ok c ∧
    h.advance c = .ok k ∧ c.size? = some size ∧
    prior.accept (slice echo c prior.bytes.size size) = some next

/-- In call order, including the final slice even for an empty field. -/
public inductive Component (r : Route) (field : Journal.RecordField) :
    Session r.position → RecordHeader → World → List Journal.RecordChunk →
    RecordHeader → ByteArray → World → Prop where
  /-- Stop on the first complete prefix. -/
  | done {prior next h k a b c size}
      (read : Step r field prior next h k a b c size)
      (full : next.bytes.size = size) :
      Component r field prior h a [c] k next.bytes b
  /-- Continue at the next byte using the updated header. -/
  | more {prior next h k a b c size cs final result t}
      (read : Step r field prior next h k a b c size)
      (incomplete : next.bytes.size ≠ size)
      (rest : Component r field next k b cs final result t) :
      Component r field prior h a (c :: cs) final result t

variable {r : Route} {kind : Journal.RecordField} {h k : RecordHeader} {a b : World}
  {refused : _root_.Grpc.Status} {bytes : ByteArray}

private theorem componentStep
    {cur : Journal.PullSession (Option ReportRanges.Header × RecordHeader)} {a b : World}
    {val : Sum (Journal.PullSession (Option ReportRanges.Header × RecordHeader)) (RecordHeader × ByteArray)}
    (step : readComponentStep ⟨r.endpoint, r.deadline, r.authority⟩ r.attempt r.ordinal r.budget
      refused kind cur a = .ok (.ok val) b) :
    let prior : Session r.position := ⟨cur.header.1, cur.bytes, none⟩
    ∃ after next c size,
      Step r kind prior next cur.header.2 after a b c size ∧
      (⟨next.header, next.bytes, none⟩ : Session r.position) = next ∧
      ((next.bytes.size = size ∧ val = .inr (after, next.bytes)) ∨
        (next.bytes.size ≠ size ∧ val = .inl ⟨(next.header, after), next.bytes⟩)) := by
  unfold readComponentStep at step
  dsimp only at step ⊢
  obtain ⟨stepRes, v, hCall, decided⟩ := io_bind_ok.mp step
  rcases stepRes with failure | ⟨after, tag, c, size⟩
  · cases (eio_pure_ok decided).1
  unfold readComponentCallM at hCall
  rcases readM_bind_ok hCall with ⟨⟨tag', payload⟩, u1, hTry, hRest⟩ | ⟨e, hTry, hErr⟩
  · obtain ⟨callRes, u2, hCall', hCatch⟩ := io_bind_ok.mp hTry
    cases callRes with
    | error failure =>
      cases failure with
      | status st => cases (eio_pure_ok hCatch).1
      | _ => cases (eio_pure_ok hCatch).1
    | ok pair' =>
      obtain ⟨hp, hu⟩ := eio_pure_ok hCatch
      subst u2
      cases hp
      change callRead r.endpoint r.deadline .record r.authority
        (RecordRange.body r.attempt r.ordinal kind cur.bytes.size) a = .ok (.ok (tag', payload)) u1 at hCall'
      dsimp only at hRest
      cases decoded : decodeRecordChunk r.attempt r.ordinal kind cur.bytes.size r.budget payload with
      | error =>
        rw [decoded] at hRest
        unfold liftInvalidReply liftReadIO at hRest
        rcases readM_bind_ok hRest with ⟨_, _, h1, _⟩ | ⟨e, h1, hErr⟩
        · cases (eio_pure_ok h1).1
        · cases hErr
      | ok c' =>
        rw [decoded] at hRest
        unfold liftInvalidReply liftReadIO at hRest
        rcases readM_bind_ok hRest with ⟨c'', u3, h1, hRest⟩ | ⟨e, h1, _⟩
        · obtain ⟨hc, rfl⟩ := eio_pure_ok h1
          cases hc
          cases updated : cur.header.2.advance c' with
          | error =>
            rw [updated] at hRest
            rcases readM_bind_ok hRest with ⟨_, _, h2, _⟩ | ⟨e, h2, hErr⟩
            · cases (eio_pure_ok h2).1
            · cases hErr
          | ok after' =>
            rw [updated] at hRest
            rcases readM_bind_ok hRest with ⟨after'', u4, h2, hRest⟩ | ⟨e, h2, _⟩
            · obtain ⟨ha, rfl⟩ := eio_pure_ok h2
              cases ha
              rcases width : c'.size? with _ | size'
              · rw [width] at hRest
                cases (eio_pure_ok hRest).1
              rw [width] at hRest
              obtain ⟨hr, rfl⟩ := eio_pure_ok hRest
              cases hr
              dsimp only at decided
              let prior : Session r.position := ⟨cur.header.1, cur.bytes, none⟩
              rcases accepted : prior.accept (slice tag c prior.bytes.size size) with _ | next
              · unfold slice at accepted
                erw [accepted] at decided
                cases (eio_pure_ok decided).1
              have read : Step r kind prior next cur.header.2 after a u1 c size :=
                ⟨payload, tag, hCall', decoded, updated, width, accepted⟩
              have nextEq : (⟨next.header, next.bytes, none⟩ : Session r.position) = next := by
                unfold ReportRanges.Session.accept at accepted
                split at accepted
                · cases accepted; rfl
                · contradiction
              unfold slice at accepted
              erw [accepted] at decided
              dsimp only at decided
              split at decided
              · rename_i full
                obtain ⟨hd, rfl⟩ := eio_pure_ok decided
                exact ⟨after, next, c, size, read, nextEq,
                  .inl ⟨beq_iff_eq.mp full, (Except.ok.inj hd).symm ▸ rfl⟩⟩
              · rename_i incomplete
                obtain ⟨hd, rfl⟩ := eio_pure_ok decided
                exact ⟨after, next, c, size, read, nextEq,
                  .inr ⟨by simpa using incomplete, (Except.ok.inj hd).symm ▸ rfl⟩⟩
            · cases (eio_pure_ok h2).1
        · cases (eio_pure_ok h1).1
  · cases hErr

public theorem component_calls
    (ok : Returns (readComponent r.endpoint r.deadline r.attempt r.ordinal r.authority r.budget refused kind h)
      a (.ok (k, bytes)) b) :
    ∃ cs, Component r kind (.start _) h a cs k bytes b := by
  unfold Returns readComponent Journal.PullSession.pull at ok
  refine Qualified.pull_ok (P := fun _ cur u =>
      ∃ cs, Component r kind ⟨cur.header.1, cur.bytes, none⟩ cur.header.2 u cs k bytes b) ok
    ?_ ?_
  · intro m cur u hStep
    obtain ⟨after, next, c, size, read, _, ⟨full, eq⟩ | ⟨_, eq⟩⟩ :=
      componentStep (r := r) (kind := kind) (refused := refused)
        (cur := cur) (a := u) (b := b) (val := .inr (k, bytes)) hStep
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
      exact ⟨_, .done read full⟩
    · cases eq
  · intro m cur u v nextCur hStep ih
    obtain ⟨after, next, c, size, read, nextEq, ⟨_, eq⟩ | ⟨incomplete, eq⟩⟩ :=
      componentStep (r := r) (kind := kind) (refused := refused)
        (cur := cur) (a := u) (b := v) (val := .inl nextCur) hStep
    · cases eq
    · cases eq
      rw [nextEq] at ih
      obtain ⟨_, rest⟩ := ih
      exact ⟨_, .more read incomplete rest⟩

variable {cs : List Journal.RecordChunk} {prior : Session r.position}

private theorem Component.headers (run : Component r kind prior h a cs k bytes b) :
    cs.foldlM RecordHeader.advance h = .ok k := by
  induction run with
  | done read =>
    obtain ⟨_, _, _, _, step, _⟩ := read
    rw [List.foldlM_cons, step]
    rfl
  | more read _ _ ih =>
    obtain ⟨_, _, _, _, step, _⟩ := read
    rw [List.foldlM_cons, step]
    exact ih

private local instance : LawfulBEq Journal.RecordSeal where
  eq_of_beq := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
    change (a == x && (b == y && c == z)) = true at eq
    simpa using eq
  rfl := by
    rintro ⟨a,b,c⟩
    change (a == a && (b == b && c == c)) = true
    simp

/-- An observed marker must persist, even if the first reply was open. -/
public def Agrees (earlier later : Journal.RecordChunk) : Prop :=
  (earlier.sourceSize, earlier.reportSize, earlier.snapshot) =
    (later.sourceSize, later.reportSize, later.snapshot) ∧
  ∀ marker, earlier.terminal = some marker → later.terminal = some marker

private def Bound (h : RecordHeader) (c : Journal.RecordChunk) : Prop :=
  (∀ id, h.identity = some id → id = (c.sourceSize, c.reportSize, c.snapshot)) ∧
  ∀ marker, h.observed = some marker → c.terminal = some marker

private theorem consistent (run : cs.foldlM RecordHeader.advance h = .ok k) :
    (∀ c ∈ cs, Bound h c) ∧ cs.Pairwise Agrees := by
  induction cs generalizing h with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldlM_cons] at run
    cases step : h.advance c with
    | error => rw [step] at run; cases run
    | ok next =>
      rw [step] at run
      obtain ⟨bound, pairs⟩ := ih (h := next) run
      dsimp only [RecordHeader.advance] at step
      split at step
      · contradiction
      next identity =>
        split at step
        · contradiction
        next unchanged =>
          cases step
          have first : Bound h c := by
            constructor
            · intro id same
              simpa [same] using identity
            · intro marker same
              symm; simpa [same] using unchanged
          have later : ∀ d ∈ cs, Agrees c d := by
            intro d mem
            exact ⟨(bound d mem).1 _ rfl, (bound d mem).2⟩
          refine ⟨?_, List.pairwise_cons.mpr ⟨later, pairs⟩⟩
          intro d mem
          rcases List.mem_cons.mp mem with rfl | rest
          · exact first
          exact ⟨fun id same => (first.1 id same).trans (later d rest).1,
            fun m same => (later d rest).2 m (first.2 m same)⟩

/-- The exact native paths. Each field starts at zero and inherits
the preceding field's header and final IO state. -/
public def Calls (r : Route) (a : World) (cs : List Journal.RecordChunk)
    (result : BytesResult) (b : World) : Prop :=
  ∃ xs ys first second source report u v,
    Component r .source (.start _) {} a xs first source u ∧
    Component r .report (.start _) first u ys second report v ∧
    ∃ zs outcome,
      ((first.initial = none ∧ zs = [] ∧ outcome = .empty ∧ v = b) ∨
        (first.initial.isSome ∧ ∃ last, Component r .outcome (.start _) second v zs last outcome b)) ∧
      cs = xs ++ ys ++ zs ∧
      result = recordPage r.attempt r.ordinal first.initial source report outcome

public theorem Calls.agree {result : BytesResult} (calls : Calls r a cs result b) : cs.Pairwise Agrees := by
  obtain ⟨xs, ys, first, second, _, _, _, _, x, y, zs, _, path, rfl, _⟩ := calls
  have both : (xs ++ ys).foldlM RecordHeader.advance {} = .ok second := by
    rw [List.foldlM_append, x.headers]
    exact y.headers
  rcases path with ⟨_, rfl, _⟩ | ⟨_, last, z⟩
  · simpa using (consistent both).2
  have all : (xs ++ ys ++ zs).foldlM RecordHeader.advance {} = .ok last := by
    rw [List.foldlM_append, both]
    exact z.headers
  exact (consistent all).2

private theorem ioStep {α β : Type} {x : IO α} {f : α → IO β} {z : β} :
    (x >>= f) a = .ok z b ↔ ∃ y u, x a = .ok y u ∧ f y u = .ok z b := io_bind_ok

public theorem calls {tag : Option String} {result : BytesResult}
    (ok : Returns (readRecord r.endpoint r.deadline r.attempt r.ordinal r.authority r.budget refused)
      a (.ok (tag, result)) b) :
    tag = r.position.authority ∧ ∃ cs, Calls r a cs result b ∧ cs.Pairwise Agrees := by
  unfold Returns readRecord readRecordM at ok
  rw [readM_read_bind] at ok
  obtain ⟨_ | ⟨first, source⟩, u, x, rest⟩ := ioStep.mp ok
  · cases (eio_pure_ok rest).1
  dsimp only at rest
  obtain ⟨_ | ⟨second, report⟩, v, y, finish⟩ := ioStep.mp rest
  · cases (eio_pure_ok finish).1
  obtain ⟨xs, readX⟩ := component_calls (r := r) (kind := .source) (refused := refused) (h := {}) x
  obtain ⟨ys, readY⟩ := component_calls (r := r) (kind := .report) (refused := refused) (h := first) y
  suffices tag = r.position.authority ∧ ∃ cs, Calls r a cs result b by
    obtain ⟨same, cs, trace⟩ := this
    exact ⟨same, cs, trace, trace.agree⟩
  dsimp only [ExceptT.bindCont] at finish
  split at finish
  · rename_i absent
    change ReaderT.run (Pure.pure (f := ReadM) ByteArray.empty >>= _)
      { endpoint := r.endpoint, deadline := r.deadline, authority := r.authority } v = _ at finish
    rw [readM_pure_bind] at finish
    obtain ⟨hf, rfl⟩ := eio_pure_ok finish
    cases hf
    exact ⟨rfl, _, xs, ys, first, second, source, report, _, _, readX, readY, [], .empty,
      .inl ⟨by simpa using absent, rfl, rfl, rfl⟩, rfl, rfl⟩
  · rename_i present
    obtain ⟨outRes, w', z, done⟩ := ioStep.mp finish
    cases outRes with
    | error => cases (eio_pure_ok done).1
    | ok pair =>
      obtain ⟨last, outcome⟩ := pair
      dsimp only [ExceptT.bindCont] at done
      change ReaderT.run (Pure.pure (f := ReadM) outcome >>= _)
        { endpoint := r.endpoint, deadline := r.deadline, authority := r.authority } w' = _ at done
      rw [readM_pure_bind] at done
      obtain ⟨hd, rfl⟩ := eio_pure_ok done
      cases hd
      obtain ⟨zs, readZ⟩ := component_calls (r := r) (kind := .outcome) (refused := refused) (h := second) z
      exact ⟨rfl, _, xs, ys, first, second, source, report, _, _, readX, readY, zs, outcome,
        .inr ⟨by cases eq : first.initial <;> simp_all, last, readZ⟩, rfl, rfl⟩

public def Pull.route (p : Pull) : Route :=
  ⟨p.endpoint, p.deadline, some p.id, p.attempt, p.ordinal, p.clientBudget⟩

private def Witness (p : Pull) (kind : Journal.RecordField) (f : Fragment) (raw : Journal.RecordChunk) : Prop :=
  (∃ a b, Decoded p.endpoint p.deadline p.id p.attempt p.ordinal kind f.chunk.offset p.clientBudget
    a b f.echo raw) ∧ raw.size? = some f.chunk.size ∧ f.chunk.source = raw.snapshot ∧ f.chunk.bytes = raw.bytes

private theorem Step.project {prior next : Session p.route.position} {size : Nat} {raw : Journal.RecordChunk}
    (step : Step p.route kind prior next h k a b raw size) :
    (∃ f, prior.accept f = some next ∧ f.chunk.offset = prior.bytes.size ∧ f.chunk.size = size ∧
      Witness p kind f raw) ∧ k.identity.isSome ∧
      k.initial = if h.identity.isNone then raw.terminal else h.initial := by
  obtain ⟨payload, tag, read, decoded, advance, width, accepted⟩ := step
  refine ⟨⟨_, accepted, rfl, rfl, ⟨_, _, payload, read, decoded⟩, width, rfl, rfl⟩, ?_⟩
  dsimp only [RecordHeader.advance] at advance
  split at advance
  · contradiction
  split at advance
  · contradiction
  cases advance
  exact ⟨rfl, rfl⟩

private theorem Component.extend {prior : Session p.route.position} {fs : List Fragment}
    (run : Component p.route kind prior h a cs k bytes b)
    (trace : Trace p.position fs prior) :
    ∃ later initial raw state,
      Trace p.position (later ++ initial :: fs) state ∧ state.bytes = bytes ∧
      initial.chunk.offset = prior.bytes.size ∧ Witness p kind initial raw ∧
      k.initial = (if h.identity.isNone then raw.terminal else h.initial) ∧
      (∃ last, (later ++ [initial]).head? = some last ∧ state.bytes.size = last.chunk.size) ∧
      ∀ f ∈ later, ∃ c, Witness p kind f c := by
  induction run generalizing fs with
  | done read full =>
    obtain ⟨⟨f, accepted, offset, size, witness⟩, _, init⟩ := Step.project (p := p) read
    exact ⟨[], f, _, _, .step trace accepted, rfl, offset, witness, init,
      ⟨f, rfl, full.trans size.symm⟩, by simp⟩
  | more read _ _ ih =>
    obtain ⟨⟨f, accepted, offset, _, witness⟩, pinned, init⟩ := Step.project (p := p) read
    obtain ⟨later, g, raw, state, traced, done, _, second, kept, last, rest⟩ :=
      ih (.step trace accepted)
    refine ⟨later ++ [g], f, _, state, by simpa using traced, done, offset, witness,
      ?_, ?_, ?_⟩
    · rw [kept, ← init]
      obtain ⟨_, present⟩ := Option.isSome_iff_exists.mp pinned
      simp [present]
    · obtain ⟨last, head, size⟩ := last
      exact ⟨last, by rw [List.head?_append, head]; rfl, size⟩
    · intro x mem
      rcases List.mem_append.mp mem with old | new
      · exact rest x old
      obtain rfl := List.mem_singleton.mp new
      exact ⟨_, second⟩

/-- Recover the component premise of the paired-reader proof from the native loop. -/
public theorem Component.finished (run : Component p.route kind (.start _) h a cs k bytes b) :
    ∃ first, p.finished kind first bytes ∧
      k.initial = if h.identity.isNone then first.terminal else h.initial := by
  obtain ⟨later, initial, raw, state, trace, done, zero, first, kept, last, rest⟩ :=
    run.extend .start
  refine ⟨raw, ⟨later, initial, state, trace, done, zero, last, ?_⟩, kept⟩
  intro f member
  by_cases same : f = initial
  · subst f
    obtain ⟨⟨a, b, read⟩, width, snapshot, bytes⟩ := first
    exact ⟨a, b, raw, read, fun _ => rfl, width, snapshot, bytes⟩
  obtain ⟨c, ⟨a, b, read⟩, width, snapshot, bytes⟩ := rest f (by simpa [same] using member)
  exact ⟨a, b, c, read, fun eq => (same eq).elim, width, snapshot, bytes⟩

/-- Only pairing, codec and storage correspondence are needed after
a successful native qualified read. An open first reply stays open. -/
public theorem Pull.reconstructed {refused : _root_.Grpc.Status} {tag : Option String}
    {result : PageWire.BytesResult} {snapshot binding report outcome : ByteArray}
    (ok : Returns (readRecord p.endpoint p.deadline p.attempt p.ordinal (some p.id) p.clientBudget refused)
      a (.ok (tag, result)) b)
    (matched : p.matched)
    (sourceAt : p.stored .source snapshot binding)
    (reportAt : p.stored .report snapshot report)
    (outcomeAt : ∀ first, (∃ i j, Returns (p.reader p.attempt p.ordinal .source 0 maxChunkBytes p.serverBudget)
      i (.chunk first) j) → first.terminal.isSome → p.stored .outcome snapshot outcome) :
    ∃ first, (∃ i j, Returns (p.reader p.attempt p.ordinal .source 0 maxChunkBytes p.serverBudget)
      i (.chunk first) j) ∧
      result = .page ⟨p.attempt, binding, p.ordinal, #[⟨p.ordinal, report⟩],
        first.terminal.map fun marker => ⟨marker.reportCount, outcome⟩⟩ := by
  obtain ⟨_, _, trace, _⟩ := calls (r := p.route) ok
  obtain ⟨_, _, first, _, _, _, _, _, source, rows, _, _, path, _, rfl⟩ := trace
  obtain ⟨c, initial, kept⟩ := Component.finished (p := p) source
  obtain ⟨_, next, _⟩ := Component.finished (p := p) rows
  have receipt := (Pull.exact_component matched initial sourceAt).2.2.2.1
  change first.initial = c.terminal at kept
  rw [kept]
  refine ⟨c, receipt, Pull.exact_page matched initial next sourceAt reportAt ?_⟩
  intro marker present
  rcases path with ⟨absent, _⟩ | ⟨_, _, read⟩
  · rw [kept, present] at absent
    contradiction
  obtain ⟨o, done, _⟩ := Component.finished (p := p) read
  exact ⟨o, done, outcomeAt c receipt (by simp [present])⟩

end Hydra.Evaluator.Grpc.RecordRange

end
