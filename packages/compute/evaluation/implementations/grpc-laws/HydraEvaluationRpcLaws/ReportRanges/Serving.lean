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
import all HydraEvaluationLaws.ReportRanges.Reader
import all Grpc.Server

/-! Pair qualified journal range calls at the unified blob payload boundary.
The callback and client can enforce different reconstruction budgets. -/

open Hydra.Evaluator.Grpc (ReadEnv ReadM ReadError)
open Hydra.Evaluator.ReportRanges (World)

section
open scoped Hydra.WP
set_option experimental.vcgen true

private theorem readM_throw_bind {α β : Type} (e : ReadError) (k : α → ReadM β) (env : ReadEnv) :
    (throw e >>= k).run env = Pure.pure (f := IO) (Except.error e) :=
  pure_bind (m := IO) (Except.error e) (ExceptT.bindCont fun x => (k x).run env)

private theorem readM_pure_bind {α β : Type} (a : α) (k : α → ReadM β) (env : ReadEnv) :
    (Pure.pure a >>= k).run env = (k a).run env :=
  pure_bind (m := IO) (Except.ok a) (ExceptT.bindCont fun x => (k x).run env)

private theorem readM_read_bind {α : Type} (k : ReadEnv → ReadM α) (env : ReadEnv) : (read >>= k).run env = (k env).run env :=
  pure_bind (m := IO) (Except.ok env) (ExceptT.bindCont fun x => (k x).run env)

private theorem readM_bind_ok {α β : Type} {env : ReadEnv} {x : ReadM α} {k : α → ReadM β} {v : Except ReadError β} {s t : World} (ok : (x >>= k).run env s = .ok v t) :
    (∃ a m, x.run env s = .ok (.ok a) m ∧ (k a).run env m = .ok v t) ∨ (∃ e, x.run env s = .ok (.error e) t ∧ v = .error e) := by
  obtain ⟨a, m, hx, hk⟩ := Hydra.WP.EIO.bind_ok ok; cases a with | ok a' => exact .inl ⟨a', m, hx, hk⟩ | error e => obtain ⟨rfl, rfl⟩ := Hydra.WP.EIO.pure_ok hk; exact .inr ⟨e, hx, rfl⟩

namespace Hydra.Evaluator.Grpc.Qualified
open PageWire
open ReportRanges (World Returns)

private theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {y} (ok : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by cases x with | error => cases ok | ok a => exact ⟨a, rfl, ok⟩

private theorem extracted {kind : ReadMethod} {id : JournalAuthority.Id} {bytes echo body} (ok : ReadMethod.extract kind id bytes = .ok (echo, body)) : bytes = kind.echo id.val body ∧ body.size ≤ maxPageBytes := by
  unfold ReadMethod.extract at ok; cases kind <;> repeat obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok
  all_goals simp only at ok; split at ok <;> [rename_i b; cases ok]; cases ok; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at b; exact ⟨b.2.symm, b.1⟩

private theorem callRead_qualified {endpoint : Endpoint} {deadline : Nat} {kind : ReadMethod} {id : JournalAuthority.Id} {packet : ByteArray} (small : packet.size ≤ maxRequestBytes) :
    callRead endpoint deadline kind (some id) packet = (readUnary endpoint deadline kind.qualified (ReadMethod.wrap kind id.val packet) (maxPageBytes + kind.allowance) >>=
      ExceptT.bindCont fun bs => Pure.pure (f := IO) ((ReadMethod.extract kind id bs).mapError ReadError.invalidReply)) := by
  unfold callRead callReadM; rw [ite_eq_right (Nat.not_lt_of_le small)]; dsimp only; rw [readM_read_bind]; dsimp only [ReaderT.run, liftInvalidReply, liftReadIO, ExceptT.mk]
  change (ExceptT.run (ReaderT.run (readUnaryM kind.qualified (ReadMethod.wrap kind id.val packet) (maxPageBytes + kind.allowance))
      { endpoint := endpoint, deadline := deadline, authority := some id }) >>=
    ExceptT.bindCont fun bs => Pure.pure (f := IO) ((ReadMethod.extract kind id bs).mapError ReadError.invalidReply)) = _
  rw [show ExceptT.run (ReaderT.run (readUnaryM kind.qualified (ReadMethod.wrap kind id.val packet) (maxPageBytes + kind.allowance))
      { endpoint := endpoint, deadline := deadline, authority := some id }) =
      readUnary endpoint deadline kind.qualified (ReadMethod.wrap kind id.val packet) (maxPageBytes + kind.allowance) from by
    unfold readUnary readUnaryM; rw [readM_read_bind, readM_read_bind]; rfl]

/-- Qualified success fixes the unary payload, request and IO boundary. -/
public theorem received {endpoint : Endpoint} {deadline : Nat} {kind : ReadMethod} {id : JournalAuthority.Id} {packet body : ByteArray} {echo : Option String} {s t : World}
    (call : Returns (callRead endpoint deadline kind (some id) packet) s (.ok (echo, body)) t) :
    Returns (readUnary endpoint deadline kind.qualified (ReadMethod.wrap kind id.val packet) (maxPageBytes + kind.allowance)) s (.ok (kind.echo id.val body)) t := by
  unfold Returns at call; by_cases hbig : maxRequestBytes < packet.size
  · unfold callRead callReadM at call; rw [ite_eq_left (by simp [hbig]), readM_throw_bind] at call; cases (Hydra.WP.EIO.pure_ok call).1
  · rw [callRead_qualified (Nat.le_of_not_lt hbig)] at call; obtain ⟨reply, _, unary, done⟩ := Hydra.WP.EIO.bind_ok call
    cases reply with | error => cases (Hydra.WP.EIO.pure_ok done).1 | ok bs => dsimp only [ExceptT.bindCont] at done; cases h : ReadMethod.extract kind id bs with
      | error => simp [h, Except.mapError] at done; cases (Hydra.WP.EIO.pure_ok done).1 | ok _ => simp [h, Except.mapError] at done; obtain ⟨hp, rfl⟩ := Hydra.WP.EIO.pure_ok done; cases hp; rw [(extracted h).1] at unary; exact unary

/-- The newly installed qualified handler answered this singleton packet. -/
public def Served (listener : _root_.Grpc.Server) (kind : ReadMethod) (packet bytes : ByteArray) (a b : World) : Prop :=
  ∃ handler, listener.methods.back? = some ⟨service, kind.qualified, .clientStream handler⟩ ∧ handler #[packet] a = .ok (bytes, .ok) b

/-- Strip the authority wrapper without assuming the inner reader succeeded. -/
public theorem invoked {base : _root_.Grpc.Server} {kind : ReadMethod} {server id : JournalAuthority.Id} {handle : _root_.Grpc.UnaryHandler} {packet bytes body : ByteArray} {before after : World}
    (served : Served (registerRead base kind (some server) handle) kind packet bytes before after) (envelope : kind.unwrap packet = .ok (id.val, body)) :
    server = id ∧ ∃ reply, handle body before = .ok (reply, .ok) after ∧ bytes = kind.echo id.val reply := by
  obtain ⟨handler, installed, run⟩ := served; delta registerRead at installed; change (Array.push (_ : Array _root_.Grpc.ServiceMethod) _).back? = _ at installed; rw [Array.back?_push] at installed; cases installed
  change ((if _ then _ else _) : IO _) before = _ at run; split at run; · cases (Hydra.WP.EIO.pure_ok run).1
  erw [envelope] at run; simp only at run; split at run; case isFalse => cases (Hydra.WP.EIO.pure_ok run).1
  rename_i authority; have same : server = id := Subtype.ext (beq_iff_eq.mp authority); subst server
  obtain ⟨⟨reply, _⟩, t, answer, returned⟩ := Hydra.WP.EIO.bind_ok run; change ((if _ then _ else _) : IO _) t = _ at returned
  split at returned; · obtain ⟨hp, rfl⟩ := Hydra.WP.EIO.pure_ok returned; cases hp; exact ⟨rfl, reply, answer, rfl⟩
  cases (Hydra.WP.EIO.pure_ok returned).1; contradiction

/-- Pair one qualified request with its callback. -/
public def PairedSlice {α : Type} (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (kind : ReadMethod) (request : ByteArray) (listener : _root_.Grpc.Server)
    (requestOk : Prop) (encode : α → ByteArray) (validate : Nat → α → Except String Unit) (clientBudget serverBudget : Nat) : Prop :=
  let packet := ReadMethod.wrap kind id.val request
  ∀ s t bytes, Returns (readUnary endpoint deadline kind.qualified packet (maxPageBytes + kind.allowance)) s (.ok bytes) t →
    (∃ a b, Served listener kind packet bytes a b) ∧ kind.unwrap packet = .ok (id.val, request) ∧ requestOk ∧
    ∀ client provider, validate clientBudget client = .ok () → validate serverBudget provider = .ok () → bytes = kind.echo id.val (encode client) → bytes = kind.echo id.val (encode provider) → client = provider

/-- Recover the paired handler's IO boundaries from a canonical, validated client slice. -/
public theorem PairedSlice.invocation {α : Type} {endpoint : Endpoint} {deadline : Nat} {server id : JournalAuthority.Id} {kind : ReadMethod} {request : ByteArray}
    {base : _root_.Grpc.Server} {handle : _root_.Grpc.UnaryHandler} {requestOk : Prop} {encode : α → ByteArray} {validate : Nat → α → Except String Unit} {clientBudget serverBudget : Nat} {s t : World} {echo : Option String} {client : α}
    (paired : PairedSlice endpoint deadline id kind request (registerRead base kind (some server) handle) requestOk encode validate clientBudget serverBudget)
    (call : Returns (callRead endpoint deadline kind (some id) request) s (.ok (echo, encode client)) t) (valid : validate clientBudget client = .ok ()) :
    server = id ∧ requestOk ∧ ∃ a b reply, handle request a = .ok (reply, .ok) b ∧ ∀ provider, validate serverBudget provider = .ok () → reply = encode provider → client = provider := by
  obtain ⟨⟨a, b, served⟩, envelope, decoded, unique⟩ := paired _ _ _ (received call); obtain ⟨same, reply, answer, encoded⟩ := invoked served envelope
  exact ⟨same, decoded, a, b, reply, answer, fun _ checked eq => unique _ _ valid checked rfl (eq ▸ encoded)⟩

private theorem readerResult {α : Type} (op : IO α) {s t : World} {r : Except IO.Error α} (got : (liftM op.toBaseIO : IO (Except IO.Error α)) s = .ok r t) :
    (∃ e, r = .error e) ∨ ∃ v, r = .ok v ∧ op s = .ok v t := by apply Hydra.WP.Triple.of_ok got; vcgen; all_goals grind

/-- A qualified blob-range client call and canonical payload decode at one byte offset. -/
public def DecodedBlob (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (query : BlobQuery) (offset budget : Nat) (s t : World) (echo : Option String) (payload : BlobPayload) : Prop :=
  ∃ bytes, Returns (callRead endpoint deadline .blob (some id) (encodeBlobRequest attempt query offset maxChunkBytes)) s (.ok (echo, bytes)) t ∧ decodeBlobPayload attempt query offset budget bytes = .ok payload

/-- Successful canonical blob decoding certifies payload validation and round-trip encoding. -/
public theorem decodeBlobPayload_ok {attempt : Journal.Attempt} {query : BlobQuery} {offset budget : Nat} {bytes : ByteArray} {payload : BlobPayload} (ok : decodeBlobPayload attempt query offset budget bytes = .ok payload) :
    validateBlobPayload attempt query offset maxChunkBytes budget payload = .ok () ∧ encodeBlobPayload payload = bytes := by
  unfold decodeBlobPayload at ok
  obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok; obtain ⟨wire, _, ok⟩ := Qualified.bind_ok ok; dsimp only at ok
  cases hkind : wire.kind == query.wireKind
  · simp [hkind, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hkind, ↓reduceIte] at ok; repeat obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok
    have finish : ∀ p, (do
        validateBlobPayload attempt query offset maxChunkBytes budget p
        unless encodeBlobPayload p == bytes do throw "noncanonical blob range"
        return p : Except String BlobPayload) = .ok payload → validateBlobPayload attempt query offset maxChunkBytes budget payload = .ok () ∧ encodeBlobPayload payload = bytes := by
      intro p hp; cases hv : validateBlobPayload attempt query offset maxChunkBytes budget p with
      | error _ => simp [hv, Bind.bind, Except.bind] at hp
      | ok u =>
        cases u; simp only [hv, Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hp
        split at hp
        · cases hp; rename_i hne; exact ⟨hv, by simpa [beq_iff_eq] using hne⟩
        · cases hp
    cases query with
    | report _ | record _ _ => dsimp (zetaHave := true) only at ok; split at ok <;> repeat (first | exact finish _ ok | obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok)
    | terminal _ | openSource _ => repeat (first | exact finish _ ok | obtain ⟨_, _, ok⟩ := Qualified.bind_ok ok)

/-- Match successful qualified blob replies to the handler installed by `registerBlobChunks`. -/
public def PairedBlob (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (query : BlobQuery) (offset clientBudget : Nat) (base : _root_.Grpc.Server) (handlers : BlobHandlers) (server : JournalAuthority.Id) (serverBudget : Nat) : Prop :=
  PairedSlice endpoint deadline id .blob (encodeBlobRequest attempt query offset maxChunkBytes) (registerBlobChunks base handlers (some server) serverBudget)
    (decodeBlobRequest (encodeBlobRequest attempt query offset maxChunkBytes) serverBudget = .ok (attempt, query, offset, maxChunkBytes)) encodeBlobPayload (validateBlobPayload attempt query offset maxChunkBytes) clientBudget serverBudget

private theorem serveBlobResult_ok {Header Seal : Type} {attempt : Journal.Attempt} {query : BlobQuery} {offset limit budget : Nat} {notFound : String} {read : IO (Journal.BlobChunkResult Header Seal)}
    {check : Journal.BlobChunk Header Seal → Except String BlobPayload} {reply : ByteArray} {s t : World} (sent : serveBlobResult attempt query offset limit budget notFound read check s = .ok (reply, .ok) t) :
    ∃ chunk payload, read s = .ok (.chunk chunk) t ∧ check chunk = .ok payload ∧ validateBlobPayload attempt query offset limit budget payload = .ok () ∧ reply = encodeBlobPayload payload := by
  unfold serveBlobResult at sent; obtain ⟨_, w, got, rest⟩ := Hydra.WP.EIO.bind_ok sent; rcases readerResult read got with ⟨_, rfl⟩ | ⟨found, rfl, h⟩; · cases (Hydra.WP.EIO.pure_ok rest).1
  cases found with | absent | tooLarge => cases (Hydra.WP.EIO.pure_ok rest).1 | chunk chunk =>
    dsimp only at rest; cases hchk : check chunk with | error => rw [hchk] at rest; cases (Hydra.WP.EIO.pure_ok rest).1 | ok payload =>
      rw [hchk] at rest
      have hRest : (match validateBlobPayload attempt query offset limit budget payload with
          | .error msg => Pure.pure (f := IO) (ByteArray.empty, _root_.Grpc.Status.internal msg)
          | _ =>
            let bytes := encodeBlobPayload payload
            if bytes.size > maxPageBytes then Pure.pure (f := IO) (ByteArray.empty, _root_.Grpc.Status.resourceExhausted "blob range reply is too large")
            else Pure.pure (f := IO) (bytes, _root_.Grpc.Status.ok)) w = .ok (reply, .ok) t := by
        dsimp only at rest
        cases payload with
        | report _ =>
          dsimp only at rest; split at rest
          · cases (Hydra.WP.EIO.pure_ok rest).1
          · exact rest
        | terminal _ | record _ | openSource _ => exact rest
      cases hval : validateBlobPayload attempt query offset limit budget payload with
      | error => rw [hval] at hRest; cases (Hydra.WP.EIO.pure_ok hRest).1
      | ok u =>
        cases u; rw [hval] at hRest; dsimp only at hRest; split at hRest
        · cases (Hydra.WP.EIO.pure_ok hRest).1
        · obtain ⟨hp, rfl⟩ := Hydra.WP.EIO.pure_ok hRest; cases hp; exact ⟨chunk, payload, h, hchk, hval, rfl⟩

/-- Dispatch witness matching a decoded `BlobPayload` to its configured `BlobHandlers` arm. -/
@[expose] public def BlobMatch (handlers : BlobHandlers) (attempt : Journal.Attempt) (offset serverBudget : Nat) (payload : BlobPayload) : BlobQuery → Prop
  | .report o => ∃ r c a b, handlers.report? = some r ∧ payload = .report c ∧ Returns (r attempt o offset maxChunkBytes maxMetadataBytes) a (.chunk c) b
  | .terminal c => ∃ r k a b, handlers.terminal? = some r ∧ payload = .terminal k ∧ Returns (r attempt c offset maxChunkBytes serverBudget) a (.chunk k) b
  | .record o f => ∃ r c a b, handlers.record? = some r ∧ payload = .record c ∧ Returns (r attempt o f offset maxChunkBytes serverBudget) a (.chunk c) b
  | .openSource n => ∃ r c a b, handlers.openSource? = some r ∧ payload = .openSource c ∧ Returns (r attempt n offset maxChunkBytes serverBudget) a (.chunk c) b

/-- Every decoded qualified blob call corresponds to the registered handler arm for that query under both budgets. -/
public theorem associated_blob {endpoint : Endpoint} {deadline : Nat} {server id : JournalAuthority.Id} {attempt : Journal.Attempt} {query : BlobQuery}
    {offset clientBudget serverBudget : Nat} {base : _root_.Grpc.Server} {handlers : BlobHandlers} {s t : World} {echo : Option String} {payload : BlobPayload}
    (paired : PairedBlob endpoint deadline id attempt query offset clientBudget base handlers server serverBudget) (decoded : DecodedBlob endpoint deadline id attempt query offset clientBudget s t echo payload) :
    server = id ∧ validateBlobPayload attempt query offset maxChunkBytes clientBudget payload = .ok () ∧ validateBlobPayload attempt query offset maxChunkBytes serverBudget payload = .ok () ∧ BlobMatch handlers attempt offset serverBudget payload query := by
  obtain ⟨bytes, call, ok⟩ := decoded; obtain ⟨valid, canonical⟩ := decodeBlobPayload_ok ok; rw [← canonical] at call
  obtain ⟨same, requestOk, _, _, _, answer, unique⟩ := paired.invocation call valid; split at answer; · cases (Hydra.WP.EIO.pure_ok answer).1
  erw [requestOk] at answer; dsimp only at answer; cases query with
  | report _ => cases h : handlers.report? with | none => rw [h] at answer; cases (Hydra.WP.EIO.pure_ok answer).1 | some _ => rw [h] at answer; obtain ⟨c, _, inv, hchk, chk, rfl⟩ := serveBlobResult_ok answer; cases hchk; cases unique _ chk rfl; exact ⟨same, valid, chk, _, c, _, _, h, rfl, inv⟩
  | terminal _ => cases h : handlers.terminal? with | none => rw [h] at answer; cases (Hydra.WP.EIO.pure_ok answer).1 | some _ => rw [h] at answer; obtain ⟨c, _, inv, hchk, chk, rfl⟩ := serveBlobResult_ok answer; cases hchk; cases unique _ chk rfl; exact ⟨same, valid, chk, _, c, _, _, h, rfl, inv⟩
  | record _ _ => cases h : handlers.record? with | none => rw [h] at answer; cases (Hydra.WP.EIO.pure_ok answer).1 | some _ => rw [h] at answer; obtain ⟨c, _, inv, hchk, chk, rfl⟩ := serveBlobResult_ok answer; cases hchk; cases unique _ chk rfl; exact ⟨same, valid, chk, _, c, _, _, h, rfl, inv⟩
  | openSource _ => cases h : handlers.openSource? with | none => rw [h] at answer; cases (Hydra.WP.EIO.pure_ok answer).1 | some _ => rw [h] at answer; obtain ⟨c, _, inv, hchk, chk, rfl⟩ := serveBlobResult_ok answer; cases hchk; cases unique _ chk rfl; exact ⟨same, valid, chk, _, c, _, _, h, rfl, inv⟩
/-- Observable non-OK outcomes of `serveBlobResult` for a given `notFound` message. -/
public inductive BlobRefusal {Header Seal : Type} (notFound : String) (op : IO (Journal.BlobChunkResult Header Seal)) (before after : World) : _root_.Grpc.Status → Prop where
  /-- The reader reported no slice at the requested position. -/ | absent (observed : op before = .ok .absent after) : BlobRefusal notFound op before after { code := .notFound, message := notFound }
  /-- The reader declined the slice under its reconstruction budget. -/ | tooLarge (observed : op before = .ok .tooLarge after) : BlobRefusal notFound op before after (.resourceExhausted "blob range exceeds budget")
  /-- The reader threw an IO exception. -/ | failed (e : IO.Error) (observed : op before = .error e after) : BlobRefusal notFound op before after (.unavailable "blob range read failed")
/-- Expected server status for a blob query when the handler is absent or refuses. -/
@[expose] public def BlobFailure (handlers : BlobHandlers) (attempt : Journal.Attempt) (offset serverBudget : Nat) (before after : World) : BlobQuery → _root_.Grpc.Status → Prop
  | .report o, rpc => (handlers.report? = none ∧ before = after ∧ rpc = { code := .unimplemented, message := "report chunks unsupported" }) ∨ ∃ r, handlers.report? = some r ∧ BlobRefusal "the exact report range is not retained" (r attempt o offset maxChunkBytes maxMetadataBytes) before after rpc
  | .terminal c, rpc => (handlers.terminal? = none ∧ before = after ∧ rpc = { code := .unimplemented, message := "terminal chunks unsupported" }) ∨ ∃ r, handlers.terminal? = some r ∧ BlobRefusal "no retained terminal at this report count" (r attempt c offset maxChunkBytes serverBudget) before after rpc
  | .record o f, rpc => (handlers.record? = none ∧ before = after ∧ rpc = { code := .unimplemented, message := "record chunks unsupported" }) ∨ ∃ r, handlers.record? = some r ∧ BlobRefusal "no retained record at this position" (r attempt o f offset maxChunkBytes serverBudget) before after rpc
  | .openSource n, rpc => (handlers.openSource? = none ∧ before = after ∧ rpc = { code := .unimplemented, message := "open source chunks unsupported" }) ∨ ∃ r, handlers.openSource? = some r ∧ BlobRefusal "no open source at this ordinal" (r attempt n offset maxChunkBytes serverBudget) before after rpc
private theorem serveBlobResult_refusal {Header Seal : Type} {attempt : Journal.Attempt} {query : BlobQuery} {offset limit budget : Nat} {notFound : String}
    {read : IO (Journal.BlobChunkResult Header Seal)} {check : Journal.BlobChunk Header Seal → Except String BlobPayload} {s t : World} {rpc : _root_.Grpc.Status} (refusal : BlobRefusal notFound read s t rpc) :
    serveBlobResult attempt query offset limit budget notFound read check s = .ok (ByteArray.empty, rpc) t := by
  unfold serveBlobResult; cases refusal with | absent h => exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨.ok .absent, t, by rw [Hydra.WP.EIO.lift_BaseIO_eq, Hydra.WP.EIO.toBaseIO_eq_ok.mpr h], Hydra.WP.EIO.pure_eq _ _⟩ | tooLarge h => exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨.ok .tooLarge, t, by rw [Hydra.WP.EIO.lift_BaseIO_eq, Hydra.WP.EIO.toBaseIO_eq_ok.mpr h], Hydra.WP.EIO.pure_eq _ _⟩ | failed e h => exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨.error e, t, by rw [Hydra.WP.EIO.lift_BaseIO_eq, Hydra.WP.EIO.toBaseIO_eq_error.mpr h], Hydra.WP.EIO.pure_eq _ _⟩
/-- An unconfigured or refusing blob handler returns the expected gRPC status with an empty payload. -/
public theorem refused_blob (base : _root_.Grpc.Server) {handlers : BlobHandlers} {id : JournalAuthority.Id} {attempt : Journal.Attempt} {query : BlobQuery} {offset serverBudget : Nat} {s t : World} {rpc : _root_.Grpc.Status}
    (small : (encodeBlobRequest attempt query offset maxChunkBytes).size ≤ maxRequestBytes) (fitsPacket : (ReadMethod.wrap .blob id.val (encodeBlobRequest attempt query offset maxChunkBytes)).size ≤ maxRequestBytes + ReadMethod.blob.allowance)
    (envelope : ReadMethod.blob.unwrap (ReadMethod.wrap .blob id.val (encodeBlobRequest attempt query offset maxChunkBytes)) = .ok (id.val, encodeBlobRequest attempt query offset maxChunkBytes))
    (decoded : decodeBlobRequest (encodeBlobRequest attempt query offset maxChunkBytes) serverBudget = .ok (attempt, query, offset, maxChunkBytes)) (observed : BlobFailure handlers attempt offset serverBudget s t query rpc) :
    ∃ handler, (registerBlobChunks base handlers (some id) serverBudget).methods.back? = some ⟨service, ReadMethod.blob.qualified, .clientStream handler⟩ ∧ handler #[ReadMethod.wrap .blob id.val (encodeBlobRequest attempt query offset maxChunkBytes)] s = .ok (ByteArray.empty, rpc) t := by
  delta registerBlobChunks registerRead at *; change ∃ handler, (Array.push (_ : Array _root_.Grpc.ServiceMethod) _).back? = _ ∧ _; rw [Array.back?_push]; refine ⟨_, rfl, ?_⟩
  change ((if _ then _ else _) : IO _) s = _; split; · exact False.elim (Nat.not_lt_of_le fitsPacket (by assumption))
  erw [envelope]; simp only [beq_self_eq_true, ↓reduceIte]; refine Hydra.WP.EIO.bind_ok_iff.mpr ⟨(ByteArray.empty, rpc), t, ?_, ?_⟩
  · change ((if _ then _ else _) : IO _) s = _; split; · exact False.elim (Nat.not_lt_of_le small (by assumption))
    erw [decoded]; dsimp only; cases query <;> rcases observed with ⟨hnone, rfl, rfl⟩ | ⟨_, hsome, refusal⟩ <;> first | (simp only [hnone]; exact Hydra.WP.EIO.pure_eq _ _) | (simp only [hsome]; exact serveBlobResult_refusal refusal)
  · cases query <;> rcases observed with ⟨_, rfl, rfl⟩ | ⟨_, _, refusal⟩ <;> first | exact Hydra.WP.EIO.pure_eq _ _ | (cases refusal <;> exact Hydra.WP.EIO.pure_eq _ _)
private theorem decoded_of_callBlobM {endpoint : Endpoint} {deadline : Nat} {id : JournalAuthority.Id} {attempt : Journal.Attempt} {query : BlobQuery} {offset budget : Nat} {s t : World} {echo : Option String} {payload : BlobPayload}
    (ok : Returns ((callBlobM attempt query offset budget).run ⟨endpoint, deadline, some id⟩) s (.ok (echo, payload)) t) : DecodedBlob endpoint deadline id attempt query offset budget s t echo payload := by
  unfold Returns callBlobM at ok
  rcases readM_bind_ok ok with ⟨⟨_, bytes⟩, _, call, rest⟩ | ⟨_, _, err⟩ <;> [ (unfold liftInvalidReply liftReadIO at rest; rcases readM_bind_ok rest with ⟨dec, _, hDec, hRet⟩ | ⟨_, _, err⟩); cases err ]
  · obtain ⟨hd, rfl⟩ := Hydra.WP.EIO.pure_ok hDec; obtain ⟨hr, rfl⟩ := Hydra.WP.EIO.pure_ok hRet; cases hr
    cases h : decodeBlobPayload attempt query offset budget bytes with | error _ => rw [h] at hd; cases hd | ok _ => rw [h] at hd; cases hd; exact ⟨bytes, call, h⟩
  · cases err
private theorem callBlobM_ok {endpoint : Endpoint} {deadline : Nat} {id : JournalAuthority.Id} {attempt : Journal.Attempt} {query : BlobQuery} {offset budget : Nat} {s t : World} {echo : Option String} {payload : BlobPayload}
    (dec : DecodedBlob endpoint deadline id attempt query offset budget s t echo payload) : (callBlobM attempt query offset budget).run ⟨endpoint, deadline, some id⟩ s = .ok (.ok (echo, payload)) t := by
  obtain ⟨bytes, call, d⟩ := dec; unfold callBlobM; refine Hydra.WP.EIO.bind_ok_iff.mpr ⟨.ok (echo, bytes), t, call, ?_⟩; unfold liftInvalidReply liftReadIO
  exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨.ok payload, t, by simp [d, Except.mapError]; exact Hydra.WP.EIO.pure_eq _ _, Hydra.WP.EIO.pure_eq _ _⟩
private theorem callBlobM_error {endpoint : Endpoint} {deadline : Nat} {id : JournalAuthority.Id} {attempt : Journal.Attempt} {query : BlobQuery} {offset budget : Nat} {s t : World} {err : ReadError}
    (failed : Returns (callRead endpoint deadline .blob (some id) (encodeBlobRequest attempt query offset maxChunkBytes)) s (.error err) t) : (callBlobM attempt query offset budget).run ⟨endpoint, deadline, some id⟩ s = .ok (.error err) t :=
  Hydra.WP.EIO.bind_ok_iff.mpr ⟨.error err, t, failed, Hydra.WP.EIO.pure_eq _ _⟩
private theorem try_callBlobM_ok {α : Type} {act : ReadM α} {h : ReadError → ReadM α} {env : ReadEnv} {s t : World} {v : α}
    (ok : (tryCatch act h : ReadM α).run env s = .ok (.ok v) t) (throws : ∀ e, ∃ err, h e = throw err) : act.run env s = .ok (.ok v) t := by
  obtain ⟨inner, _, hCall, hCatch⟩ := Hydra.WP.EIO.bind_ok ok; cases inner with
  | ok => obtain ⟨hv, rfl⟩ := Hydra.WP.EIO.pure_ok hCatch; cases hv; exact hCall
  | error e => obtain ⟨err, he⟩ := throws e; dsimp only at hCatch; rw [he] at hCatch; change Pure.pure (f := IO) (Except.error err) _ = _ at hCatch; cases (Hydra.WP.EIO.pure_ok hCatch).1
private theorem complete_trace_pin {r : ReportRanges.Request} {fs : List ReportRanges.Fragment} {sess : ReportRanges.Session r} {data : ByteArray}
    (tr : ReportRanges.Trace r fs sess) (nonempty : fs ≠ []) (sizeEq : sess.bytes.size = data.size)
    (sup : ∃ first, fs.getLast nonempty = first ∧ ∀ f ∈ fs, f.chunk.header.source = first.chunk.header.source → ReportRanges.Supplies r first.chunk.header.source data f) :
    sess.bytes = data := by
  obtain ⟨later, first, eqrev⟩ : ∃ later first, fs = later ++ [first] := by cases fs using List.reverseRecOn with | nil => contradiction | append_singleton l f => exact ⟨l, f, rfl⟩
  obtain ⟨firstOff, hdr⟩ := (eqrev ▸ tr).first_header; obtain ⟨f0, hLast, hSup⟩ := sup; have sameF : f0 = first := by simpa [eqrev] using hLast.symm
  subst f0
  have pin : ∀ h, sess.header = some h → ∀ f ∈ fs, f.chunk.header.source = h.source := by
    clear sizeEq eqrev firstOff hdr hSup sameF nonempty later first
    induction tr with
    | start => simp [ReportRanges.Session.start]
    | @step prior _ _ _ prev accepted ih =>
      unfold ReportRanges.Session.accept at accepted; split at accepted <;> [rename_i valid; contradiction]
      cases accepted; intro h hh g mem; cases old : prior.header with
      | none => cases prev with
        | start => simp only [List.mem_cons, List.not_mem_nil, or_false] at mem; subst mem; simp only [old, Option.getD_none, Option.some.injEq] at hh; subst h; rfl
        | step _ a => unfold ReportRanges.Session.accept at a; split at a <;> cases a; simp at old
      | some h0 =>
        simp only [old, Option.getD_some, Option.some.injEq] at hh; subst h
        rcases List.mem_cons.mp mem with rfl | earlier
        · simp [ReportRanges.Session.valid, old, ReportRanges.Header.agrees] at valid; grind
        · exact ih h0 old g earlier
  exact Journal.retained_report_of_complete_prefix data sess.bytes (tr.prefix fun f mem => hSup f mem (by simpa [eqrev] using pin _ hdr f mem)) sizeEq

end Hydra.Evaluator.Grpc.Qualified

namespace Hydra.Evaluator.Grpc.Chunk
open PageWire
open ReportRanges (World Fragment Returns)

/-- A qualified report-chunk call and canonical decode at one byte offset. -/
public def Decoded (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal offset budget : Nat) (s t : World) (echo : Option String) (c : BytesChunk) : Prop :=
  Qualified.DecodedBlob endpoint deadline id attempt (.report ordinal) offset budget s t echo (.report c)
/-- Match every successful report-chunk reply to the registered `report?` handler. -/
public def Paired (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal clientBudget : Nat) (base : _root_.Grpc.Server)
    (handlers : BlobHandlers) (reader : Journal.BlobChunks (Journal.ReportHeader ByteArray) (Journal.Terminal ByteArray)) (server : JournalAuthority.Id) (serverBudget : Nat) : Prop :=
  handlers.report? = some reader ∧ ∀ offset, Qualified.PairedBlob endpoint deadline id attempt (.report ordinal) offset clientBudget base handlers server serverBudget
/-- Keep occurrences, even when several fragments have equal payloads. -/
public def covering (i : Nat) (fs : List Fragment) : List Fragment := ReportRanges.BlobRange.covering (·.chunk.offset) (·.chunk.bytes) i fs.reverse

section
variable {endpoint : Endpoint} {deadline ordinal clientBudget serverBudget : Nat} {attempt : Journal.Attempt} {id server : JournalAuthority.Id}
  {base : _root_.Grpc.Server} {handlers : BlobHandlers} {reader : Journal.BlobChunks (Journal.ReportHeader ByteArray) (Journal.Terminal ByteArray)} {read : Nat → IO (Except ReadError Fragment)}

private theorem fits {offset budget : Nat} {c : BytesChunk} (valid : validateBlobPayload attempt (.report ordinal) offset maxChunkBytes budget (.report c) = .ok ()) : c.header.size ≤ budget := by
  simp (zetaHave := true) only [validateBlobPayload, validateRangePosition, BlobPayload.queryOf, Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at valid
  grind
/-- Connect `Fallback.UsesClient` to a decoded report-chunk observation. -/
public theorem decoded_of_callBlob {offset : Nat} {s t : World} {f : Fragment} (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget) (ok : Returns (read offset) s (.ok f) t) : Decoded endpoint deadline id attempt ordinal offset clientBudget s t f.echo f.chunk := by
  rw [client] at ok
  rcases readM_bind_ok ok with ⟨⟨_, payload⟩, _, call, rest⟩ | ⟨_, _, err⟩
  · cases payload with
    | report _ => obtain ⟨hf, rfl⟩ := Hydra.WP.EIO.pure_ok rest; cases hf; exact Qualified.decoded_of_callBlobM call
    | _ => cases (Hydra.WP.EIO.pure_ok rest).1
  · cases err
/-- A decoded native success corresponds to the `report?` callback on the same attempt, ordinal and offset. -/
public theorem associated {offset : Nat} {s t : World} {f : Fragment} (paired : Paired endpoint deadline id attempt ordinal clientBudget base handlers reader server serverBudget) (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget) (ok : Returns (read offset) s (.ok f) t) :
    server = id ∧ f.chunk.header.size ≤ clientBudget ∧ f.chunk.header.size ≤ serverBudget ∧ ∃ a b, Returns (reader attempt ordinal offset maxChunkBytes maxMetadataBytes) a (.chunk f.chunk) b := by
  obtain ⟨same, vc, vs, _, _, a, b, hrep, hpay, invoked⟩ := Qualified.associated_blob (paired.2 offset) (decoded_of_callBlob client ok); cases hpay; rw [paired.1] at hrep; cases hrep; exact ⟨same, fits vc, fits vs, a, b, invoked⟩
/-- Discharge the decoded delivery premise for the exact client selected by the range fallback. -/
public theorem delivered (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget) (paired : Paired endpoint deadline id attempt ordinal clientBudget base handlers reader server serverBudget) :
    ReportRanges.History.Delivered (Fallback.request (some id) attempt ordinal) read reader maxMetadataBytes := fun _ _ _ _ ok => (associated paired client ok).2.2.2
/-- Assemble the serving premise used by the restart and acknowledgement laws. -/
public theorem ranged {limit : Nat} {state : Hydra.AuthorityPromotion.State Remote.PageHistory.Entry} {s t u v : World} {echo : Option String} {result : BytesResult}
    (valid : 0 < limit ∧ limit ≤ maxPageReports) (budget : Returns (liftM endpoint.deadline : IO Nat) s deadline t) (trace : Fallback.Exhausted endpoint deadline (some id) attempt ordinal limit t u)
    (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget) (pulled : Returns (ReportRanges.pullM (Fallback.request (some id) attempt ordinal) (Fallback.fuel clientBudget) (retryRange (some id) read) ReadError.invalidReply) u (.ok (echo, result)) v)
    (paired : Paired endpoint deadline id attempt ordinal clientBudget base handlers reader server serverBudget) (storage : ∀ offset a chunk b, Returns (reader attempt ordinal offset maxChunkBytes maxMetadataBytes) a (.chunk chunk) b →
      ∃ snap, Remote.PageHistory.Served state attempt snap ∧ ReportRanges.History.readChunk (Fallback.request (some id) attempt ordinal) snap.source snap.rows snap.terminal offset = some chunk) :
    server = id ∧ echo = some id.val ∧ Fallback.Ranged state reader maxMetadataBytes endpoint id attempt ordinal limit clientBudget s v := by
  obtain ⟨_, _, _, calls, _, done, _, label, _⟩ := ReportRanges.pull_trace pulled; refine ⟨?_, label, valid, deadline, t, u, read, echo, result, budget, trace, client, pulled, delivered client paired, storage⟩
  cases calls with | start => cases done | step _ _ success _ => rcases Fallback.retry_success success with d | ⟨_, _, _, _, _, _, r⟩ <;> exact (associated paired client ‹_›).1
/-- A completed qualified report pull returns one installed page with unique byte coverage. -/
public theorem byte_coverage {limit : Nat} {s t u v : World} {echo : Option String} {result : BytesResult} (valid : 0 < limit ∧ limit ≤ maxPageReports) (budget : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (trace : Fallback.Exhausted endpoint deadline (some id) attempt ordinal limit t u) (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget)
    (pulled : Returns (ReportRanges.pullM (Fallback.request (some id) attempt ordinal) (Fallback.fuel clientBudget) (retryRange (some id) read) ReadError.invalidReply) u (.ok (echo, result)) v) (paired : Paired endpoint deadline id attempt ordinal clientBudget base handlers reader server serverBudget) :
    ∃ fs session source marker, ReportRanges.Calls (Fallback.request (some id) attempt ordinal) (retryRange (some id) read) u fs session v ∧ (readerAtAuthority endpoint id clientBudget).reader.readPage attempt ordinal limit s = .ok (.page ⟨attempt, source, ordinal, #[⟨ordinal, session.bytes⟩], marker⟩) v ∧
      ∀ i (h : i < session.bytes.size), ∃ g, covering i fs = [g] ∧ g.chunk.bytes[i - g.chunk.offset]? = some session.bytes[i] ∧ ∃ a b, Returns (reader attempt ordinal g.chunk.offset maxChunkBytes maxMetadataBytes) a (.chunk g.chunk) b := by
  have deliv : ∀ {fs0 session0 v0}, ReportRanges.Calls (Fallback.request (some id) attempt ordinal) (retryRange (some id) read) u fs0 session0 v0 →
      ∀ g ∈ fs0, ∃ a b, Returns (reader attempt ordinal g.chunk.offset maxChunkBytes maxMetadataBytes) a (.chunk g.chunk) b := by
    intro _ _ _ calls0; induction calls0 with
    | start => simp
    | @step _ _ g _ _ _ _ _ ret acc ih => intro h mem; exact List.mem_cons.mp mem |>.elim (by rintro rfl; rw [(ReportRanges.Session.checked acc).2.2.2.1]; exact Fallback.retry_delivered (delivered client paired) _ _ _ _ ret) (ih h)
  have linked := Fallback.linked valid budget trace client pulled
  obtain ⟨fs, session, _, calls, tr, done, rfl, _, _⟩ := ReportRanges.pull_trace pulled; unfold ReportRanges.Session.finish at done
  split at done; · contradiction
  split at done
  · cases done; refine ⟨fs, session, _, _, calls, linked, fun i hi => ?_⟩; obtain ⟨g, mem, cov, _, _, eq⟩ := tr.byte_coverage hi
    exact ⟨g, cov, eq.symm.trans (getElem?_pos session.bytes i hi), deliv calls g mem⟩
  · contradiction

end
end Hydra.Evaluator.Grpc.Chunk

namespace Hydra.Evaluator.Grpc.OpenSource
open PageWire
open ReportRanges (World Returns Session Trace Supplies)

/-- The range reducer treats the snapshot as its header and the source as payload. -/
public def fragment (echo : Option String) (c : Journal.OpenSourceChunk) : ReportRanges.Fragment := ⟨echo, ⟨c.attempt, c.ordinal, c.offset, ⟨c.header.sourceSize, c.header.snapshot⟩, none, c.bytes⟩⟩
/-- A qualified open-source call and canonical decode at one byte offset. -/
public def Decoded (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal offset budget : Nat) (s t : World) (echo : Option String) (c : Journal.OpenSourceChunk) : Prop :=
  Qualified.DecodedBlob endpoint deadline id attempt (.openSource ordinal) offset budget s t echo (.openSource c)
/-- Match every successful open-source reply to the registered `openSource?` handler. -/
public def Paired (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal clientBudget : Nat) (base : _root_.Grpc.Server)
    (handlers : BlobHandlers) (reader : Journal.BlobChunks Journal.OpenSourceHeader Empty) (server : JournalAuthority.Id) (serverBudget : Nat) : Prop :=
  handlers.openSource? = some reader ∧ ∀ offset, Qualified.PairedBlob endpoint deadline id attempt (.openSource ordinal) offset clientBudget base handlers server serverBudget
/-- Each served slice at this open frontier reflects the protected source. -/
public def Slices (reader : Journal.BlobChunks Journal.OpenSourceHeader Empty) (attempt : Journal.Attempt) (ordinal serverBudget : Nat) (snapshot source : ByteArray) : Prop :=
  ∀ offset a c b, Returns (reader attempt ordinal offset maxChunkBytes serverBudget) a (.chunk c) b → c.header.snapshot = snapshot → c.header.sourceSize = source.size ∧ c.bytes = source.extract offset (offset + maxChunkBytes)

section
variable {endpoint : Endpoint} {deadline ordinal clientBudget : Nat} {attempt : Journal.Attempt} {id : JournalAuthority.Id} {absent : _root_.Grpc.Status}

private theorem checked {offset budget : Nat} {c : Journal.OpenSourceChunk} (valid : validateBlobPayload attempt (.openSource ordinal) offset maxChunkBytes budget (.openSource c) = .ok ()) :
    c.attempt = attempt ∧ c.ordinal = ordinal ∧ c.offset = offset ∧ c.header.sourceSize ≤ budget := by
  simp (zetaHave := true) only [validateBlobPayload, validateBoundedRange, validateRangePosition, BlobPayload.queryOf, Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at valid
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, BlobQuery.ordinal] at *; grind
/-- One decoded open-source slice came from the paired reader at that offset. -/
public theorem associated {serverBudget offset : Nat} {server : JournalAuthority.Id} {base : _root_.Grpc.Server} {handlers : BlobHandlers} {reader : Journal.BlobChunks Journal.OpenSourceHeader Empty}
    {s t : World} {c : Journal.OpenSourceChunk} {echo : Option String} (paired : Paired endpoint deadline id attempt ordinal clientBudget base handlers reader server serverBudget)
    (decoded : Decoded endpoint deadline id attempt ordinal offset clientBudget s t echo c) : server = id ∧ c.header.sourceSize ≤ clientBudget ∧ c.header.sourceSize ≤ serverBudget ∧ ∃ a b, Returns (reader attempt ordinal offset maxChunkBytes serverBudget) a (.chunk c) b := by
  obtain ⟨same, vc, vs, _, _, a, b, hop, hpay, invoked⟩ := Qualified.associated_blob (paired.2 offset) decoded; cases hpay; rw [paired.1] at hop; cases hop; exact ⟨same, (checked vc).2.2.2, (checked vs).2.2.2, a, b, invoked⟩
/-- Single-step open-source range call adapter wrapped for `pullBlobM`. -/
public def openRead (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal clientBudget : Nat) (absent : _root_.Grpc.Status) (offset : Nat) (_ : Unit) : IO (Except ReadError (ReportRanges.Fragment × Unit)) := do
  let res ← (do try callBlobM attempt (.openSource ordinal) offset clientBudget catch | .status rpc => throw (ReadError.status (if offset == 0 && (rpc.code == .unimplemented || rpc.code == .notFound) then absent else rpc)) | err => throw err : ReadM _).run ⟨endpoint, deadline, some id⟩
  match res with | .error err => return .error err | .ok (echo, .openSource c) => return .ok (fragment echo c, ()) | .ok _ => return .error (.invalidReply "unexpected blob payload kind")
private theorem openRead_ok {offset : Nat} {s t : World} {frag : ReportRanges.Fragment} {u : Unit} (ok : Returns (openRead endpoint deadline id attempt ordinal clientBudget absent offset ()) s (.ok (frag, u)) t) :
    ∃ tag c, Decoded endpoint deadline id attempt ordinal offset clientBudget s t tag c ∧ frag = fragment tag c := by
  unfold Returns openRead at ok; obtain ⟨res, _, hTry, hMatch⟩ := Hydra.WP.EIO.bind_ok ok; rcases res with err | ⟨tag, payload⟩; · cases (Hydra.WP.EIO.pure_ok hMatch).1
  cases payload with
  | openSource c => obtain ⟨hp, rfl⟩ := Hydra.WP.EIO.pure_ok hMatch; cases hp; exact ⟨tag, c, Qualified.decoded_of_callBlobM (Qualified.try_callBlobM_ok hTry (fun e => by cases e <;> exact ⟨_, rfl⟩)), rfl⟩
  | report _ | terminal _ | record _ => cases (Hydra.WP.EIO.pure_ok hMatch).1
/-- Any successful `readOpenSource` produces an unmarked page at the requested ordinal. -/
public theorem readOpenSource_page {s t : World} {echo : Option String} {result : BytesResult} (ok : Returns (readOpenSource endpoint deadline attempt ordinal (some id) clientBudget absent) s (.ok (echo, result)) t) :
    ∃ bytes, result = .page ⟨attempt, bytes, ordinal, #[], none⟩ := by
  unfold Returns readOpenSource at ok; obtain ⟨_, sess, ext, _, _, ⟨_, _, rfl, fin⟩, _⟩ := ReportRanges.pullBlobM_trace ok; cases ext; dsimp only at fin
  split at fin <;> [ (simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at fin; exact ⟨sess.bytes, fin.2.symm⟩) ; simp at fin ]
/-- Reconstruct the open source from paired slices using `pullBlobM_trace`. -/
public theorem reconstructed {serverBudget : Nat} {server : JournalAuthority.Id} {base : _root_.Grpc.Server} {handlers : BlobHandlers} {reader : Journal.BlobChunks Journal.OpenSourceHeader Empty}
    {s t : World} {echo : Option String} {result : BytesResult} (paired : Paired endpoint deadline id attempt ordinal clientBudget base handlers reader server serverBudget)
    (ok : Returns (readOpenSource endpoint deadline attempt ordinal (some id) clientBudget absent) s (.ok (echo, result)) t) :
    server = id ∧ ∃ first a b, Returns (reader attempt ordinal 0 maxChunkBytes serverBudget) a (.chunk first) b ∧ first.attempt = attempt ∧ first.ordinal = ordinal ∧ first.offset = 0 ∧
      first.header.sourceSize ≤ clientBudget ∧ first.header.sourceSize ≤ serverBudget ∧ ∀ source, Slices reader attempt ordinal serverBudget first.header.snapshot source → echo = some id.val ∧ source.size ≤ clientBudget ∧ source.size ≤ serverBudget ∧ result = .page ⟨attempt, source, ordinal, #[], none⟩ := by
  unfold Returns readOpenSource at ok; obtain ⟨fs, sess, ext, calls, tr, ⟨_, _, eqfs, fin⟩, _⟩ := ReportRanges.pullBlobM_trace ok; cases ext
  change ReportRanges.BlobCalls _ (openRead endpoint deadline id attempt ordinal clientBudget absent) () s fs sess () t at calls
  have each : ∀ {fs' sess' ext' after'} (bc : ReportRanges.BlobCalls ⟨some id.val, attempt, ordinal, maxChunkBytes⟩ (openRead endpoint deadline id attempt ordinal clientBudget absent) () s fs' sess' ext' after'),
      ∀ f ∈ fs', ∃ u v tag c, Decoded endpoint deadline id attempt ordinal f.chunk.offset clientBudget u v tag c ∧ f = fragment tag c := by
    intro _ _ _ _ bc; induction bc with | start => simp | @step _ _ _ _ _ _ _ _ _ ret acc ih =>
      intro g mem; rcases List.mem_cons.mp mem with rfl | prev
      · obtain ⟨tag, c, dec, eq⟩ := openRead_ok ret; rw [(ReportRanges.Session.checked acc).2.2.2.1]; exact ⟨_, _, tag, c, dec, eq⟩
      · exact ih g prev
  obtain ⟨_, firstFrag, hLast⟩ : ∃ later firstFrag, fs = later ++ [firstFrag] := by cases fs using List.reverseRecOn with | nil => cases eqfs | append_singleton l f => exact ⟨l, f, rfl⟩
  obtain ⟨zeroOff, hdr⟩ := (hLast ▸ tr).first_header; obtain ⟨_, _, _, first, dec0, eq0⟩ := each calls firstFrag (by rw [hLast]; simp)
  rw [zeroOff] at dec0; obtain ⟨same, cf, sf, a0, b0, resp0⟩ := associated paired dec0; obtain ⟨_, _, dOk0⟩ := dec0; obtain ⟨att0, ord0, off0, _⟩ := checked (Qualified.decodeBlobPayload_ok dOk0).1
  refine ⟨same, first, a0, b0, resp0, att0, ord0, off0, cf, sf, fun source stored => ?_⟩; dsimp only at fin; split at fin; case isFalse => simp at fin
  rename_i fullLen; have sizeEq : sess.bytes.size = first.header.sourceSize := by simpa [hdr, eq0, fragment] using beq_iff_eq.mp fullLen
  have len0 : first.header.sourceSize = source.size := (stored _ _ _ _ resp0 rfl).1
  have bytesEq := Qualified.complete_trace_pin tr (by rw [eqfs]; simp) (sizeEq.trans len0) ⟨firstFrag, by simp [hLast], fun f mem hPin _ _ _ => by
    obtain ⟨_, _, _, _, dec, rfl⟩ := each calls f mem; obtain ⟨_, _, _, _, _, resp⟩ := associated paired dec
    obtain ⟨len, slice⟩ := stored _ _ _ _ resp (hPin.trans (by rw [eq0]; rfl)); exact ⟨hPin, len, slice⟩⟩
  simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at fin
  exact ⟨fin.1.symm.trans (tr.position (by rw [eqfs]; exact List.mem_cons_self ..)).1, len0 ▸ cf, len0 ▸ sf, by rw [← fin.2, bytesEq]⟩
/-- Any failing open-source read after a continuing prefix propagates its error whenever fuel remains. -/
public theorem refused {fs : List ReportRanges.Fragment} {sess : Session ⟨some id.val, attempt, ordinal, maxChunkBytes⟩} {before mid after : World} {err : ReadError}
    (calls : ReportRanges.BlobCalls ⟨some id.val, attempt, ordinal, maxChunkBytes⟩ (openRead endpoint deadline id attempt ordinal clientBudget absent) () before fs sess () mid)
    (cont : ReportRanges.BlobContinuing (fun _ next frag => if next.bytes.size == next.header.elim 0 (·.size) then .ok (some (frag.echo, (.page ⟨attempt, next.bytes, ordinal, #[], none⟩ : BytesResult))) else .ok none) calls)
    (within : fs.length < rangeFuel clientBudget) (failed : Returns (callRead endpoint deadline .blob (some id) (encodeBlobRequest attempt (.openSource ordinal) sess.bytes.size maxChunkBytes)) mid (.error err) after)
    (direct : sess.bytes.size ≠ 0 ∨ ∀ rpc : _root_.Grpc.Status, err = .status rpc → rpc.code ≠ .unimplemented ∧ rpc.code ≠ .notFound) : Returns (readOpenSource endpoint deadline attempt ordinal (some id) clientBudget absent) before (.error err) after := by
  unfold Returns readOpenSource; refine ReportRanges.pullBlobM_error_step calls cont within ?_
  change Returns (openRead endpoint deadline id attempt ordinal clientBudget absent sess.bytes.size ()) mid (.error err) after; unfold Returns openRead
  refine Hydra.WP.EIO.bind_ok_iff.mpr ⟨.error err, after, Hydra.WP.EIO.bind_ok_iff.mpr ⟨.error err, after, Qualified.callBlobM_error failed, ?_⟩, Hydra.WP.EIO.pure_eq _ _⟩
  cases err with
  | status rpc =>
    rcases direct with nz | okC
    · simp [beq_eq_false_iff_ne.mpr nz]; exact Hydra.WP.EIO.pure_eq _ _
    · obtain ⟨h1, h2⟩ := okC rpc rfl; have h1' : (rpc.code == .unimplemented) = false := by cases h : rpc.code <;> first | exact absurd h h1 | rfl
      have h2' : (rpc.code == .notFound) = false := by cases h : rpc.code <;> first | exact absurd h h2 | rfl
      simp [h1', h2']; change Pure.pure (f := IO) (Except.error (ReadError.status rpc)) _ = _; exact Hydra.WP.EIO.pure_eq _ _
  | invalidRequest _ | transport _ | invalidReply _ => exact Hydra.WP.EIO.pure_eq _ _

end
end Hydra.Evaluator.Grpc.OpenSource

namespace Hydra.Evaluator.Grpc.TerminalRange
open PageWire
open ReportRanges (World Returns Session)

public abbrev State (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count : Nat) := Session ⟨some id.val, attempt, count, maxChunkBytes⟩
/-- Fragment projection for terminal range chunks. -/
public def frag (echo : Option String) (c : Journal.TerminalChunk) : ReportRanges.Fragment := ⟨echo, ⟨c.attempt, c.ordinal, c.offset, ⟨c.header.sourceSize + c.header.outcomeSize, c.header.snapshot⟩, none, c.bytes⟩⟩

/-- A qualified terminal call and canonical decode at one byte offset. -/
public def Decoded (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count offset budget : Nat) (s t : World) (echo : Option String) (c : Journal.TerminalChunk) : Prop :=
  Qualified.DecodedBlob endpoint deadline id attempt (.terminal count) offset budget s t echo (.terminal c)
/-- Match each successful qualified terminal reply to the registered `terminal?` handler. -/
public def Paired (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count clientBudget : Nat) (base : _root_.Grpc.Server)
    (handlers : BlobHandlers) (reader : Journal.BlobChunks Journal.TerminalHeader Empty) (server : JournalAuthority.Id) (serverBudget : Nat) : Prop :=
  handlers.terminal? = some reader ∧ ∀ offset, Qualified.PairedBlob endpoint deadline id attempt (.terminal count) offset clientBudget base handlers server serverBudget
/-- Every successful terminal callback serves the split and slice of the retained bytes. -/
public def Slices (reader : Journal.BlobChunks Journal.TerminalHeader Empty) (attempt : Journal.Attempt) (count serverBudget : Nat) (source outcome : ByteArray) : Prop :=
  ∀ offset a c b, Returns (reader attempt count offset maxChunkBytes serverBudget) a (.chunk c) b → c.header.sourceSize = source.size ∧ c.header.outcomeSize = outcome.size ∧ c.bytes = (source ++ outcome).extract offset (offset + maxChunkBytes)
/-- Observable refusals produced by the terminal reader, before transport. -/
public abbrev Refusal (op : IO (Journal.BlobChunkResult Journal.TerminalHeader Empty)) (before after : World) (rpc : _root_.Grpc.Status) : Prop := Qualified.BlobRefusal "no retained terminal at this report count" op before after rpc

section
variable {endpoint : Endpoint} {deadline count clientBudget : Nat} {attempt : Journal.Attempt} {id : JournalAuthority.Id}

private theorem fits {offset budget : Nat} {c : Journal.TerminalChunk} (valid : validateBlobPayload attempt (.terminal count) offset maxChunkBytes budget (.terminal c) = .ok ()) : c.header.sourceSize + c.header.outcomeSize ≤ budget := by
  simp (zetaHave := true) only [validateBlobPayload, validateBoundedRange, validateRangePosition, BlobPayload.queryOf, Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at valid
  grind
/-- The terminal reader returned this exact slice at the requested report count. -/
public theorem associated {serverBudget offset : Nat} {server : JournalAuthority.Id} {base : _root_.Grpc.Server} {handlers : BlobHandlers} {reader : Journal.BlobChunks Journal.TerminalHeader Empty}
    {s t : World} {c : Journal.TerminalChunk} {echo : Option String} (paired : Paired endpoint deadline id attempt count clientBudget base handlers reader server serverBudget)
    (decoded : Decoded endpoint deadline id attempt count offset clientBudget s t echo c) :
    server = id ∧ c.header.sourceSize + c.header.outcomeSize ≤ clientBudget ∧ c.header.sourceSize + c.header.outcomeSize ≤ serverBudget ∧ ∃ a b, Returns (reader attempt count offset maxChunkBytes serverBudget) a (.chunk c) b := by
  obtain ⟨same, vc, vs, _, _, a, b, hterm, hpay, invoked⟩ := Qualified.associated_blob (paired.2 offset) decoded; cases hpay; rw [paired.1] at hterm; cases hterm; exact ⟨same, fits vc, fits vs, a, b, invoked⟩
/-- At the final accepted slice, extract the retained source and outcome at the split. -/
public theorem completed {serverBudget : Nat} {server : JournalAuthority.Id} {base : _root_.Grpc.Server} {handlers : BlobHandlers} {reader : Journal.BlobChunks Journal.TerminalHeader Empty}
    {s t : World} {c : Journal.TerminalChunk} {echo : Option String} {source outcome : ByteArray} {prior next : State id attempt count}
    (paired : Paired endpoint deadline id attempt count clientBudget base handlers reader server serverBudget) (decoded : Decoded endpoint deadline id attempt count prior.bytes.size clientBudget s t echo c)
    (accepted : prior.accept (frag echo c) = some next) (done : next.bytes.size = c.header.sourceSize + c.header.outcomeSize) (prefixOk : prior.bytes = (source ++ outcome).extract 0 prior.bytes.size)
    (storage : ∀ a b raw, Returns (reader attempt count prior.bytes.size maxChunkBytes serverBudget) a (.chunk raw) b → raw.header.sourceSize = source.size ∧ raw.header.outcomeSize = outcome.size ∧ raw.bytes = (source ++ outcome).extract prior.bytes.size (prior.bytes.size + maxChunkBytes)) :
    server = id ∧ echo = some id.val ∧ next.bytes.extract 0 c.header.sourceSize = source ∧ next.bytes.extract c.header.sourceSize (c.header.sourceSize + c.header.outcomeSize) = outcome := by
  obtain ⟨same, _, _, a, b, read⟩ := associated paired decoded; obtain ⟨src, out, slice⟩ := storage a b c read; obtain ⟨label, _, _, _, _, length⟩ := ReportRanges.Session.checked accepted
  have append : next.bytes = prior.bytes ++ c.bytes := by
    unfold ReportRanges.Session.accept at accepted; split at accepted <;> [cases accepted; contradiction]
    split
    · change ByteArray.empty ++ prior.bytes ++ c.bytes = _; simp
    · rfl
  rw [append, Journal.append_report_chunk_preserves_prefix _ _ _ _ _ prefixOk slice]
  have enough : (source ++ outcome).size ≤ prior.bytes.size + maxChunkBytes := by rw [ByteArray.size_append, ← src, ← out, ← done, length]; exact Nat.min_le_left _ _
  have full : (source ++ outcome).extract 0 (prior.bytes.size + maxChunkBytes) = source ++ outcome := by ext1; rw [ByteArray.data_extract]; exact Array.extract_eq_self_of_le (by simpa [← ByteArray.size_data] using enough)
  rw [full, src, out]; exact ⟨same, label, ByteArray.extract_append_eq_left rfl, ByteArray.extract_append_eq_right rfl rfl⟩
private def termRead (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count clientBudget : Nat) (refused : _root_.Grpc.Status) (offset : Nat) (ext : Option Nat × Option Journal.TerminalChunk) :
    IO (Except (Sum ReadError _root_.Grpc.Status) (ReportRanges.Fragment × (Option Nat × Option Journal.TerminalChunk))) := do
  match ← (callBlobM attempt (.terminal count) offset clientBudget).run ⟨endpoint, deadline, some id⟩ with
  | .error (.status rpc) => if offset == 0 && rpc.code == .notFound then return .error (.inr rpc) else return .error (.inl (.status (if offset == 0 && rpc.code == .unimplemented then refused else rpc)))
  | .error failure => return .error (.inl failure) | .ok (echo, .terminal c) => if ext.1.any (· != c.header.sourceSize) then return .error (.inl (.invalidReply "terminal split changed")) else return .ok (frag echo c, (some c.header.sourceSize, some c))
  | .ok _ => return .error (.inl (.invalidReply "unexpected blob payload kind"))
private def termFinish (attempt : Journal.Attempt) (count : Nat) (ext : Option Nat × Option Journal.TerminalChunk) (sess : State id attempt count) (f : ReportRanges.Fragment) :
    Except (Sum ReadError _root_.Grpc.Status) (Option (Option String × BytesResult)) := match ext.2 with | some c => .ok ((terminalPage? attempt count c sess.bytes).map (f.echo, ·)) | none => .ok none
private theorem terminalRead_ok {absent : _root_.Grpc.Status} {offset : Nat} {boundary nextBoundary : Option Nat} {last? nextLast? : Option Journal.TerminalChunk} {s t : World} {f : ReportRanges.Fragment}
    (ok : Returns (termRead endpoint deadline id attempt count clientBudget absent offset (boundary, last?)) s (.ok (f, (nextBoundary, nextLast?))) t) :
    ∃ tag c, Decoded endpoint deadline id attempt count offset clientBudget s t tag c ∧ nextLast? = some c ∧ nextBoundary = some c.header.sourceSize ∧ f = frag tag c := by
  obtain ⟨res, _, hCall, hMatch⟩ := Hydra.WP.EIO.bind_ok ok; rcases res with err | ⟨tag, payload⟩
  · cases err <;> first | (dsimp only at hMatch; split at hMatch <;> cases (Hydra.WP.EIO.pure_ok hMatch).1) | cases (Hydra.WP.EIO.pure_ok hMatch).1
  cases payload with
  | terminal c =>
    dsimp only at hMatch; split at hMatch
    · cases (Hydra.WP.EIO.pure_ok hMatch).1
    · obtain ⟨hp, rfl⟩ := Hydra.WP.EIO.pure_ok hMatch; cases hp; exact ⟨tag, c, Qualified.decoded_of_callBlobM hCall, rfl, rfl, rfl⟩
  | report _ | record _ | openSource _ => cases (Hydra.WP.EIO.pure_ok hMatch).1
/-- An installed qualified terminal read that returns a sealed page recovers the retained source and outcome. -/
public theorem reassembled {serverBudget : Nat} {server : JournalAuthority.Id} {base : _root_.Grpc.Server} {handlers : BlobHandlers} {reader : Journal.BlobChunks Journal.TerminalHeader Empty}
    {absent : _root_.Grpc.Status} {s t : World} {echo : Option String} {source outcome : ByteArray} {p : Journal.Page ByteArray ByteArray ByteArray}
    (paired : Paired endpoint deadline id attempt count clientBudget base handlers reader server serverBudget) (stored : Slices reader attempt count serverBudget source outcome)
    (ok : Returns (readTerminal endpoint deadline attempt count (some id) clientBudget absent) s (.ok (echo, .page p)) t) (closed : p.terminal.isSome) :
    server = id ∧ echo = some id.val ∧ source.size + outcome.size ≤ clientBudget ∧ source.size + outcome.size ≤ serverBudget ∧ p = ⟨attempt, source, count, #[], some ⟨count, outcome⟩⟩ := by
  unfold Returns readTerminal at ok; obtain ⟨res, _, pulled, ret⟩ := Hydra.WP.EIO.bind_ok ok; rcases res with (err | rpc) | ⟨tag, page⟩
  · cases (Hydra.WP.EIO.pure_ok ret).1
  · obtain ⟨_, openEq⟩ := OpenSource.readOpenSource_page ret; cases openEq; simp at closed
  obtain ⟨hr, rfl⟩ := Hydra.WP.EIO.pure_ok ret; cases hr
  obtain ⟨fs, sess, ext, calls, tr, ⟨_, _, eqfs, fin⟩, _⟩ := ReportRanges.pullBlobM_trace pulled; rcases ext with ⟨_, _⟩
  change ReportRanges.BlobCalls _ (termRead endpoint deadline id attempt count clientBudget absent) (none, none) s fs sess _ _ at calls
  have each : ∀ {fs' sess' ext' after'} (bc : ReportRanges.BlobCalls ⟨some id.val, attempt, count, maxChunkBytes⟩ (termRead endpoint deadline id attempt count clientBudget absent) (none, none) s fs' sess' ext' after'),
      ∀ f ∈ fs', ∃ u v tag c, Decoded endpoint deadline id attempt count f.chunk.offset clientBudget u v tag c ∧ f = frag tag c := by
    intro _ _ _ _ bc; induction bc with | start => simp | @step _ _ _ _ _ _ _ _ _ ret acc ih =>
      intro g mem; rcases List.mem_cons.mp mem with rfl | prev
      · obtain ⟨tag, c, dec, _, _, eq⟩ := terminalRead_ok ret; rw [(ReportRanges.Session.checked acc).2.2.2.1]; exact ⟨_, _, tag, c, dec, eq⟩
      · exact ih g prev
  cases calls with | start => cases eqfs | @step _ _ _ _ _ _ _ _ prevCalls retLast accLast =>
    cases eqfs; obtain ⟨_, c, decLast, rfl, _, _⟩ := terminalRead_ok retLast; dsimp only [termFinish, terminalPage?] at fin
    split at fin
    · rename_i fullLen; simp only [Option.map, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at fin; obtain ⟨rfl, eqPage⟩ := fin
      obtain ⟨same, cf, sf, _, _, resp0⟩ := associated paired decLast; obtain ⟨src, dst, _⟩ := stored _ _ _ _ resp0
      have bytesEq := Qualified.complete_trace_pin (data := source ++ outcome) tr (by simp) (by rw [beq_iff_eq.mp fullLen, ByteArray.size_append, src, dst]) ⟨_, rfl, fun f mem _ _ _ _ => by
        obtain ⟨_, _, _, _, dec', rfl⟩ := each (.step prevCalls retLast accLast) f mem; obtain ⟨_, _, _, _, _, resp'⟩ := associated paired dec'; obtain ⟨src', dst', slice'⟩ := stored _ _ _ _ resp'
        exact ⟨‹_›, by simp only [frag, ByteArray.size_append, src', dst'], slice'⟩⟩
      rw [bytesEq, src, dst, ByteArray.extract_append_eq_left rfl, ByteArray.extract_append_eq_right rfl rfl] at eqPage
      exact ⟨same, (tr.position (List.mem_cons_self ..)).1, by rwa [src, dst] at cf, by rwa [src, dst] at sf, by cases eqPage; rfl⟩
    · simp at fin
/-- For a matching identity and accepted request, the installed handler sends the reader's refusal with an empty payload. -/
public theorem refused_reply (base : _root_.Grpc.Server) {serverBudget offset : Nat} {handlers : BlobHandlers} {reader : Journal.BlobChunks Journal.TerminalHeader Empty} {s t : World}
    (hTerm : handlers.terminal? = some reader) (small : (encodeBlobRequest attempt (.terminal count) offset maxChunkBytes).size ≤ maxRequestBytes)
    (fitsPacket : (ReadMethod.wrap .blob id.val (encodeBlobRequest attempt (.terminal count) offset maxChunkBytes)).size ≤ maxRequestBytes + ReadMethod.blob.allowance)
    (envelope : ReadMethod.blob.unwrap (ReadMethod.wrap .blob id.val (encodeBlobRequest attempt (.terminal count) offset maxChunkBytes)) = .ok (id.val, encodeBlobRequest attempt (.terminal count) offset maxChunkBytes))
    (decoded : decodeBlobRequest (encodeBlobRequest attempt (.terminal count) offset maxChunkBytes) serverBudget = .ok (attempt, .terminal count, offset, maxChunkBytes))
    {rpc : _root_.Grpc.Status} (observed : Refusal (reader attempt count offset maxChunkBytes serverBudget) s t rpc) :
    ∃ handler, (registerBlobChunks base handlers (some id) serverBudget).methods.back? = some ⟨service, ReadMethod.blob.qualified, .clientStream handler⟩ ∧ handler #[ReadMethod.wrap .blob id.val (encodeBlobRequest attempt (.terminal count) offset maxChunkBytes)] s = .ok (ByteArray.empty, rpc) t :=
  Qualified.refused_blob base small fitsPacket envelope decoded (.inr ⟨reader, hTerm, observed⟩)
/-- At offset zero only NOT_FOUND runs the open-source fallback. -/
public theorem first_status {s t u : World} {refused rpc : _root_.Grpc.Status} {result : Except ReadError (Option String × BytesResult)} (small : (encodeBlobRequest attempt (.terminal count) 0 maxChunkBytes).size ≤ maxRequestBytes)
    (unary : Returns (readUnary endpoint deadline ReadMethod.blob.qualified (ReadMethod.wrap .blob id.val (encodeBlobRequest attempt (.terminal count) 0 maxChunkBytes)) (maxPageBytes + ReadMethod.blob.allowance)) s (.error (.status rpc)) t)
    (next : Returns (if rpc.code == .notFound then readOpenSource endpoint deadline attempt count (some id) clientBudget rpc else pure (.error (.status (if rpc.code == .unimplemented then refused else rpc)))) t result u) :
    Returns (readTerminal endpoint deadline attempt count (some id) clientBudget refused) s result u := by
  have call : Returns (callRead endpoint deadline .blob (some id) (encodeBlobRequest attempt (.terminal count) 0 maxChunkBytes)) s (.error (.status rpc)) t := by unfold Returns; rw [Qualified.callRead_qualified small]; exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨_, _, unary, Hydra.WP.EIO.pure_eq _ _⟩
  have termErr : Returns (termRead endpoint deadline id attempt count clientBudget refused 0 (none, none)) s
      (.error (if rpc.code == .notFound then .inr rpc else .inl (.status (if rpc.code == .unimplemented then refused else rpc)))) t := by
    refine Hydra.WP.EIO.bind_ok_iff.mpr ⟨.error (.status rpc), t, Qualified.callBlobM_error call, ?_⟩
    simp; split <;> exact Hydra.WP.EIO.pure_eq _ _
  unfold Returns readTerminal ReportRanges.pullBlobM; cases hfuel : rangeFuel clientBudget with | zero => exact absurd hfuel (by unfold rangeFuel; omega) | succ m =>
    refine Hydra.WP.EIO.bind_ok_iff.mpr ⟨.error (if rpc.code == .notFound then .inr rpc else .inl (.status (if rpc.code == .unimplemented then refused else rpc))), t, ?_, ?_⟩
    · rw [ReportRanges.pullBlobM.go.eq_2]; exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨_, t, termErr, by dsimp only; exact Hydra.WP.EIO.pure_eq _ _⟩
    · by_cases hnf : (rpc.code == .notFound) <;> [simp [hnf] at next ⊢; simp [hnf] at next ⊢] <;> exact next
/-- A chain of qualified terminal calls ending in a unary error at a positive byte offset. -/
public inductive Interrupted (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count budget : Nat) (failure : ReadError) (t : World) : State id attempt count → Option Nat → World → Nat → Prop where
  /-- The exact request at the retained offset fails on the qualified route. -/ | stop {prior : State id attempt count} {boundary s} (later : prior.bytes.size ≠ 0) (small : (encodeBlobRequest attempt (.terminal count) prior.bytes.size maxChunkBytes).size ≤ maxRequestBytes)
      (unary : Returns (readUnary endpoint deadline ReadMethod.blob.qualified (ReadMethod.wrap .blob id.val (encodeBlobRequest attempt (.terminal count) prior.bytes.size maxChunkBytes)) (maxPageBytes + ReadMethod.blob.allowance)) s (.error failure) t) :
      Interrupted endpoint deadline id attempt count budget failure t prior boundary s 1
  /-- Advance only after decoding and accepting an incomplete slice with the same split. -/ | more {prior next : State id attempt count} {boundary : Option Nat} {s u echo c n} (read : Decoded endpoint deadline id attempt count prior.bytes.size budget s u echo c)
      (same : boundary.any (· != c.header.sourceSize) = false) (accepted : prior.accept (frag echo c) = some next) (partialRead : next.bytes.size ≠ c.header.sourceSize + c.header.outcomeSize)
      (tail : Interrupted endpoint deadline id attempt count budget failure t next (some c.header.sourceSize) u n) : Interrupted endpoint deadline id attempt count budget failure t prior boundary s (n + 1)
private theorem interrupted_go {refused : _root_.Grpc.Status} {failure : ReadError} {t : World} {prior : State id attempt count} {boundary : Option Nat} {last? : Option Journal.TerminalChunk} {fs : List ReportRanges.Fragment} {s a : World} {m : Nat}
    (bc : ReportRanges.BlobCalls ⟨some id.val, attempt, count, maxChunkBytes⟩ (termRead endpoint deadline id attempt count clientBudget refused) (none, none) s fs prior (boundary, last?) a)
    (cont : ReportRanges.BlobContinuing (termFinish attempt count) bc) (rem : Interrupted endpoint deadline id attempt count clientBudget failure t prior boundary a m) (fit : fs.length + m ≤ rangeFuel clientBudget) :
    Returns (ReportRanges.pullBlobM ⟨some id.val, attempt, count, maxChunkBytes⟩ (rangeFuel clientBudget) (none, none) (.inl (.invalidReply "terminal range budget exhausted")) (fun msg => .inl (.invalidReply msg)) (termRead endpoint deadline id attempt count clientBudget refused) (termFinish attempt count)) s (.error (.inl failure)) t := by
  induction rem generalizing fs last? with
  | @stop prior _ a later small unary =>
    refine ReportRanges.pullBlobM_error_step bc cont (by omega) ?_
    have call : Returns (callRead endpoint deadline .blob (some id) (encodeBlobRequest attempt (.terminal count) prior.bytes.size maxChunkBytes)) a (.error failure) t := by unfold Returns; rw [Qualified.callRead_qualified small]; exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨_, _, unary, Hydra.WP.EIO.pure_eq _ _⟩
    unfold Returns termRead; refine Hydra.WP.EIO.bind_ok_iff.mpr ⟨.error failure, t, Qualified.callBlobM_error call, ?_⟩; cases failure <;> simp [beq_eq_false_iff_ne.mpr later] <;> exact Hydra.WP.EIO.pure_eq _ _
  | @more prior next boundary a u echo c _ read same accepted partialRead _ ih =>
    have hStep : ∀ {prevLast? : Option Journal.TerminalChunk}, Returns (termRead endpoint deadline id attempt count clientBudget refused prior.bytes.size (boundary, prevLast?)) a (.ok (frag echo c, (some c.header.sourceSize, some c))) u := by
      intro prevLast?; unfold Returns termRead; refine Hydra.WP.EIO.bind_ok_iff.mpr ⟨.ok (echo, .terminal c), u, Qualified.callBlobM_ok read, ?_⟩; simp [same]; exact Hydra.WP.EIO.pure_eq _ _
    refine ih (last? := some c) (.step bc hStep accepted) ?_ (by simp at fit ⊢; omega)
    exact .step (returned := hStep) (accepted := accepted) cont (by simp [termFinish, terminalPage?, beq_eq_false_iff_ne.mpr partialRead])
/-- A later unary error ends terminal reconstruction with the same error and final IO state. -/
public theorem interrupted {n : Nat} {s t : World} {failure : ReadError} {refused : _root_.Grpc.Status} (calls : Interrupted endpoint deadline id attempt count clientBudget failure t (.start _) none s n) (within : n ≤ rangeFuel clientBudget) :
    Returns (readTerminal endpoint deadline attempt count (some id) clientBudget refused) s (.error failure) t := by
  unfold Returns readTerminal; exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨.error (.inl failure), t, interrupted_go .start .start calls (by simpa using within), Hydra.WP.EIO.pure_eq _ _⟩
/-- The public authority reader returns the retained terminal under the original limit and deadline. -/
public theorem readPage {serverBudget limit : Nat} {server : JournalAuthority.Id} {base : _root_.Grpc.Server} {handlers : BlobHandlers} {reader : Journal.BlobChunks Journal.TerminalHeader Empty}
    {absent : _root_.Grpc.Status} {s t u w v : World} {echo : Option String} {source outcome : ByteArray} {p : Journal.Page ByteArray ByteArray ByteArray}
    (valid : 0 < limit ∧ limit ≤ maxPageReports) (started : Returns (liftM endpoint.deadline : IO Nat) s deadline t) (exhausted : Fallback.Exhausted endpoint deadline (some id) attempt count limit t u)
    (missing : Returns (readRanges endpoint deadline attempt count (some id) clientBudget) u (.error (0, .status absent)) w) (code : absent.code = .notFound) (paired : Paired endpoint deadline id attempt count clientBudget base handlers reader server serverBudget)
    (stored : Slices reader attempt count serverBudget source outcome) (terminal : Returns (readTerminal endpoint deadline attempt count (some id) clientBudget absent) w (.ok (echo, .page p)) v) (closed : p.terminal.isSome) :
    server = id ∧ source.size + outcome.size ≤ clientBudget ∧ source.size + outcome.size ≤ serverBudget ∧ (readerAtAuthority endpoint id clientBudget).reader.readPage attempt count limit s = .ok (.page ⟨attempt, source, count, #[], some ⟨count, outcome⟩⟩) v := by
  obtain ⟨same, label, cf, sf, recovered⟩ := reassembled paired stored terminal closed; rw [label, recovered] at terminal; exact ⟨same, cf, sf, Fallback.terminal_linked valid started exhausted missing code terminal⟩
/-- A failed positive-offset terminal call ends the public read. -/
public theorem readPage_interrupted {limit n : Nat} {absent : _root_.Grpc.Status} {s t u w v : World} {failure : ReadError}
    (valid : 0 < limit ∧ limit ≤ maxPageReports) (started : Returns (liftM endpoint.deadline : IO Nat) s deadline t) (exhausted : Fallback.Exhausted endpoint deadline (some id) attempt count limit t u)
    (missing : Returns (readRanges endpoint deadline attempt count (some id) clientBudget) u (.error (0, .status absent)) w) (code : absent.code = .notFound) (calls : Interrupted endpoint deadline id attempt count clientBudget failure v (.start _) none w n) (within : n ≤ rangeFuel clientBudget) :
    (readerAtAuthority endpoint id clientBudget).reader.readPage attempt count limit s = .error (Fallback.readerError failure) v := Fallback.terminal_failed valid started exhausted missing code (interrupted calls within)

end
end Hydra.Evaluator.Grpc.TerminalRange

namespace Hydra.Evaluator.Grpc.RecordRange
open PageWire
open ReportRanges (World Returns Session Trace Fragment)

/-- A qualified record-component call and canonical decode at one field and byte offset. -/
public def Decoded (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal : Nat) (field : Journal.RecordField) (offset budget : Nat) (s t : World) (echo : Option String) (c : Journal.RecordChunk) : Prop :=
  Qualified.DecodedBlob endpoint deadline id attempt (.record ordinal field) offset budget s t echo (.record c)
/-- Match successful replies to the registered `record?` handler on the same component request. -/
public def Paired (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal clientBudget : Nat) (base : _root_.Grpc.Server) (handlers : BlobHandlers)
    (reader : Journal.Attempt → Nat → Journal.RecordField → Nat → Nat → Nat → IO (Journal.BlobChunkResult Journal.RecordBlobHeader Journal.RecordSeal)) (server : JournalAuthority.Id) (serverBudget : Nat) : Prop :=
  handlers.record? = some reader ∧ ∀ field offset, Qualified.PairedBlob endpoint deadline id attempt (.record ordinal field) offset clientBudget base handlers server serverBudget
/-- The report and the combination of source and observed outcome are charged separately. -/
public def Fits (budget : Nat) (c : Journal.RecordChunk) : Prop := c.header.reportSize ≤ budget ∧ c.header.sourceSize + c.terminal.elim 0 (·.outcomeSize) ≤ budget

private theorem checked {attempt : Journal.Attempt} {ordinal offset budget : Nat} {field : Journal.RecordField} {c : Journal.RecordChunk} (valid : validateBlobPayload attempt (.record ordinal field) offset maxChunkBytes budget (.record c) = .ok ()) :
    c.header.field = field ∧ c.offset = offset ∧ Fits budget c := by
  simp (zetaHave := true) only [validateBlobPayload, validateRangePosition, BlobPayload.queryOf, Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at valid
  cases hq : BlobQuery.record c.ordinal c.header.field == BlobQuery.record ordinal field
  · simp [hq] at valid
  · simp [hq, BlobQuery.ordinal] at valid; by_cases hp : (c.attempt = attempt ∧ c.ordinal = ordinal) ∧ c.offset = offset
    · simp [hp] at valid; cases hs : c.size? <;> [simp [hs] at valid; skip]; simp [hs] at valid
      by_cases hl : ((validSnapshot c.header.snapshot = true ∧ c.header.reportSize ≤ budget) ∧ c.header.sourceSize + c.terminal.elim 0 (·.outcomeSize) ≤ budget) ∧ validRangeSlice offset maxChunkBytes ‹_› c.bytes = true
      · change ((c.ordinal == ordinal) && (c.header.field == field)) = true at hq; exact ⟨beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hq).2, hp.2, hl.1.1.2, hl.1.2⟩
      · simp [hl] at valid
    · simp [hp] at valid

/-- Identify the exact component returned by the paired reader. -/
public theorem associated {endpoint : Endpoint} {deadline ordinal clientBudget serverBudget offset : Nat} {attempt : Journal.Attempt} {id server : JournalAuthority.Id} {base : _root_.Grpc.Server} {handlers : BlobHandlers}
    {reader : Journal.Attempt → Nat → Journal.RecordField → Nat → Nat → Nat → IO (Journal.BlobChunkResult Journal.RecordBlobHeader Journal.RecordSeal)} {s t : World} {field : Journal.RecordField} {c : Journal.RecordChunk} {echo : Option String}
    (paired : Paired endpoint deadline id attempt ordinal clientBudget base handlers reader server serverBudget) (decoded : Decoded endpoint deadline id attempt ordinal field offset clientBudget s t echo c) :
    server = id ∧ c.header.field = field ∧ c.offset = offset ∧ Fits clientBudget c ∧ Fits serverBudget c ∧ ∃ a b, Returns (reader attempt ordinal field offset maxChunkBytes serverBudget) a (.chunk c) b := by
  obtain ⟨same, vc, vs, _, _, a, b, hrec, hpay, invoked⟩ := Qualified.associated_blob (paired.2 field offset) decoded
  cases hpay; rw [paired.1] at hrec; cases hrec; obtain ⟨sel, cur, fc⟩ := checked vc; exact ⟨same, sel, cur, fc, (checked vs).2.2, a, b, invoked⟩

/-- A promised reader and the server can have different budgets. -/
public theorem compatible {cap clientBudget serverBudget : Nat} {c : Journal.RecordChunk} (client : cap ≤ clientBudget) (provider : cap ≤ serverBudget) (admitted : Fits cap c) :
    Fits clientBudget c ∧ Fits serverBudget c ∧ (∀ n ≤ cap, n ≤ rangeFuel clientBudget * maxChunkBytes ∧ n ≤ rangeFuel serverBudget * maxChunkBytes) := by
  have covers : ∀ b, b ≤ rangeFuel b * maxChunkBytes := by intro b; unfold rangeFuel maxChunkBytes; omega
  exact ⟨⟨admitted.1.trans client, admitted.2.trans client⟩, ⟨admitted.1.trans provider, admitted.2.trans provider⟩, fun _ h => ⟨h.trans (client.trans (covers _)), h.trans (provider.trans (covers _))⟩⟩

/-- A single protected read, shared by all component cursors. -/
public structure Pull where
  /-- Evaluator serving this record. -/ endpoint : Endpoint
  /-- Absolute deadline shared across all calls. -/ deadline : Nat
  /-- Requested journal authority. -/ id : JournalAuthority.Id
  /-- Attempt owning this record. -/ attempt : Journal.Attempt
  /-- Report ordinal in this attempt. -/ ordinal : Nat
  /-- Client reconstruction byte budget. -/ clientBudget : Nat
  /-- Base server before registering blob handlers. -/ base : _root_.Grpc.Server
  /-- Registered blob handlers. -/ handlers : BlobHandlers
  /-- Installed record component reader. -/ reader : Journal.Attempt → Nat → Journal.RecordField → Nat → Nat → Nat → IO (Journal.BlobChunkResult Journal.RecordBlobHeader Journal.RecordSeal)
  /-- Authority configured on the server. -/ server : JournalAuthority.Id
  /-- Server reconstruction byte budget. -/ serverBudget : Nat

/-- Request position shared across all component pulls for `p`. -/ public def Pull.position (p : Pull) : ReportRanges.Request := ⟨some p.id.val, p.attempt, p.ordinal, maxChunkBytes⟩
/-- Unary pairing assumption for `p`. -/ public def Pull.matched (p : Pull) : Prop := Paired p.endpoint p.deadline p.id p.attempt p.ordinal p.clientBudget p.base p.handlers p.reader p.server p.serverBudget
/-- Storage correspondence required of one selected field. -/ public def Pull.stored (p : Pull) (kind : Journal.RecordField) (snapshot value : ByteArray) : Prop :=
  ∀ off a b raw, Returns (p.reader p.attempt p.ordinal kind off maxChunkBytes p.serverBudget) a (.chunk raw) b → raw.header.snapshot = snapshot ∧ Journal.RecordChunk.size? raw = some value.size ∧ raw.bytes = value.extract off (off + maxChunkBytes)

/-- All ranges of a record share these parameters, including the absolute deadline. -/
public structure Route where
  /-- Evaluator serving this record. -/ endpoint : Endpoint
  /-- Absolute deadline shared across all ranges. -/ deadline : Nat
  /-- Requested authority, absent on the legacy route. -/ authority : Option JournalAuthority.Id
  /-- Invocation and attempt number of the retained journal. -/ attempt : Journal.Attempt
  /-- Report position shared by all components. -/ ordinal : Nat
  /-- Reader reconstruction allowance in bytes. -/ budget : Nat

/-- Request position for a `Route`. -/ public def Route.position (r : Route) : ReportRanges.Request := ⟨r.authority.map (·.val), r.attempt, r.ordinal, maxChunkBytes⟩
/-- Project a qualified `Pull` to its underlying `Route`. -/ public def Pull.route (p : Pull) : Route := ⟨p.endpoint, p.deadline, some p.id, p.attempt, p.ordinal, p.clientBudget⟩
/-- Convert a record chunk into a `ReportRanges.Fragment` for the session reducer. -/ public def slice (echo : Option String) (c : Journal.RecordChunk) (offset size : Nat) : Fragment := ⟨echo, ⟨c.attempt, c.ordinal, offset, ⟨size, c.header.snapshot⟩, none, c.bytes⟩⟩
/-- One call at the accepted prefix length with matching decoder and session checks. -/
public def Step (r : Route) (field : Journal.RecordField) (prior next : Session r.position) (h k : RecordHeader) (a b : World) (c : Journal.RecordChunk) (size : Nat) : Prop :=
  ∃ payload echo, Returns (callRead r.endpoint r.deadline .blob r.authority (encodeBlobRequest r.attempt (.record r.ordinal field) prior.bytes.size maxChunkBytes)) a (.ok (echo, payload)) b ∧
    decodeBlobPayload r.attempt (.record r.ordinal field) prior.bytes.size r.budget payload = .ok (.record c) ∧ h.advance c = .ok k ∧ c.size? = some size ∧ prior.accept (slice echo c prior.bytes.size size) = some next

/-- In call order, including the final slice even for an empty field. -/
public inductive Component (r : Route) (field : Journal.RecordField) : Session r.position → RecordHeader → World → List Journal.RecordChunk → RecordHeader → ByteArray → World → Prop where
  /-- Stop on the first complete prefix. -/ | done {prior next h k a b c size} (read : Step r field prior next h k a b c size) (full : next.bytes.size = size) : Component r field prior h a [c] k next.bytes b
  /-- Continue at the next byte using the updated header. -/ | more {prior next h k a b c size cs final result t} (read : Step r field prior next h k a b c size) (incomplete : next.bytes.size ≠ size) (rest : Component r field next k b cs final result t) : Component r field prior h a (c :: cs) final result t

private def compRead (r : Route) (kind : Journal.RecordField) (refused : _root_.Grpc.Status) (offset : Nat) (st : RecordHeader × Nat) : IO (Except ReadError (Fragment × (RecordHeader × Nat))) := do
  match ← (do try callBlobM r.attempt (.record r.ordinal kind) offset r.budget catch | .status rpc => throw (ReadError.status (if st.1.identity.isNone && rpc.code == .unimplemented then refused else rpc)) | err => throw err : ReadM _).run ⟨r.endpoint, r.deadline, r.authority⟩ with
  | .error failure => return .error failure | .ok (echo, .record c) => match st.1.advance c, c.size? with | .error e, _ => return .error e | .ok _, none => return .error (.invalidReply "missing outcome") | .ok updated, some size => return .ok (slice echo c offset size, (updated, size))
  | .ok _ => return .error (.invalidReply "unexpected blob payload kind")

private theorem compRead_ok {r : Route} {kind : Journal.RecordField} {refused : _root_.Grpc.Status} {prior : Session r.position} {h k : RecordHeader} {size : Nat} {a b : World} {frag : Fragment}
    (ok : Returns (compRead r kind refused prior.bytes.size (h, 0)) a (.ok (frag, (k, size))) b) : ∀ {next}, prior.accept frag = some next → ∃ c, Step r kind prior next h k a b c size ∧ frag = slice frag.echo c prior.bytes.size size := by
  intro next accepted; obtain ⟨res, _, hTry, hMatch⟩ := Hydra.WP.EIO.bind_ok ok; rcases res with err | ⟨tag, payload⟩; · cases (Hydra.WP.EIO.pure_ok hMatch).1
  cases payload with
  | record c =>
    dsimp only at hMatch; cases hAdv : h.advance c <;> rw [hAdv] at hMatch; · cases (Hydra.WP.EIO.pure_ok hMatch).1
    cases hSz : c.size? <;> rw [hSz] at hMatch; · cases (Hydra.WP.EIO.pure_ok hMatch).1
    obtain ⟨hp, rfl⟩ := Hydra.WP.EIO.pure_ok hMatch; cases hp
    have hCall := Qualified.try_callBlobM_ok hTry (fun e => by cases e <;> exact ⟨_, rfl⟩)
    unfold callBlobM at hCall; rcases readM_bind_ok hCall with ⟨⟨_, payload⟩, _, call, rest⟩ | ⟨_, _, err⟩
    · unfold liftInvalidReply liftReadIO at rest; rcases readM_bind_ok rest with ⟨dec, _, hDec, hRet⟩ | ⟨_, _, err⟩
      · obtain ⟨hd, rfl⟩ := Hydra.WP.EIO.pure_ok hDec; obtain ⟨hr, rfl⟩ := Hydra.WP.EIO.pure_ok hRet; cases hr
        cases hDec' : decodeBlobPayload r.attempt (.record r.ordinal kind) prior.bytes.size r.budget payload with
        | error _ => rw [hDec'] at hd; cases hd
        | ok _ => rw [hDec'] at hd; cases hd; exact ⟨c, ⟨payload, tag, call, hDec', hAdv, hSz, accepted⟩, rfl⟩
      · cases err
    · cases err
  | report _ | terminal _ | openSource _ => cases (Hydra.WP.EIO.pure_ok hMatch).1
/-- Extract the chronological `Component` trace from a successful `readComponent` pull. -/
public theorem component_calls {r : Route} {kind : Journal.RecordField} {h k : RecordHeader} {a b : World} {refused : _root_.Grpc.Status} {bytes : ByteArray}
    (ok : Returns (readComponent r.endpoint r.deadline r.attempt r.ordinal r.authority r.budget refused kind h) a (.ok (k, bytes)) b) : ∃ cs, Component r kind (.start _) h a cs k bytes b := by
  unfold Returns readComponent at ok; obtain ⟨fs, sess, ext, calls, _, ⟨_, _, eqfs, fin⟩, _⟩ := ReportRanges.pullBlobM_trace ok; dsimp only at fin
  split at fin; case isFalse => simp at fin
  rename_i fullLen; simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at fin; obtain ⟨eqK, eqBytes⟩ := fin
  change ReportRanges.BlobCalls r.position (compRead r kind refused) (h, 0) a fs sess ext b at calls
  have build : ∀ {fs' sess' ext' b'}, ReportRanges.BlobCalls r.position (compRead r kind refused) (h, 0) a fs' sess' ext' b' → fs' ≠ [] → (∃ hdr, sess'.header = some hdr ∧ hdr.size = ext'.2) ∧
      ∀ {cs finalK finalBytes endWorld}, (sess'.bytes.size = ext'.2 ∧ cs = [] ∧ finalK = ext'.1 ∧ finalBytes = sess'.bytes ∧ endWorld = b') ∨ (sess'.bytes.size ≠ ext'.2 ∧ Component r kind sess' ext'.1 b' cs finalK finalBytes endWorld) → ∃ all, Component r kind (.start r.position) h a all finalK finalBytes endWorld := by
    intro _ _ _ _ bc _; induction bc with
    | start => contradiction
    | @step prior next f prevFs prevExt nextExt _ _ previous returned accepted ih =>
      rcases prevExt with ⟨_, prevSize⟩; rcases nextExt with ⟨_, nextSize⟩; obtain ⟨c, step, hFrag⟩ := compRead_ok returned accepted
      cases prevFs with
      | nil =>
        cases previous
        have hHdr : next.header = some ⟨c.header.snapshot, nextSize, none⟩ := by
          unfold ReportRanges.Session.accept at accepted; split at accepted; swap; contradiction; cases accepted; rw [hFrag]; rfl
        exact ⟨⟨_, hHdr, rfl⟩, fun {_ _ _ _} h => by rcases h with ⟨eqSz, rfl, rfl, rfl, rfl⟩ | ⟨neSz, tail⟩; exact ⟨[c], .done step eqSz⟩; exact ⟨c :: _, .more step neSz tail⟩⟩
      | cons _ _ =>
        obtain ⟨⟨hdr, hPrior, _⟩, prevBuild⟩ := ih (by simp)
        have hAcc : next.header = some hdr ∧ prior.bytes.size < hdr.size ∧ hdr.size = nextSize := by
          unfold ReportRanges.Session.accept at accepted; split at accepted; swap; contradiction
          rename_i valid; cases accepted; rw [hFrag] at valid; simp [ReportRanges.Session.valid, hPrior, ReportRanges.Header.agrees, slice] at valid; refine ⟨by simp [hPrior], ?_, ?_⟩ <;> grind
        exact ⟨⟨hdr, hAcc.1, hAcc.2.2⟩, fun {_ _ _ _} h => by rcases h with ⟨eqSz, rfl, rfl, rfl, rfl⟩ | ⟨neSz, tail⟩; exact prevBuild (.inr ⟨by omega, .done step eqSz⟩); exact prevBuild (.inr ⟨by omega, .more step neSz tail⟩)⟩
  exact (build calls (by rw [eqfs]; simp)).2 (.inl ⟨beq_iff_eq.mp fullLen, rfl, eqK.symm, eqBytes.symm, rfl⟩)
private theorem Component.headers {r : Route} {kind : Journal.RecordField} {prior : Session r.position} {h k : RecordHeader} {a b : World} {cs : List Journal.RecordChunk} {bytes : ByteArray} (run : Component r kind prior h a cs k bytes b) : cs.foldlM RecordHeader.advance h = .ok k := by
  induction run with | done read => obtain ⟨_, _, _, _, step, _⟩ := read; rw [List.foldlM_cons, step]; rfl | more read _ _ ih => obtain ⟨_, _, _, _, step, _⟩ := read; rw [List.foldlM_cons, step]; exact ih
private local instance : LawfulBEq Journal.RecordSeal where
  eq_of_beq := by rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq; change (a == x && (b == y && c == z)) = true at eq; simpa using eq
  rfl := by rintro ⟨a,b,c⟩; change (a == a && (b == b && c == c)) = true; simp
/-- An observed marker must persist, even if the first reply was open. -/
public def Agrees (earlier later : Journal.RecordChunk) : Prop := (earlier.header.sourceSize, earlier.header.reportSize, earlier.header.snapshot) = (later.header.sourceSize, later.header.reportSize, later.header.snapshot) ∧ ∀ marker, earlier.terminal = some marker → later.terminal = some marker
private def Bound (h : RecordHeader) (c : Journal.RecordChunk) : Prop := (∀ tag, h.identity = some tag → tag = (c.header.sourceSize, c.header.reportSize, c.header.snapshot)) ∧ ∀ marker, h.observed = some marker → c.terminal = some marker
private theorem advance_ok {h k : RecordHeader} {c : Journal.RecordChunk} (adv : h.advance c = .ok k) :
    (∀ tag, h.identity = some tag → tag = (c.header.sourceSize, c.header.reportSize, c.header.snapshot)) ∧ (∀ m, h.observed = some m → c.terminal = some m) ∧
    k.identity = some (c.header.sourceSize, c.header.reportSize, c.header.snapshot) ∧ k.observed = c.terminal ∧ (h.identity.isSome → k.initial = h.initial) ∧ (h.identity = none → k.initial = c.terminal) := by
  dsimp only [RecordHeader.advance] at adv
  split at adv; contradiction; rename_i idEq; split at adv; contradiction; rename_i unch
  cases adv; refine ⟨fun _ s => by simpa [s] using idEq, fun _ s => by symm; simpa [s] using unch, rfl, rfl, ?_, ?_⟩ <;> (cases hi : h.identity <;> simp_all)
private theorem consistent {h k : RecordHeader} {cs : List Journal.RecordChunk} (run : cs.foldlM RecordHeader.advance h = .ok k) : (∀ c ∈ cs, Bound h c) ∧ cs.Pairwise Agrees := by
  induction cs generalizing h with | nil => simp | cons c cs ih =>
    rw [List.foldlM_cons] at run; cases step : h.advance c with | error => rw [step] at run; cases run | ok next =>
      rw [step] at run; obtain ⟨bound, pairs⟩ := ih (h := next) run; obtain ⟨hid, hobs, kid, kobs, _, _⟩ := advance_ok step
      have later : ∀ d ∈ cs, Agrees c d := fun d mem => ⟨(bound d mem).1 _ kid, fun m hm => (bound d mem).2 m (kobs ▸ hm)⟩
      refine ⟨fun d mem => ?_, List.pairwise_cons.mpr ⟨later, pairs⟩⟩
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨hid, hobs⟩
      · exact ⟨fun tag s => (hid tag s).trans (later d rest).1, fun m s => (later d rest).2 m (hobs m s)⟩
/-- The exact native paths. Each field starts at zero and inherits the preceding field's header and final IO state. -/
public def Calls (r : Route) (a : World) (cs : List Journal.RecordChunk) (result : BytesResult) (b : World) : Prop :=
  ∃ xs ys first second source report u v, Component r .source (.start _) {} a xs first source u ∧ Component r .report (.start _) first u ys second report v ∧
    ∃ zs outcome, ((first.initial = none ∧ zs = [] ∧ outcome = .empty ∧ v = b) ∨ (first.initial.isSome ∧ ∃ last, Component r .outcome (.start _) second v zs last outcome b)) ∧ cs = xs ++ ys ++ zs ∧ result = recordPage r.attempt r.ordinal first.initial source report outcome
/-- All chunks across one native record pull share identity and preserve observed seals. -/
public theorem Calls.agree {r : Route} {a b : World} {cs : List Journal.RecordChunk} {result : BytesResult} (calls : Calls r a cs result b) : cs.Pairwise Agrees := by
  obtain ⟨xs, ys, _, second, _, _, _, _, x, y, _, _, path, rfl, _⟩ := calls; have both : (xs ++ ys).foldlM RecordHeader.advance {} = .ok second := by rw [List.foldlM_append, x.headers]; exact y.headers
  rcases path with ⟨_, rfl, _⟩ | ⟨_, _, z⟩ <;> [simpa using (consistent both).2; exact (consistent (by rw [List.foldlM_append, both]; exact z.headers)).2]
/-- Extract the unified `Calls` trace from a successful `readRecord` call. -/
public theorem calls {r : Route} {a b : World} {refused : _root_.Grpc.Status} {tag : Option String} {result : BytesResult} (ok : Returns (readRecord r.endpoint r.deadline r.attempt r.ordinal r.authority r.budget refused) a (.ok (tag, result)) b) :
    tag = r.position.authority ∧ ∃ cs, Calls r a cs result b ∧ cs.Pairwise Agrees := by
  unfold Returns readRecord readRecordM at ok; rw [readM_read_bind] at ok; obtain ⟨_ | ⟨first, source⟩, u, x, rest⟩ := Hydra.WP.EIO.bind_ok ok; · cases (Hydra.WP.EIO.pure_ok rest).1
  dsimp only at rest; obtain ⟨_ | ⟨second, report⟩, v, y, finish⟩ := Hydra.WP.EIO.bind_ok rest; · cases (Hydra.WP.EIO.pure_ok finish).1
  obtain ⟨xs, readX⟩ := component_calls (r := r) (kind := .source) (refused := refused) (h := {}) x; obtain ⟨ys, readY⟩ := component_calls (r := r) (kind := .report) (refused := refused) (h := first) y
  suffices tag = r.position.authority ∧ ∃ cs, Calls r a cs result b by obtain ⟨same, cs, tr⟩ := this; exact ⟨same, cs, tr, tr.agree⟩
  dsimp only [ExceptT.bindCont] at finish; split at finish
  · rename_i absent; change ReaderT.run (Pure.pure (f := ReadM) ByteArray.empty >>= _) ⟨r.endpoint, r.deadline, r.authority⟩ v = _ at finish; rw [readM_pure_bind] at finish; obtain ⟨hf, rfl⟩ := Hydra.WP.EIO.pure_ok finish; cases hf; exact ⟨rfl, _, xs, ys, first, second, source, report, _, _, readX, readY, [], .empty, .inl ⟨by simpa using absent, rfl, rfl, rfl⟩, rfl, rfl⟩
  · obtain ⟨outRes, w', z, done⟩ := Hydra.WP.EIO.bind_ok finish; cases outRes with | error => cases (Hydra.WP.EIO.pure_ok done).1 | ok pair =>
      obtain ⟨last, outcome⟩ := pair; dsimp only [ExceptT.bindCont] at done; change ReaderT.run (Pure.pure (f := ReadM) outcome >>= _) ⟨r.endpoint, r.deadline, r.authority⟩ w' = _ at done; rw [readM_pure_bind] at done
      obtain ⟨hd, rfl⟩ := Hydra.WP.EIO.pure_ok done; cases hd; obtain ⟨zs, readZ⟩ := component_calls (r := r) (kind := .outcome) (refused := refused) (h := second) z
      exact ⟨rfl, _, xs, ys, first, second, source, report, _, _, readX, readY, zs, outcome, .inr ⟨by cases eq : first.initial <;> simp_all, last, readZ⟩, rfl, rfl⟩
private theorem step_supplies {p : Pull} {field : Journal.RecordField} {p0 p1 : Session p.route.position} {h0 k0 : RecordHeader} {w0 w1 : World} {c : Journal.RecordChunk} {sz : Nat} {snapshot value : ByteArray}
    (matched : p.matched) (stored : p.stored field snapshot value) (step : Step p.route field p0 p1 h0 k0 w0 w1 c sz) : sz = value.size ∧ ∀ echo, ReportRanges.Supplies p.route.position snapshot value (slice echo c p0.bytes.size sz) := by
  obtain ⟨payload, _, call, dec, _, hSz, _⟩ := step; obtain ⟨_, _, _, _, _, i, j, resp⟩ := associated matched ⟨payload, call, dec⟩; obtain ⟨snap, width, sliceBytes⟩ := stored _ i j _ resp
  have wEq := Option.some.inj (hSz.symm.trans width); exact ⟨wEq, fun _ _ _ _ => ⟨snap, wEq, sliceBytes⟩⟩
private theorem Component.exact {p : Pull} {field : Journal.RecordField} {prior : Session p.route.position} {h k : RecordHeader} {a b : World} {cs : List Journal.RecordChunk} {bytes snapshot value : ByteArray} {fs : List Fragment}
    (matched : p.matched) (run : Component p.route field prior h a cs k bytes b) (stored : p.stored field snapshot value) (tr : Trace p.route.position fs prior) (prev : ∀ f ∈ fs, ReportRanges.Supplies p.route.position snapshot value f) : bytes = value := by
  induction run generalizing fs with
  | done step full => obtain ⟨wEq, sup⟩ := step_supplies matched stored step; obtain ⟨_, _, _, _, _, _, accepted⟩ := step; exact Journal.retained_report_of_complete_prefix value _ ((tr.step accepted).prefix fun f mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ sup _) (prev f)) (full.trans wEq)
  | more step _ _ ih => obtain ⟨_, sup⟩ := step_supplies matched stored step; obtain ⟨_, _, _, _, _, _, accepted⟩ := step; exact ih (.step tr accepted) fun f mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ sup _) (prev f)
private theorem Component.keeps_initial {r : Route} {kind : Journal.RecordField} {prior : Session r.position} {h k : RecordHeader} {a b : World} {cs : List Journal.RecordChunk} {bytes : ByteArray} (run : Component r kind prior h a cs k bytes b) (has : h.identity.isSome) : k.initial = h.initial := by
  induction run with
  | done step => obtain ⟨_, _, _, _, adv, _⟩ := step; exact (advance_ok adv).2.2.2.2.1 has
  | more step _ _ ih => obtain ⟨_, _, _, _, adv, _⟩ := step; obtain ⟨_, _, hid, _, keep, _⟩ := advance_ok adv; exact (ih (by simp [hid])).trans (keep has)
private theorem Component.initial_receipt {p : Pull} {kind : Journal.RecordField} {k : RecordHeader} {a b : World} {cs : List Journal.RecordChunk} {bytes : ByteArray} (matched : p.matched) (run : Component p.route kind (.start p.route.position) {} a cs k bytes b) :
    ∃ c, (∃ i j, Returns (p.reader p.attempt p.ordinal kind 0 maxChunkBytes p.serverBudget) i (.chunk c) j) ∧ k.initial = c.terminal := by
  have headStep : ∀ {next h1 w1 c sz} (step : Step p.route kind (.start p.route.position) next {} h1 a w1 c sz), ∃ i j, Returns (p.reader p.attempt p.ordinal kind 0 maxChunkBytes p.serverBudget) i (.chunk c) j ∧ h1.initial = c.terminal ∧ h1.identity.isSome := by
    intro _ _ w1 _ _ step; obtain ⟨_, _, call, dec, adv, _⟩ := step
    have call0 : Returns (callRead p.route.endpoint p.route.deadline .blob p.route.authority (encodeBlobRequest p.route.attempt (.record p.route.ordinal kind) 0 maxChunkBytes)) a _ w1 := call
    have dec0 : decodeBlobPayload p.route.attempt (.record p.route.ordinal kind) 0 p.route.budget _ = .ok (.record _) := dec
    obtain ⟨_, _, _, _, _, i, j, resp⟩ := associated matched ⟨_, call0, dec0⟩; obtain ⟨_, _, hid, _, _, eq⟩ := advance_ok adv; exact ⟨i, j, resp, eq rfl, by simp [hid]⟩
  cases run with
  | done step => obtain ⟨i, j, resp, eq, _⟩ := headStep step; exact ⟨_, ⟨i, j, resp⟩, eq⟩
  | more step _ rest => obtain ⟨i, j, resp, eq, has⟩ := headStep step; exact ⟨_, ⟨i, j, resp⟩, (rest.keeps_initial has).trans eq⟩
/-- Only pairing, codec and storage correspondence are needed after a successful native qualified read. -/
public theorem Pull.reconstructed {p : Pull} {a b : World} {refused : _root_.Grpc.Status} {tag : Option String} {result : PageWire.BytesResult} {snapshot binding report outcome : ByteArray}
    (ok : Returns (readRecord p.endpoint p.deadline p.attempt p.ordinal (some p.id) p.clientBudget refused) a (.ok (tag, result)) b) (matched : p.matched) (sourceAt : p.stored .source snapshot binding) (reportAt : p.stored .report snapshot report)
    (outcomeAt : ∀ first, (∃ i j, Returns (p.reader p.attempt p.ordinal .source 0 maxChunkBytes p.serverBudget) i (.chunk first) j) → first.terminal.isSome → p.stored .outcome snapshot outcome) :
    ∃ first, (∃ i j, Returns (p.reader p.attempt p.ordinal .source 0 maxChunkBytes p.serverBudget) i (.chunk first) j) ∧ result = .page ⟨p.attempt, binding, p.ordinal, #[⟨p.ordinal, report⟩], first.terminal.map fun m => ⟨m.reportCount, outcome⟩⟩ := by
  obtain ⟨_, _, trace, _⟩ := calls (r := p.route) ok; obtain ⟨_, _, first, _, _, _, _, _, readSource, readReport, _, _, path, _, rfl⟩ := trace
  have sEq := readSource.exact matched sourceAt .start (by simp); have rEq := readReport.exact matched reportAt .start (by simp); obtain ⟨firstChunk, receipt, hKeep⟩ := readSource.initial_receipt matched; refine ⟨firstChunk, receipt, ?_⟩
  rcases path with ⟨hOpen, rfl, rfl, _⟩ | ⟨_, _, readOutcome⟩
  · rw [hKeep] at hOpen; rw [hKeep, hOpen, sEq, rEq]; rfl
  · have oEq := readOutcome.exact matched (outcomeAt firstChunk receipt (by rwa [← hKeep])) .start (by simp); rw [← hKeep, sEq, rEq, oEq]; rfl

end Hydra.Evaluator.Grpc.RecordRange
end
