module

import HydraFoundationProof.WP
public import HydraEvaluationRpc.Grpc
public import HydraEvaluationRpcLaws.ReportRanges.Fallback
import all HydraEvaluationApi.Journal
import all HydraEvaluationRpc.Grpc
import all HydraEvaluationRpc.Grpc.Client
import all HydraEvaluationRpcLaws.ReportRanges.Fallback
import all HydraEvaluationLaws.ReportRanges.Reader
import all Grpc.Server

/-! Pair qualified journal range calls at the unified blob payload boundary.
The callback and client can enforce different reconstruction budgets. -/

open Hydra.Evaluator.Grpc (ReadEnv ReadM ReadError)
open Hydra.Evaluator.ReportRanges (World)
open Hydra.WP hiding World
open Std.WP

section
set_option experimental.vcgen true

private theorem BlobCalls.all {Ext : Type} {r : Hydra.Evaluator.ReportRanges.Request}
    {read : Nat → Ext → IO (Except ε (Hydra.Evaluator.ReportRanges.Fragment × Ext))}
    {initialExt ext : Ext} {s after : World} {fs : List Hydra.Evaluator.ReportRanges.Fragment} {sess : Hydra.Evaluator.ReportRanges.Session r}
    {P : Hydra.Evaluator.ReportRanges.Fragment → Prop}
    (step : ∀ {prior : Hydra.Evaluator.ReportRanges.Session r} {next f prevExt nextExt w0 w1},
      Hydra.Evaluator.ReportRanges.Returns (read prior.bytes.size prevExt) w0 (.ok (f, nextExt)) w1 →
      prior.accept f = some next → P f)
    (bc : Hydra.Evaluator.ReportRanges.BlobCalls r read initialExt s fs sess ext after) : ∀ f ∈ fs, P f := by
  induction bc with
  | start => simp
  | @step _ _ f _ _ _ _ _ _ ret acc ih =>
    intro g mem; rcases List.mem_cons.mp mem with rfl | prev
    · exact step ret acc
    · exact ih g prev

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
  unfold callRead callReadM; rw [ite_eq_right (Nat.not_lt_of_le small)]; dsimp only; rw [ReaderT.run_read_bind]; dsimp only [Bind.bind, ReaderT.bind, ReaderT.run, liftInvalidReply, liftReadIO, ExceptT.mk]
  rw [show readUnaryM kind.qualified (ReadMethod.wrap kind id.val packet) (maxPageBytes + kind.allowance)
      { endpoint := endpoint, deadline := deadline, authority := some id } =
      readUnary endpoint deadline kind.qualified (ReadMethod.wrap kind id.val packet) (maxPageBytes + kind.allowance) from by
    change ReaderT.run (readUnaryM kind.qualified (ReadMethod.wrap kind id.val packet) (maxPageBytes + kind.allowance)) _ = _
    unfold readUnary readUnaryM; rw [ReaderT.run_read_bind, ReaderT.run_read_bind]; rfl]; rfl

/-- Qualified success fixes the unary payload, request and IO boundary. -/
public theorem received {endpoint : Endpoint} {deadline : Nat} {kind : ReadMethod} {id : JournalAuthority.Id} {packet body : ByteArray} {echo : Option String} {s t : World}
    (call : Returns (callRead endpoint deadline kind (some id) packet) s (.ok (echo, body)) t) :
    Returns (readUnary endpoint deadline kind.qualified (ReadMethod.wrap kind id.val packet) (maxPageBytes + kind.allowance)) s (.ok (kind.echo id.val body)) t := by
  unfold Returns at call; by_cases hbig : maxRequestBytes < packet.size
  · unfold callRead callReadM at call; rw [ite_eq_left (by simp [hbig])] at call
    obtain ⟨_, hErr⟩ := ReaderT.exceptT_throw_bind_error call; cases hErr
  · rw [callRead_qualified (Nat.le_of_not_lt hbig)] at call; obtain ⟨_ | bs, _, hRead, hRest⟩ := EIO.bind_ok call
    · cases (EIO.pure_ok hRest).1
    · dsimp only [ExceptT.bindCont] at hRest; cases hex : ReadMethod.extract kind id bs with
      | error => simp [hex, Except.mapError] at hRest; cases (EIO.pure_ok hRest).1
      | ok _ => simp [hex, Except.mapError] at hRest; obtain ⟨hp, rfl⟩ := EIO.pure_ok hRest; cases hp; rw [(extracted hex).1] at hRead; exact hRead

/-- The newly installed qualified handler answered this singleton packet. -/
public def Served (listener : _root_.Grpc.Server) (kind : ReadMethod) (packet bytes : ByteArray) (a b : World) : Prop :=
  ∃ handler, listener.methods.back? = some ⟨service, kind.qualified, .clientStream handler⟩ ∧ handler #[packet] a = .ok (bytes, .ok) b

/-- Strip the authority wrapper without assuming the inner reader succeeded. -/
public theorem invoked {base : _root_.Grpc.Server} {kind : ReadMethod} {server id : JournalAuthority.Id} {handle : _root_.Grpc.UnaryHandler} {packet bytes body : ByteArray} {before after : World}
    (served : Served (registerRead base kind (some server) handle) kind packet bytes before after) (envelope : kind.unwrap packet = .ok (id.val, body)) :
    server = id ∧ ∃ reply, handle body before = .ok (reply, .ok) after ∧ bytes = kind.echo id.val reply := by
  obtain ⟨handler, installed, run⟩ := served; delta registerRead at installed; change (Array.push (_ : Array _root_.Grpc.ServiceMethod) _).back? = _ at installed; rw [Array.back?_push] at installed; cases installed
  change ((if _ then _ else _) : IO _) before = _ at run; split at run; · cases (EIO.pure_ok run).1
  erw [envelope] at run; simp only at run; apply Triple.of_ok run
  vcgen <;> simp_all [_root_.Grpc.Status.ok, _root_.Grpc.Status.mk.injEq, show (_root_.Grpc.StatusCode.ok == .ok) = true by decide]
  exact Subtype.ext ‹server.val = id.val›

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
  apply Triple.of_ok sent; unfold serveBlobResult
  vcgen <;> simp_all [_root_.Grpc.Status.ok, _root_.Grpc.Status.internal, _root_.Grpc.Status.resourceExhausted, _root_.Grpc.Status.unavailable]
  all_goals
    have hok : ∀ {e : Except String PUnit}, (∀ m, e ≠ .error m) → e = .ok () := fun {e} h => match e with | .ok () => rfl | .error m => (h m rfl).elim
    dsimp only [bytes] at *; simp_all [hok ‹∀ m, _ ≠ .error m›]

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
  erw [requestOk] at answer; dsimp only at answer
  cases query <;> [cases h : handlers.report?; cases h : handlers.terminal?; cases h : handlers.record?; cases h : handlers.openSource?] <;>
    (rw [h] at answer; first | cases congrArg (·.2.code) (EIO.pure_ok answer).1 | (obtain ⟨c, _, inv, hchk, chk, rfl⟩ := serveBlobResult_ok answer; cases hchk; cases unique _ chk rfl; exact ⟨same, valid, chk, _, c, _, _, h, rfl, inv⟩))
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
private theorem callBlobM_run_eq {endpoint : Endpoint} {deadline : Nat} {authority : Option JournalAuthority.Id} {attempt : Journal.Attempt} {query : BlobQuery} {offset budget : Nat} :
    (callBlobM attempt query offset budget).run ⟨endpoint, deadline, authority⟩ =
      (callRead endpoint deadline .blob authority (encodeBlobRequest attempt query offset maxChunkBytes) >>=
        ExceptT.bindCont fun p => Pure.pure (f := IO) (((decodeBlobPayload attempt query offset budget p.2).mapError ReadError.invalidReply).map (p.1, ·))) := by
  unfold callBlobM callRead liftInvalidReply liftReadIO; rw [ReaderT.run_bind]; change ExceptT.run (m := IO) _ = _; rw [ExceptT.run_bind]
  congr 2; funext x; cases x with | error => rfl | ok p =>
    dsimp only [ExceptT.bindCont, ExceptT.run_mk]; rw [ReaderT.run_bind]; dsimp only [ReaderT.run_pure]; rw [ExceptT.run_bind]
    dsimp only [ReaderT.run, ExceptT.run_mk]; cases decodeBlobPayload attempt query offset budget p.2 <;> simp [Except.mapError, Except.map]
private theorem decoded_of_callBlobM {endpoint : Endpoint} {deadline : Nat} {id : JournalAuthority.Id} {attempt : Journal.Attempt} {query : BlobQuery} {offset budget : Nat} {s t : World} {echo : Option String} {payload : BlobPayload}
    (ok : Returns ((callBlobM attempt query offset budget).run ⟨endpoint, deadline, some id⟩) s (.ok (echo, payload)) t) : DecodedBlob endpoint deadline id attempt query offset budget s t echo payload := by
  unfold Returns at ok; rw [callBlobM_run_eq] at ok; obtain ⟨_ | ⟨echo', bytes⟩, _, hCall, hRest⟩ := EIO.bind_ok ok
  · cases (EIO.pure_ok hRest).1
  · dsimp only [ExceptT.bindCont] at hRest; cases hd : decodeBlobPayload attempt query offset budget bytes with
    | error => simp [hd, Except.mapError, Except.map] at hRest; cases (EIO.pure_ok hRest).1
    | ok _ => simp [hd, Except.mapError, Except.map] at hRest; obtain ⟨hp, rfl⟩ := EIO.pure_ok hRest; cases hp; exact ⟨bytes, hCall, hd⟩
private theorem callBlobM_error {endpoint : Endpoint} {deadline : Nat} {id : JournalAuthority.Id} {attempt : Journal.Attempt} {query : BlobQuery} {offset budget : Nat} {s t : World} {err : ReadError}
    (failed : Returns (callRead endpoint deadline .blob (some id) (encodeBlobRequest attempt query offset maxChunkBytes)) s (.error err) t) : (callBlobM attempt query offset budget).run ⟨endpoint, deadline, some id⟩ s = .ok (.error err) t := by
  rw [callBlobM_run_eq, EIO.bind_of_ok _ failed]; exact EIO.pure_eq _ t
private theorem try_callBlobM_ok {α : Type} {act : ReadM α} {h : ReadError → ReadM α} {env : ReadEnv} {s t : World} {v : α}
    (ok : (tryCatch act h : ReadM α).run env s = .ok (.ok v) t) (throws : ∀ e, ∃ err, h e = throw err) : act.run env s = .ok (.ok v) t := by
  dsimp only [tryCatch, MonadExcept.tryCatch, MonadExceptOf.tryCatch, ExceptT.tryCatch, ReaderT.run] at ok
  obtain ⟨res, _, r, rest⟩ := EIO.bind_ok ok
  cases res with
  | error e => obtain ⟨err, he⟩ := throws e; simp [he] at rest; cases (EIO.pure_ok rest).1
  | ok a => obtain ⟨hv, rfl⟩ := EIO.pure_ok rest; cases hv; exact r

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
  rw [client] at ok; unfold Returns at ok; dsimp only at ok; rw [ReaderT.run_bind] at ok; change ExceptT.run (m := IO) _ s = _ at ok; rw [ExceptT.run_bind] at ok
  obtain ⟨_ | ⟨echo', pay⟩, _, hCall, hRest⟩ := EIO.bind_ok ok; · cases (EIO.pure_ok hRest).1
  cases pay with
  | report c => dsimp only [ReaderT.run, ExceptT.run_mk] at hRest; obtain ⟨hf, rfl⟩ := EIO.pure_ok hRest; cases hf; exact Qualified.decoded_of_callBlobM hCall
  | openSource _ | terminal _ | record _ => dsimp only at hRest; rw [ReaderT.run_throw, ExceptT.run_throw] at hRest; cases (EIO.pure_ok hRest).1
/-- A decoded native success corresponds to the `report?` callback on the same attempt, ordinal and offset. -/
public theorem associated {offset : Nat} {s t : World} {f : Fragment} (paired : Paired endpoint deadline id attempt ordinal clientBudget base handlers reader server serverBudget) (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget) (ok : Returns (read offset) s (.ok f) t) :
    server = id ∧ f.chunk.header.size ≤ clientBudget ∧ f.chunk.header.size ≤ serverBudget ∧ ∃ a b, Returns (reader attempt ordinal offset maxChunkBytes maxMetadataBytes) a (.chunk f.chunk) b := by
  obtain ⟨same, vc, vs, _, _, a, b, hrep, hpay, invoked⟩ := Qualified.associated_blob (paired.2 offset) (decoded_of_callBlob client ok); cases hpay; rw [paired.1] at hrep; cases hrep; exact ⟨same, fits vc, fits vs, a, b, invoked⟩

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
/-- Any failing open-source read after a continuing prefix propagates its error whenever fuel remains. -/
public theorem refused {fs : List ReportRanges.Fragment} {sess : Session ⟨some id.val, attempt, ordinal, maxChunkBytes⟩} {before mid after : World} {err : ReadError}
    (calls : ReportRanges.BlobCalls ⟨some id.val, attempt, ordinal, maxChunkBytes⟩ (openRead endpoint deadline id attempt ordinal clientBudget absent) () before fs sess () mid)
    (cont : ReportRanges.BlobContinuing (fun _ next frag => if next.bytes.size == next.header.elim 0 (·.size) then .ok (some (frag.echo, (.page ⟨attempt, next.bytes, ordinal, #[], none⟩ : BytesResult))) else .ok none) calls)
    (within : fs.length < rangeFuel clientBudget) (failed : Returns (callRead endpoint deadline .blob (some id) (encodeBlobRequest attempt (.openSource ordinal) sess.bytes.size maxChunkBytes)) mid (.error err) after)
    (direct : sess.bytes.size ≠ 0 ∨ ∀ rpc : _root_.Grpc.Status, err = .status rpc → rpc.code ≠ .unimplemented ∧ rpc.code ≠ .notFound) : Returns (readOpenSource endpoint deadline attempt ordinal (some id) clientBudget absent) before (.error err) after := by
  unfold Returns readOpenSource; refine ReportRanges.pullBlobM_error_step calls cont within ?_
  unfold Returns
  have hTry : (ReaderT.run (tryCatch (callBlobM attempt (.openSource ordinal) sess.bytes.size clientBudget) fun x =>
      match x with
      | ReadError.status rpc => throw (.status (if (sess.bytes.size == 0 && (rpc.code == .unimplemented || rpc.code == .notFound)) = true then absent else rpc))
      | err => throw err) { endpoint := endpoint, deadline := deadline, authority := some id }).run mid = .ok (.error err) after := by
    dsimp only [tryCatch, MonadExcept.tryCatch, MonadExceptOf.tryCatch, tryCatchThe, ExceptT.tryCatch, ExceptT.run_mk, ReaderT.run]
    erw [EIO.bind_of_ok _ (Qualified.callBlobM_error failed)]; dsimp only
    cases err with
    | status rpc =>
      rcases direct with nz | okC
      · simp only [beq_eq_false_iff_ne.mpr nz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact EIO.pure_eq _ _
      · obtain ⟨h1, h2⟩ := okC rpc rfl
        have hb1 : (rpc.code == _root_.Grpc.StatusCode.unimplemented) = false := by cases hc : rpc.code <;> first | exact (h1 hc).elim | rfl
        have hb2 : (rpc.code == _root_.Grpc.StatusCode.notFound) = false := by cases hc : rpc.code <;> first | exact (h2 hc).elim | rfl
        simp only [hb1, hb2, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact EIO.pure_eq _ _
    | _ => exact EIO.pure_eq _ _
  erw [EIO.bind_of_ok _ hTry]; exact EIO.pure_eq _ _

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
private def termRead (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count clientBudget : Nat) (refused : _root_.Grpc.Status) (offset : Nat) (ext : Option Nat × Option Journal.TerminalChunk) :
    IO (Except (Sum ReadError _root_.Grpc.Status) (ReportRanges.Fragment × (Option Nat × Option Journal.TerminalChunk))) := do
  match ← (callBlobM attempt (.terminal count) offset clientBudget).run ⟨endpoint, deadline, some id⟩ with
  | .error (.status rpc) => if offset == 0 && rpc.code == .notFound then return .error (.inr rpc) else return .error (.inl (.status (if offset == 0 && rpc.code == .unimplemented then refused else rpc)))
  | .error failure => return .error (.inl failure) | .ok (echo, .terminal c) => if ext.1.any (· != c.header.sourceSize) then return .error (.inl (.invalidReply "terminal split changed")) else return .ok (frag echo c, (some c.header.sourceSize, some c))
  | .ok _ => return .error (.inl (.invalidReply "unexpected blob payload kind"))
private def termFinish (attempt : Journal.Attempt) (count : Nat) (ext : Option Nat × Option Journal.TerminalChunk) (sess : State id attempt count) (f : ReportRanges.Fragment) :
    Except (Sum ReadError _root_.Grpc.Status) (Option (Option String × BytesResult)) := match ext.2 with | some c => .ok ((terminalPage? attempt count c sess.bytes).map (f.echo, ·)) | none => .ok none
/-- A chain of qualified terminal calls ending in a unary error at a positive byte offset. -/
public inductive Interrupted (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count budget : Nat) (failure : ReadError) (t : World) : State id attempt count → Option Nat → World → Nat → Prop where
  /-- The exact request at the retained offset fails on the qualified route. -/ | stop {prior : State id attempt count} {boundary s} (later : prior.bytes.size ≠ 0) (small : (encodeBlobRequest attempt (.terminal count) prior.bytes.size maxChunkBytes).size ≤ maxRequestBytes)
      (unary : Returns (readUnary endpoint deadline ReadMethod.blob.qualified (ReadMethod.wrap .blob id.val (encodeBlobRequest attempt (.terminal count) prior.bytes.size maxChunkBytes)) (maxPageBytes + ReadMethod.blob.allowance)) s (.error failure) t) :
      Interrupted endpoint deadline id attempt count budget failure t prior boundary s 1
  /-- Advance only after decoding and accepting an incomplete slice with the same split. -/ | more {prior next : State id attempt count} {boundary : Option Nat} {s u echo c n} (read : Decoded endpoint deadline id attempt count prior.bytes.size budget s u echo c)
      (same : boundary.any (· != c.header.sourceSize) = false) (accepted : prior.accept (frag echo c) = some next) (partialRead : next.bytes.size ≠ c.header.sourceSize + c.header.outcomeSize)
      (tail : Interrupted endpoint deadline id attempt count budget failure t next (some c.header.sourceSize) u n) : Interrupted endpoint deadline id attempt count budget failure t prior boundary s (n + 1)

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
  intro next accepted; unfold Returns compRead at ok; obtain ⟨_ | ⟨echo', pay⟩, _, hTry, hRest⟩ := EIO.bind_ok ok; · cases (EIO.pure_ok hRest).1
  have hCall := Qualified.try_callBlobM_ok hTry (fun e => by cases e <;> exact ⟨_, rfl⟩)
  cases pay with
  | openSource _ | terminal _ | report _ => cases (EIO.pure_ok hRest).1
  | record c =>
    dsimp only at hRest; cases hAdv : h.advance c with
    | error => rw [hAdv] at hRest; cases (EIO.pure_ok hRest).1
    | ok updated => cases hSz : c.size? with
      | none => rw [hAdv, hSz] at hRest; cases (EIO.pure_ok hRest).1
      | some sz =>
        rw [hAdv, hSz] at hRest; obtain ⟨hp, rfl⟩ := EIO.pure_ok hRest; cases hp; rw [Qualified.callBlobM_run_eq] at hCall
        obtain ⟨_ | ⟨echo'', bytes⟩, _, hRead, hRest'⟩ := EIO.bind_ok hCall; · cases (EIO.pure_ok hRest').1
        dsimp only [ExceptT.bindCont] at hRest'; cases hd : decodeBlobPayload r.attempt (.record r.ordinal kind) prior.bytes.size r.budget bytes with
        | error => simp [hd, Except.mapError, Except.map] at hRest'; cases (EIO.pure_ok hRest').1
        | ok _ => simp [hd, Except.mapError, Except.map] at hRest'; obtain ⟨hp', rfl⟩ := EIO.pure_ok hRest'; cases hp'; exact ⟨c, ⟨bytes, echo', hRead, hd, hAdv, hSz, accepted⟩, rfl⟩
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
        cases previous; have hHdr : next.header = some ⟨c.header.snapshot, nextSize, none⟩ := by unfold ReportRanges.Session.accept at accepted; split at accepted <;> [cases accepted; contradiction]; rw [hFrag]; rfl
        exact ⟨⟨_, hHdr, rfl⟩, fun h => by rcases h with ⟨eqSz, rfl, rfl, rfl, rfl⟩ | ⟨neSz, tail⟩; exact ⟨[c], .done step eqSz⟩; exact ⟨c :: _, .more step neSz tail⟩⟩
      | cons _ _ =>
        obtain ⟨⟨hdr, hPrior, _⟩, prevBuild⟩ := ih (by simp)
        have hAcc : next.header = some hdr ∧ prior.bytes.size < hdr.size ∧ hdr.size = nextSize := by
          unfold ReportRanges.Session.accept at accepted; split at accepted <;> [rename_i valid; contradiction]; cases accepted; rw [hFrag] at valid; simp [ReportRanges.Session.valid, hPrior, ReportRanges.Header.agrees, slice] at valid; refine ⟨by simp [hPrior], ?_, ?_⟩ <;> grind
        exact ⟨⟨hdr, hAcc.1, hAcc.2.2⟩, fun h => by rcases h with ⟨eqSz, rfl, rfl, rfl, rfl⟩ | ⟨neSz, tail⟩ <;> exact prevBuild (.inr ⟨by omega, by first | exact .done step eqSz | exact .more step neSz tail⟩)⟩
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
  have hl : ∀ {α β : Type} (act : IO (Except ReadError α)) (k : α → ReadM β) (env : ReadEnv),
      (liftReadIO act >>= k).run env = act >>= ExceptT.bindCont fun x => (k x).run env := fun _ _ _ => rfl
  have hp : ∀ {α β : Type} (v : α) (k : α → ReadM β) (env : ReadEnv),
      (Pure.pure (f := ReadM) v >>= k).run env = (k v).run env := fun v k env => pure_bind (m := IO) (Except.ok v) (ExceptT.bindCont fun x => (k x).run env)
  suffices tag = r.position.authority ∧ ∃ cs, Calls r a cs result b by obtain ⟨same, cs, tr⟩ := this; exact ⟨same, cs, tr, tr.agree⟩
  unfold Returns readRecord readRecordM at ok; rw [ReaderT.run_read_bind] at ok; dsimp only at ok; rw [hl] at ok
  obtain ⟨_ | ⟨first, source⟩, u, x, rest⟩ := EIO.bind_ok ok; · cases (EIO.pure_ok rest).1
  dsimp only [ExceptT.bindCont] at rest; rw [hl] at rest
  obtain ⟨_ | ⟨second, report⟩, v, y, finish⟩ := EIO.bind_ok rest; · cases (EIO.pure_ok finish).1
  obtain ⟨xs, readX⟩ := component_calls (r := r) (kind := .source) (refused := refused) (h := {}) x
  obtain ⟨ys, readY⟩ := component_calls (r := r) (kind := .report) (refused := refused) (h := first) y
  dsimp only [ExceptT.bindCont] at finish; split at finish
  · rename_i absent
    change ReaderT.run (Pure.pure (f := ReadM) ByteArray.empty >>= _) _ _ = _ at finish
    rw [hp] at finish; obtain ⟨hf, rfl⟩ := EIO.pure_ok finish; cases hf
    exact ⟨rfl, _, xs, ys, first, second, source, report, _, _, readX, readY, [], .empty, .inl ⟨by simpa using absent, rfl, rfl, rfl⟩, rfl, rfl⟩
  · rw [hl] at finish
    obtain ⟨_ | ⟨last, outcome⟩, w', z, done⟩ := EIO.bind_ok finish; · cases (EIO.pure_ok done).1
    dsimp only [ExceptT.bindCont] at done
    change ReaderT.run (Pure.pure (f := ReadM) outcome >>= _) _ _ = _ at done
    rw [hp] at done; obtain ⟨hd, rfl⟩ := EIO.pure_ok done; cases hd
    obtain ⟨zs, readZ⟩ := component_calls (r := r) (kind := .outcome) (refused := refused) (h := second) z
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

end Hydra.Evaluator.Grpc.RecordRange
end
