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

open Hydra.Transport.Grpc (CallError)

open Hydra.Evaluator.ReportRanges (World)
open Hydra.WP hiding World
open Std.WP

section
set_option experimental.vcgen true

namespace Hydra.Evaluator.Grpc.Qualified
open PageWire
open ReportRanges (World Returns)

public theorem extracted {kind : ReadMethod} {id : JournalAuthority.Id} {bytes echo body} (ok : ReadMethod.extract kind id bytes = .ok (echo, body)) : bytes = kind.echo id.val body ∧ body.size ≤ maxPageBytes := by
  unfold ReadMethod.extract at ok; cases kind <;> repeat obtain ⟨_, _, ok⟩ := Hydra.WP.Except.bind_ok ok
  all_goals simp only at ok; split at ok <;> [rename_i b; cases ok]; cases ok; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at b; exact ⟨b.2.symm, b.1⟩

/-- Qualified success fixes the unary payload, request and IO boundary. -/
public theorem received {endpoint : Endpoint} {deadline : Nat} {kind : ReadMethod} {id : JournalAuthority.Id} {packet body : ByteArray} {echo : Option String} {s t : World}
    (call : Returns (callRead endpoint deadline kind (some id) packet) s (.ok (echo, body)) t) :
    Returns (readUnary endpoint deadline kind.qualified (ReadMethod.wrap kind id.val packet) (maxPageBytes + kind.allowance)) s (.ok (kind.echo id.val body)) t := by
  unfold Returns callRead at call
  split at call
  · cases (EIO.pure_ok call).1
  dsimp only at call
  obtain ⟨_ | bytes, _, unary, rest⟩ := EIO.bind_ok call
  · cases (EIO.pure_ok rest).1
  obtain ⟨ok, rfl⟩ := EIO.pure_ok rest
  have seen : kind.extract id bytes = .ok (echo, body) := Hydra.WP.Except.mapError_ok.mp ok
  rwa [← (extracted seen).1]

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
  obtain ⟨chunk, accepted, rfl⟩ := Hydra.WP.Except.map_ok ok
  unfold decodeChunk at accepted
  obtain ⟨_, _, next⟩ := Hydra.WP.Except.bind_ok accepted
  obtain ⟨⟨⟩, valid, canonical⟩ := Hydra.WP.Except.bind_ok next
  split at canonical
  · cases canonical; exact ⟨valid, eq_of_beq ‹_›⟩
  · contradiction

/-- Match successful qualified blob replies to the handler installed by `registerBlobChunks`. -/
public def PairedBlob (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (query : BlobQuery) (offset clientBudget : Nat) (base : _root_.Grpc.Server) (handlers : BlobHandlers) (server : JournalAuthority.Id) (serverBudget : Nat) : Prop :=
  PairedSlice endpoint deadline id .blob (encodeBlobRequest attempt query offset maxChunkBytes) (registerBlobChunks base handlers (some server) serverBudget)
    (decodeBlobRequest (encodeBlobRequest attempt query offset maxChunkBytes) serverBudget = .ok (attempt, query, offset, maxChunkBytes)) encodeBlobPayload (validateBlobPayload attempt query offset maxChunkBytes) clientBudget serverBudget

private theorem serveBlobResult_ok {Header Seal : Type} {attempt : Journal.Attempt} {query : BlobQuery} {offset limit budget : Nat} {notFound : String} {read : IO (Journal.BlobChunkResult Header Seal)}
    {pack : Journal.BlobChunk Header Seal → BlobPayload} {reply : ByteArray} {s t : World} (sent : serveBlobResult attempt query offset limit budget notFound read pack s = .ok (reply, .ok) t) :
    ∃ chunk, read s = .ok (.chunk chunk) t ∧ validateBlobPayload attempt query offset limit budget (pack chunk) = .ok () ∧ reply = encodeBlobPayload (pack chunk) := by
  apply Triple.of_ok sent; unfold serveBlobResult
  vcgen <;> simp_all [_root_.Grpc.Status.ok, _root_.Grpc.Status.internal, _root_.Grpc.Status.resourceExhausted, _root_.Grpc.Status.unavailable]
  all_goals
    have hok : ∀ {e : Except String PUnit}, (∀ m, e ≠ .error m) → e = .ok () := fun {e} h => match e with | .ok () => rfl | .error m => (h m rfl).elim
    dsimp only [bytes, payload] at *; simp_all [hok ‹∀ m, _ ≠ .error m›]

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
    (rw [h] at answer; first | cases congrArg (·.2.code) (EIO.pure_ok answer).1 | (obtain ⟨c, inv, chk, rfl⟩ := serveBlobResult_ok answer; cases unique _ chk rfl; exact ⟨same, valid, chk, _, c, _, _, h, rfl, inv⟩))

/-- The observation recovered from any accepted slice includes the actual
wire bytes and IO endpoints, even on an unqualified route. -/
private theorem readBlob_ok {ε α : Type} {endpoint : Endpoint} {deadline : Nat} {authority : Option JournalAuthority.Id}
    {attempt : Journal.Attempt} {query : BlobQuery} {offset budget : Nat} {failure : CallError → ε}
    {accept : Option String → query.Chunk → Except ε α} {s t : World} {x : α}
    (ok : Returns (readBlob endpoint deadline authority attempt query offset budget failure accept) s (.ok x) t) :
    ∃ bytes echo c, Returns (callRead endpoint deadline .blob authority (encodeBlobRequest attempt query offset maxChunkBytes))
      s (.ok (echo, bytes)) t ∧ decodeBlobPayload attempt query offset budget bytes = .ok (query.payload c) ∧
      accept echo c = .ok x := by
  obtain ⟨reply, _, called, rest⟩ := EIO.bind_ok ok
  obtain ⟨accepted, rfl⟩ := EIO.pure_ok rest
  obtain ⟨⟨echo, bytes⟩, rfl, parsed⟩ := Hydra.WP.Except.mapError_bind_ok.mp accepted
  obtain ⟨c, dec, result⟩ := Hydra.WP.Except.mapError_bind_ok.mp parsed
  exact ⟨bytes, echo, c, called, Hydra.WP.Except.map_ok_iff.mpr ⟨c, dec, rfl⟩, result⟩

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

section
variable {endpoint : Endpoint} {deadline ordinal clientBudget serverBudget : Nat} {attempt : Journal.Attempt} {id server : JournalAuthority.Id}
  {base : _root_.Grpc.Server} {handlers : BlobHandlers} {reader : Journal.BlobChunks (Journal.ReportHeader ByteArray) (Journal.Terminal ByteArray)} {read : Nat → IO (Except CallError Fragment)}

private theorem fits {offset budget : Nat} {c : BytesChunk} (valid : validateBlobPayload attempt (.report ordinal) offset maxChunkBytes budget (.report c) = .ok ()) : c.header.size ≤ budget := by
  simp (zetaHave := true) only [validateBlobPayload, validateRangePosition, BlobPayload.queryOf, Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at valid
  grind
/-- Connect `Fallback.UsesClient` to a decoded report-chunk observation. -/
private theorem decoded_of_callBlob {offset : Nat} {s t : World} {f : Fragment} (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget) (ok : Returns (read offset) s (.ok f) t) : Decoded endpoint deadline id attempt ordinal offset clientBudget s t f.echo f.chunk := by
  rw [client] at ok
  obtain ⟨bytes, echo, c, call, decoded, accepted⟩ := Qualified.readBlob_ok ok
  cases accepted; exact ⟨bytes, call, decoded⟩

/-- A decoded native success corresponds to the `report?` callback on the same attempt, ordinal and offset. -/
public theorem associated {offset : Nat} {s t : World} {f : Fragment} (paired : Paired endpoint deadline id attempt ordinal clientBudget base handlers reader server serverBudget) (client : Fallback.UsesClient endpoint deadline (some id) attempt ordinal read clientBudget) (ok : Returns (read offset) s (.ok f) t) :
    server = id ∧ f.chunk.header.size ≤ clientBudget ∧ f.chunk.header.size ≤ serverBudget ∧ ∃ a b, Returns (reader attempt ordinal offset maxChunkBytes maxMetadataBytes) a (.chunk f.chunk) b := by
  obtain ⟨same, vc, vs, ⟨_, _, a, b, hrep, hpay, inv⟩⟩ := Qualified.associated_blob (paired.2 offset) (decoded_of_callBlob client ok)
  cases hpay; rw [paired.1] at hrep; cases hrep; exact ⟨same, fits vc, fits vs, a, b, inv⟩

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
  obtain ⟨same, vc, vs, ⟨_, _, a, b, hop, hpay, inv⟩⟩ := Qualified.associated_blob (paired.2 offset) decoded
  cases hpay; rw [paired.1] at hop; cases hop; exact ⟨same, (checked vc).2.2.2, (checked vs).2.2.2, a, b, inv⟩
/-- Single-step open-source range call adapter wrapped for `pullBlobM`. -/
public def openRead (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal clientBudget : Nat) (absent : _root_.Grpc.Status) (offset : Nat) (_ : Unit) : IO (Except CallError (ReportRanges.Fragment × Unit)) :=
  openSlice endpoint deadline (some id) attempt ordinal clientBudget absent offset ()
/-- Any failing open-source read after a continuing prefix propagates its error whenever fuel remains. -/
public theorem refused {fs : List ReportRanges.Fragment} {sess : Session ⟨some id.val, attempt, ordinal, maxChunkBytes⟩} {before mid after : World} {err : CallError}
    (calls : ReportRanges.BlobCalls ⟨some id.val, attempt, ordinal, maxChunkBytes⟩ (openRead endpoint deadline id attempt ordinal clientBudget absent) () before fs sess () mid)
    (cont : ReportRanges.BlobContinuing (fun _ next frag => if next.bytes.size == next.header.elim 0 (·.size) then .ok (some (frag.echo, (.page ⟨attempt, next.bytes, ordinal, #[], none⟩ : BytesResult))) else .ok none) calls)
    (within : fs.length < rangeFuel clientBudget) (failed : Returns (callRead endpoint deadline .blob (some id) (encodeBlobRequest attempt (.openSource ordinal) sess.bytes.size maxChunkBytes)) mid (.error err) after)
    (direct : sess.bytes.size ≠ 0 ∨ ∀ rpc : _root_.Grpc.Status, err = .status rpc → rpc.code ≠ .unimplemented ∧ rpc.code ≠ .notFound) : Returns (readOpenSource endpoint deadline attempt ordinal (some id) clientBudget absent) before (.error err) after := by
  unfold Returns readOpenSource; refine ReportRanges.pullBlobM_error_step calls cont within ?_
  unfold Returns openSlice readBlob
  rw [EIO.bind_of_ok _ failed]
  cases err with
  | status rpc =>
    have noFallback : (sess.bytes.size == 0 && (rpc.code == .unimplemented || rpc.code == .notFound)) = false := by
      rcases direct with nz | okC
      · rw [beq_eq_false_iff_ne.mpr nz, Bool.false_and]
      · obtain ⟨h1, h2⟩ := okC rpc rfl
        have other : (rpc.code == .unimplemented || rpc.code == .notFound) = false := by
          cases hc : rpc.code <;> first | exact (h1 hc).elim | exact (h2 hc).elim | rfl
        rw [other, Bool.and_false]
    dsimp only [Except.mapError, Bind.bind, Except.bind]; rw [noFallback]; exact EIO.pure_eq _ _
  | _ => exact EIO.pure_eq _ _

end
end Hydra.Evaluator.Grpc.OpenSource

namespace Hydra.Evaluator.Grpc.TerminalRange
open PageWire
open ReportRanges (World Returns Session)

/-- A qualified terminal call and canonical decode at one byte offset. -/
public def Decoded (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count offset budget : Nat) (s t : World) (echo : Option String) (c : Journal.TerminalChunk) : Prop :=
  Qualified.DecodedBlob endpoint deadline id attempt (.terminal count) offset budget s t echo (.terminal c)
/-- Match each successful qualified terminal reply to the registered `terminal?` handler. -/
public def Paired (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count clientBudget : Nat) (base : _root_.Grpc.Server)
    (handlers : BlobHandlers) (reader : Journal.BlobChunks Journal.TerminalHeader Empty) (server : JournalAuthority.Id) (serverBudget : Nat) : Prop :=
  handlers.terminal? = some reader ∧ ∀ offset, Qualified.PairedBlob endpoint deadline id attempt (.terminal count) offset clientBudget base handlers server serverBudget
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
  obtain ⟨same, vc, vs, ⟨_, _, a, b, hterm, hpay, inv⟩⟩ := Qualified.associated_blob (paired.2 offset) decoded
  cases hpay; rw [paired.1] at hterm; cases hterm; exact ⟨same, fits vc, fits vs, a, b, inv⟩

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
  obtain ⟨same, vc, vs, ⟨_, _, a, b, hrec, hpay, inv⟩⟩ := Qualified.associated_blob (paired.2 field offset) decoded
  cases hpay; rw [paired.1] at hrec; cases hrec; obtain ⟨sel, cur, fc⟩ := checked vc; exact ⟨same, sel, cur, fc, (checked vs).2.2, a, b, inv⟩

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

private theorem compRead_ok {r : Route} {kind : Journal.RecordField} {refused : _root_.Grpc.Status}
    {prior next : Session r.position} {h k : RecordHeader} {prevSize size : Nat} {a b : World} {frag : Fragment}
    (ok : Returns (componentSlice r.endpoint r.deadline r.authority r.attempt r.ordinal r.budget refused kind
      prior.bytes.size (h, prevSize)) a (.ok (frag, k, size)) b) (accepted : prior.accept frag = some next) :
    ∃ c, Step r kind prior next h k a b c size := by
  unfold componentSlice at ok
  dsimp only at ok
  obtain ⟨bytes, echo, c, call, decoded, acceptedSlice⟩ := Qualified.readBlob_ok ok
  have offset := (checked (Qualified.decodeBlobPayload_ok decoded).1).2.1
  obtain ⟨_, advance, result⟩ := Hydra.WP.Except.bind_ok acceptedSlice
  split at result
  · rename_i length; cases result
    refine ⟨c, bytes, echo, call, decoded, advance, length, ?_⟩
    rw [← offset]; exact accepted
  · contradiction

/-- The last step completed the component. Each earlier step continued,
so prepend it to the chronological trace with its original IO endpoints. -/
private theorem component_calls {r : Route} {kind : Journal.RecordField} {h k : RecordHeader} {a b : World} {refused : _root_.Grpc.Status} {bytes : ByteArray}
    (ok : readComponent r.endpoint r.deadline r.attempt r.ordinal r.authority r.budget refused kind h a = .ok (.ok (k, bytes)) b) : ∃ cs, Component r kind (.start _) h a cs k bytes b := by
  let read := componentSlice r.endpoint r.deadline r.authority r.attempt r.ordinal r.budget refused kind
  let finish (st : RecordHeader × Nat) (s : Session r.position) (_ : Fragment) : Except CallError (Option (RecordHeader × ByteArray)) :=
    if s.bytes.size == st.2 then .ok (some (st.1, s.bytes)) else .ok none
  have prepend : ∀ {fs s st t} {calls : ReportRanges.BlobCalls r.position read (h, 0) a fs s st t},
      ReportRanges.BlobContinuing finish calls → ∀ {cs}, Component r kind s st.1 t cs k bytes b →
      ∃ all, Component r kind (.start _) h a all k bytes b := by
    intro _ _ _ _ _ cont
    induction cont with
    | start => exact fun tail => ⟨_, tail⟩
    | @step prior next f fs prevExt nextExt _ _ _ returned accepted _ continues ih =>
      intro cs tail
      obtain ⟨c, step⟩ := compRead_ok (r := r) returned accepted
      have incomplete : next.bytes.size ≠ nextExt.2 := by simpa [finish] using continues
      exact ih (.more step incomplete tail)
  unfold readComponent at ok
  obtain ⟨_, _, _, ext, _, _, _, prev, ret, acc, cont, fin, _⟩ :=
    ReportRanges.pullBlobM_go_trace (r := r.position) (read := read) (finish := finish) .start .start ok
  obtain ⟨c, step⟩ := compRead_ok (r := r) ret acc
  unfold finish at fin; split at fin
  · rename_i full; cases fin; exact prepend cont (.done step (eq_of_beq full))
  · cases fin

private theorem Component.headers {r : Route} {kind : Journal.RecordField} {prior : Session r.position} {h k : RecordHeader} {a b : World} {cs : List Journal.RecordChunk} {bytes : ByteArray} (run : Component r kind prior h a cs k bytes b) : cs.foldlM RecordHeader.advance h = .ok k := by
  induction run with | done read => obtain ⟨_, _, _, _, step, _⟩ := read; rw [List.foldlM_cons, step]; rfl | more read _ _ ih => obtain ⟨_, _, _, _, step, _⟩ := read; rw [List.foldlM_cons, step]; exact ih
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
  suffices tag = r.position.authority ∧ ∃ cs, Calls r a cs result b by
    obtain ⟨same, cs, tr⟩ := this; exact ⟨same, cs, tr, tr.agree⟩
  unfold Returns readRecord at ok
  obtain ⟨_ | ⟨first, source⟩, u, x, rest⟩ := EIO.bind_ok ok; · cases (EIO.pure_ok rest).1
  obtain ⟨_ | ⟨second, report⟩, v, y, finish⟩ := EIO.bind_ok rest; · cases (EIO.pure_ok finish).1
  obtain ⟨xs, readX⟩ := @component_calls r .source {} first a u refused source x
  obtain ⟨ys, readY⟩ := @component_calls r .report first second u v refused report y
  dsimp only at finish; split at finish
  · rename_i absent; obtain ⟨eq, rfl⟩ := EIO.pure_ok finish; cases eq
    exact ⟨rfl, _, xs, ys, first, second, source, report, _, _, readX, readY, [], .empty,
      .inl ⟨by simpa using absent, rfl, rfl, rfl⟩, rfl, rfl⟩
  · rename_i absent
    obtain ⟨_ | ⟨last, outcome⟩, _, z, returned⟩ := EIO.bind_ok finish; · cases (EIO.pure_ok returned).1
    obtain ⟨eq, rfl⟩ := EIO.pure_ok returned; cases eq
    obtain ⟨zs, readZ⟩ := @component_calls r .outcome second last v _ refused outcome z
    have marked : first.initial.isSome := by cases eq : first.initial <;> simp [eq] at absent ⊢
    exact ⟨rfl, _, xs, ys, first, second, source, report, _, _, readX, readY, zs, outcome,
      .inr ⟨marked, last, readZ⟩, rfl, rfl⟩
end Hydra.Evaluator.Grpc.RecordRange
end
