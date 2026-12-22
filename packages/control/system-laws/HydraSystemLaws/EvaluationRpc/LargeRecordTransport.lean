module

public import HydraEvaluationRpcLaws.Page.Observation
public import HydraEvaluationRpcLaws.ReportRanges.Serving
public import HydraEvaluationRpcLaws.ReportRanges.Origin
import all HydraEvaluationRpcLaws.ReportRanges.Origin

/-!
# Large-record gRPC evaluation transport refinement

Unifies ordinary bounded page reads (`Page.paired`, requiring no `verifyPage`),
qualified blob chunk dispatch under client and server byte budgets
(`Qualified.associated_blob`), and multi-component record pulls
(`RecordRange.Calls.assembled`) against a protected journal history
(`Pull.Protected`). Every assembled byte in `source`, `report`, and any
observed `outcome` maps uniquely to one covering chunk reply, and every
observed terminal seal matches the retained journal terminal in the protected
log.
-/

namespace Hydra.Evaluator.Grpc.RecordRange

open PageWire (BytesResult BlobQuery BlobPayload validateBlobPayload)
open ReportRanges (World)
open Remote.PageHistory (Entry log)

/-- Without `verifyPage`, combine:
1. a paired ordinary `ReadPageAtAuthority` receipt (`Page.paired`),
2. a qualified `ReadBlobChunk` call matched to its registered handler arm under
   both client and server byte budgets (`Qualified.associated_blob`), and
3. a native multi-component `RecordRange.Calls` pull against a protected
   journal cut (`Pull.Protected`),
establishing exact byte-unique component assembly and retained terminal seal
correspondence on `state.protectedLog`. -/
public theorem large_record_transport_refinement
    -- (1) Ordinary unary page observation without verifyPage
    {endpoint : Endpoint} {id server : JournalAuthority.Id}
    {attempt : Journal.Attempt} {start limit budget : Nat}
    {s u v : World} {bytes : ByteArray}
    {receipt : JournalAuthority.Receipt id BytesResult}
    {page : Journal.Page ByteArray ByteArray ByteArray}
    {base : _root_.Grpc.Server} {read : Page.Read} {a b : World}
    (first : Page.First endpoint id attempt start limit s u bytes)
    (accepted : readPageAtAuthority endpoint id attempt start limit budget s = .ok (.ok receipt) v)
    (returned : receipt.value = .page page)
    (served : Page.Served base read server (Page.request id attempt start limit) bytes a b)
    (req : Page.RequestCodec id attempt start limit)
    (reply : Page.ReplyCodec id attempt start limit read a b)
    -- (2) Qualified blob chunk dispatch across report/terminal/record/openSource
    {bEndpoint : Endpoint} {bDeadline : Nat} {bServer bId : JournalAuthority.Id}
    {bAttempt : Journal.Attempt} {query : BlobQuery}
    {offset clientBudget serverBudget : Nat} {bBase : _root_.Grpc.Server}
    {handlers : BlobHandlers} {bs bt : World} {echo : Option String}
    {payload : BlobPayload}
    (bPaired : Qualified.PairedBlob bEndpoint bDeadline bId bAttempt query offset clientBudget
      bBase handlers bServer serverBudget)
    (bDecoded : Qualified.DecodedBlob bEndpoint bDeadline bId bAttempt query offset clientBudget
      bs bt echo payload)
    -- (3) Native multi-component record pull over a protected journal history
    {p : Pull} {rs rt : World} {cs : List Journal.RecordChunk} {result : BytesResult}
    {state : Hydra.AuthorityPromotion.State Entry}
    {pair : ByteArray × ByteArray} {visible : Option (Nat × ByteArray)}
    (run : Calls p.route rs cs result rt)
    (prot : p.Protected state pair visible) :
    -- Conclusions for ordinary page read
    (server = id ∧ u = v ∧ ∃ raw n,
      read maxPageBytes attempt start limit a = .ok (some (.page raw)) b ∧
      PageWire.validateResult attempt start limit (.page raw) = .ok () ∧
      page = { raw with reports := raw.reports.extract 0 n }) ∧
    -- Conclusions for qualified blob chunk dispatch
    (bServer = bId ∧
      validateBlobPayload bAttempt query offset maxChunkBytes clientBudget payload = .ok () ∧
      validateBlobPayload bAttempt query offset maxChunkBytes serverBudget payload = .ok () ∧
      Qualified.BlobMatch handlers bAttempt offset serverBudget payload query) ∧
    -- Conclusions for assembled multi-component record pull & protected seal
    ((∃ firstChunk source report outcome,
        cs.head? = some firstChunk ∧
        result = recordPage p.route.attempt p.route.ordinal firstChunk.terminal source report outcome ∧
        Assembled cs .source source ∧
        Assembled cs .report report ∧
        (∀ i (hi : i < source.size),
          ∃ c ∈ componentCalls .source cs,
            covering i (componentCalls .source cs) = [c] ∧ c.bytes[i - c.offset]? = some source[i]) ∧
        (∀ i (hi : i < report.size),
          ∃ c ∈ componentCalls .report cs,
            covering i (componentCalls .report cs) = [c] ∧ c.bytes[i - c.offset]? = some report[i]) ∧
        (firstChunk.terminal.isSome → Assembled cs .outcome outcome)) ∧
      state.protectedLog[0]? = some (.bind p.attempt pair.1) ∧
      state.protectedLog[p.ordinal + 1]? = some (.report pair.2) ∧
      ∀ m, visible = some m → state.protectedLog[m.1 + 1]? = some (.seal ⟨m.1, m.2⟩)) := by
  have hPage := Page.paired first accepted returned served req reply
  have hBlob := Qualified.associated_blob bPaired bDecoded
  obtain ⟨firstChunk, source, report, outcome, hHead, hRes, hSrc, hRep, hOut⟩ := Calls.assembled run
  obtain ⟨snap, hCov, hBind, hRow, hTerm⟩ := prot
  have atCut : ∀ {n : Nat} {entry : Entry},
      (log p.attempt snap)[n]? = some entry → state.protectedLog[n]? = some entry := by
    intro n entry hAt
    obtain ⟨hLt, rfl⟩ := List.getElem?_eq_some_iff.mp hAt
    exact List.prefix_iff_getElem?.mp hCov n hLt
  have hLog0 : state.protectedLog[0]? = some (.bind p.attempt pair.1) :=
    atCut (by simp [log, hBind])
  have hLogRow : state.protectedLog[p.ordinal + 1]? = some (.report pair.2) := by
    refine atCut ?_
    obtain ⟨hLt, _⟩ := List.getElem?_eq_some_iff.mp hRow
    simp only [log, List.getElem?_cons_succ,
      List.getElem?_append_left (show p.ordinal < (snap.rows.map Entry.report).length by simpa using hLt),
      List.getElem?_map, hRow, Option.map_some]
  have hLogSeal : ∀ m, visible = some m → state.protectedLog[m.1 + 1]? = some (.seal ⟨m.1, m.2⟩) := by
    intro m hm
    subst hm
    obtain ⟨_, _, hEq⟩ := Option.map_eq_some_iff.mp hTerm
    have hCount := (Journal.Terminal.mk.inj hEq).1
    exact atCut (by simp [log, hTerm, hCount])
  exact ⟨hPage, hBlob,
    ⟨firstChunk, source, report, outcome, hHead, hRes, hSrc, hRep, hSrc.byte, hRep.byte, hOut⟩,
    hLog0, hLogRow, hLogSeal⟩

end Hydra.Evaluator.Grpc.RecordRange
