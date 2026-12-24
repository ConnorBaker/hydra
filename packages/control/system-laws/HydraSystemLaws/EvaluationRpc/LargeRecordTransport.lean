module

public import HydraEvaluationRpcLaws.ReportRanges.Serving
public import HydraEvaluationRpcLaws.ReportRanges.Origin
import all HydraEvaluationRpcLaws.ReportRanges.Origin

/-!
# Large-record gRPC evaluation transport refinement

Connects multi-component record pulls (`RecordRange.Calls.assembled`) to a
protected journal history (`Pull.Protected`) on shared `p`, `run`, and `state`.
Every assembled byte in `source`, `report`, and any observed `outcome` maps
uniquely to one covering chunk reply, and every observed terminal seal matches
the retained journal terminal in `state.protectedLog`.
-/

namespace Hydra.Evaluator.Grpc.RecordRange

open PageWire (BytesResult)
open ReportRanges (World)
open Remote.PageHistory (Entry log)

/-- For a native multi-component `RecordRange.Calls` pull against a protected
journal cut (`Pull.Protected`) sharing `p`, `run`, and `state`, every assembled
byte in `source` and `report` maps uniquely to one covering chunk reply, and
the bound attempt, selected report row, and any observed terminal seal appear
at their exact positions in `state.protectedLog`. -/
public theorem Pull.assembled_protected
    {p : Pull} {rs rt : World} {cs : List Journal.RecordChunk} {result : BytesResult}
    {state : Hydra.AuthorityPromotion.State Entry}
    {pair : ByteArray × ByteArray} {visible : Option (Nat × ByteArray)}
    (run : Calls p.route rs cs result rt)
    (prot : p.Protected state pair visible) :
    (∃ firstChunk source report outcome,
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
      ∀ m, visible = some m → state.protectedLog[m.1 + 1]? = some (.seal ⟨m.1, m.2⟩) := by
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
  exact ⟨⟨firstChunk, source, report, outcome, hHead, hRes, hSrc, hRep, hSrc.byte, hRep.byte, hOut⟩,
    hLog0, hLogRow, hLogSeal⟩

end Hydra.Evaluator.Grpc.RecordRange
