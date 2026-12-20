module

import HydraFoundationProof.WP
public import HydraEvaluationRpcLaws.ReportRanges.Serving
public import HydraEvaluationLaws.Remote.JournalPrefix
public import HydraEvaluationPostgres.Journal
public import HydraEvaluationPostgres.Protected
public import HydraEvaluationPostgres.Protected.Reads
public import HydraEvaluationRpc.Grpc.Client
public import HydraSqlApi.Batch
import all HydraEvaluationRpcLaws.ReportRanges.Serving
import all HydraEvaluationRpc.Grpc.Client
import all HydraEvaluationPostgres.Protected
import all HydraEvaluationPostgres.Protected.Reads
import all HydraEvaluationPostgres.Journal
import all HydraSqlApi.Batch

/-! Protected PostgreSQL terminal and open-source range serving over unified blob RPCs. -/

open Hydra.Evaluator
open Hydra.Evaluator.ReportRanges (World Returns)
open Hydra.Evaluator.PostgresJournal (Protected parseOrdinal parseHex)
open Hydra.Evaluator.PostgresJournal.Protected (checkRequest runRangeQuery frontierQuery openSourceChunks terminalChunks)

section

private theorem parseOrdinal_ok {s : String} {n : Nat} {a b : World} (ok : parseOrdinal s a = .ok n b) : s.toNat? = some n ∧ a = b := by
  unfold parseOrdinal at ok; cases h : s.toNat? <;> rw [h] at ok
  · exact False.elim (Hydra.WP.EIO.throw_ok_absurd ok)
  · obtain ⟨hn, rfl⟩ := Hydra.WP.EIO.pure_ok ok; exact ⟨congrArg some hn, rfl⟩

private theorem parseHex_ok {s : String} {bytes : ByteArray} {a b : World} (ok : parseHex s a = .ok bytes b) : Hydra.Sql.decodeBlob s = some bytes ∧ a = b := by
  unfold parseHex Hydra.Sql.decodeBlobIO at ok; cases h : Hydra.Sql.decodeBlob s <;> rw [h] at ok
  · exact False.elim (Hydra.WP.EIO.throw_ok_absurd ok)
  · obtain ⟨hb, rfl⟩ := Hydra.WP.EIO.pure_ok ok; exact ⟨congrArg some hb, rfl⟩

private theorem runRangeQuery_ok {Header Seal : Type} {id : JournalAuthority.Id} {h : Protected id} {offset limit : Nat} {query : String}
    {decode : List String → IO (Journal.BlobChunkResult Header Seal)} {u v : World} {c : Journal.BlobChunk Header Seal}
    (ok : Returns (runRangeQuery h offset limit query decode) u (.chunk c) v) :
    Returns (checkRequest offset limit) u () u ∧ ∃ text w, h.read query u = .ok text w ∧
      text.splitOn ":" ≠ ["absent"] ∧ text.splitOn ":" ≠ ["large"] ∧ Returns (decode (text.splitOn ":")) w (.chunk c) v := by
  unfold Returns runRangeQuery checkRequest at ok; obtain ⟨_, m, hChk, rest⟩ := Hydra.WP.EIO.bind_ok ok
  by_cases hcond : 0 < limit ∧ offset + limit < 9223372036854775807
  · simp [hcond] at hChk; obtain ⟨_, rfl⟩ := Hydra.WP.EIO.pure_ok hChk; obtain ⟨answer, w, hRead, hMatch⟩ := Hydra.WP.EIO.bind_ok rest
    have chkOk : Returns (checkRequest offset limit) u () u := by unfold Returns checkRequest; simp [hcond]; exact Hydra.WP.EIO.pure_eq () u
    rcases hfields : answer.splitOn ":" with _ | ⟨x, _ | _⟩ <;> rw [hfields] at hMatch
    · exact ⟨chkOk, answer, w, hRead, by simp [hfields], by simp [hfields], by unfold Returns; rw [hfields]; exact hMatch⟩
    · by_cases hx1 : x = "absent"
      · subst x; simp at hMatch; cases (Hydra.WP.EIO.pure_ok hMatch).1
      · by_cases hx2 : x = "large"
        · subst x; simp at hMatch; cases (Hydra.WP.EIO.pure_ok hMatch).1
        · simp [hx1, hx2] at hMatch; exact ⟨chkOk, answer, w, hRead, by simp [hfields, hx1], by simp [hfields, hx2], by unfold Returns; rw [hfields]; exact hMatch⟩
    · exact ⟨chkOk, answer, w, hRead, by simp [hfields], by simp [hfields], by unfold Returns; rw [hfields]; simpa using hMatch⟩
  · simp [hcond] at hChk; exact False.elim (Hydra.WP.EIO.throw_ok_absurd hChk)

namespace Hydra.Evaluator.Grpc.TerminalRange.Postgres
open PageWire

/-- Protected SQL rows matching the retained sealed attempt at `count`. -/
public def Rows {id : JournalAuthority.Id} (h : Protected id) (attempt : Journal.Attempt) (count : Nat) (source outcome : ByteArray) : Prop :=
  ∀ offset budget a answer b, h.read (frontierQuery attempt count offset maxChunkBytes budget true) a = .ok answer b →
    answer.splitOn ":" = ["absent"] ∨ answer.splitOn ":" = ["large"] ∨ ∃ s o tok pay snapshot,
      answer.splitOn ":" = [s, o, tok, pay] ∧ s.toNat? = some source.size ∧ o.toNat? = some outcome.size ∧
      Hydra.Sql.decodeBlob tok = some snapshot ∧ Hydra.Sql.decodeBlob pay = some ((source ++ outcome).extract offset (offset + maxChunkBytes))

/-- Every served PostgreSQL terminal slice reflects the retained source and outcome. -/
public theorem slices {id : JournalAuthority.Id} {h : Protected id} {attempt : Journal.Attempt} {count serverBudget : Nat} {source outcome : ByteArray}
    (rows : Rows h attempt count source outcome) : TerminalRange.Slices (terminalChunks h) attempt count serverBudget source outcome := by
  unfold TerminalRange.Slices; intro offset a c b ok; obtain ⟨_, text, w, hRead, neA, neL, hDec⟩ := runRangeQuery_ok ok
  rcases rows offset serverBudget a text w hRead with hA | hL | ⟨s, o, tok, pay, _, eqFields, hs, ho, _, hpay⟩
  · exact absurd hA neA
  · exact absurd hL neL
  · rw [eqFields] at hDec; dsimp only at hDec
    obtain ⟨n1, _, hS, r1⟩ := Hydra.WP.EIO.bind_ok hDec; obtain ⟨hN1, rfl⟩ := parseOrdinal_ok hS
    obtain ⟨n2, _, hO, r2⟩ := Hydra.WP.EIO.bind_ok r1; obtain ⟨hN2, rfl⟩ := parseOrdinal_ok hO
    obtain ⟨snap, _, hT, r3⟩ := Hydra.WP.EIO.bind_ok r2; obtain ⟨_, rfl⟩ := parseHex_ok hT
    obtain ⟨bytes, _, hP, r4⟩ := Hydra.WP.EIO.bind_ok r3; obtain ⟨hBytes, rfl⟩ := parseHex_ok hP
    split at r4
    · obtain ⟨hc, rfl⟩ := Hydra.WP.EIO.pure_ok r4; cases hc
      exact ⟨Option.some.inj (hN1.symm.trans hs), Option.some.inj (hN2.symm.trans ho), Option.some.inj (hBytes.symm.trans hpay)⟩
    · obtain ⟨_, _, hThrow, _⟩ := Hydra.WP.EIO.bind_ok r4; exact False.elim (Hydra.WP.EIO.throw_ok_absurd hThrow)

/-- A qualified PostgreSQL terminal pull returns the retained sealed page under the original deadline. -/
public theorem readPage {endpoint : Endpoint} {deadline count clientBudget serverBudget limit : Nat} {attempt : Journal.Attempt}
    {id server : JournalAuthority.Id} {base : _root_.Grpc.Server} {handlers : BlobHandlers} {h : Protected id} {absent : _root_.Grpc.Status}
    {s t u w v : World} {echo : Option String} {source outcome : ByteArray} {p : Journal.Page ByteArray ByteArray ByteArray}
    (valid : 0 < limit ∧ limit ≤ maxPageReports) (started : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (exhausted : Fallback.Exhausted endpoint deadline (some id) attempt count limit t u)
    (missing : Returns (readRanges endpoint deadline attempt count (some id) clientBudget) u (.error (0, .status absent)) w) (code : absent.code = .notFound)
    (paired : TerminalRange.Paired endpoint deadline id attempt count clientBudget base handlers (terminalChunks h) server serverBudget)
    (rows : Rows h attempt count source outcome) (terminal : Returns (readTerminal endpoint deadline attempt count (some id) clientBudget absent) w (.ok (echo, .page p)) v)
    (closed : p.terminal.isSome) :
    server = id ∧ source.size + outcome.size ≤ clientBudget ∧ source.size + outcome.size ≤ serverBudget ∧
      (readerAtAuthority endpoint id clientBudget).reader.readPage attempt count limit s = .ok (.page ⟨attempt, source, count, #[], some ⟨count, outcome⟩⟩) v :=
  TerminalRange.readPage valid started exhausted missing code paired (slices rows) terminal closed

end Hydra.Evaluator.Grpc.TerminalRange.Postgres

namespace Hydra.Evaluator.Grpc.OpenSource.Postgres
open PageWire
open Hydra.AuthorityPromotion (State)

/-- A three-field result reflects an eligible open snapshot of this attempt at the requested frontier. -/
public def RowAt {server : JournalAuthority.Id} (h : Protected server) (attempt : Journal.Attempt) (ordinal serverBudget : Nat)
    (state : State Remote.PageHistory.Entry) (offset : Nat) (start : World) : Prop :=
  ∀ a answer b size token payload, Returns (checkRequest offset maxChunkBytes) start () a →
    Returns (h.read (frontierQuery attempt ordinal offset maxChunkBytes serverBudget false)) a answer b → answer.splitOn ":" = [size, token, payload] →
    ∃ binding reports, Remote.PageHistory.Served state attempt ⟨binding, reports, none⟩ ∧ reports.length = ordinal ∧
      binding.size ≤ 1073741823 ∧ size.toNat? = some binding.size ∧
      ∀ u bytes v, Returns (parseHex payload) u bytes v → bytes = binding.extract (min offset 1073741823) (min offset 1073741823 + min maxChunkBytes 1073741823)

/-- All open slices used by the generic reconstruction premise are served above a common protected cut. -/
public def Rows {server : JournalAuthority.Id} (h : Protected server) (attempt : Journal.Attempt) (ordinal serverBudget : Nat) (state : State Remote.PageHistory.Entry) : Prop :=
  ∀ offset start, RowAt h attempt ordinal serverBudget state offset start

/-- Invert the guarded query, parsing and length check; capping preserves the exact source interval. -/
public theorem observed {server : JournalAuthority.Id} {h : Protected server} {attempt : Journal.Attempt} {ordinal offset serverBudget : Nat}
    {state : State Remote.PageHistory.Entry} {a b : World} {c : Journal.OpenSourceChunk} (row : RowAt h attempt ordinal serverBudget state offset a)
    (ran : Returns (openSourceChunks h attempt ordinal offset maxChunkBytes serverBudget) a (.chunk c) b) :
    ∃ binding reports, Remote.PageHistory.Served state attempt ⟨binding, reports, none⟩ ∧ reports.length = ordinal ∧
      c.header.sourceSize = binding.size ∧ c.bytes = binding.extract offset (offset + maxChunkBytes) := by
  obtain ⟨hChk, text, w, hRead, _, _, hDec⟩ := runRangeQuery_ok ran
  rcases eqFields : text.splitOn ":" with _ | ⟨s, _ | ⟨tok, _ | ⟨pay, _ | ⟨_, _⟩⟩⟩⟩ <;> rw [eqFields] at hDec
  · exact False.elim (Hydra.WP.EIO.throw_ok_absurd hDec)
  · exact False.elim (Hydra.WP.EIO.throw_ok_absurd hDec)
  · exact False.elim (Hydra.WP.EIO.throw_ok_absurd hDec)
  · dsimp only at hDec
    obtain ⟨n1, _, hS, r1⟩ := Hydra.WP.EIO.bind_ok hDec; obtain ⟨hN1, rfl⟩ := parseOrdinal_ok hS
    obtain ⟨snap, _, hT, r2⟩ := Hydra.WP.EIO.bind_ok r1; obtain ⟨_, rfl⟩ := parseHex_ok hT
    obtain ⟨bytes, w3, hP, r3⟩ := Hydra.WP.EIO.bind_ok r2
    split at r3
    · rename_i hguard; obtain ⟨hc, rfl⟩ := Hydra.WP.EIO.pure_ok r3; cases hc
      obtain ⟨binding, reports, served, count, cap, sizeEq, content⟩ := row a text w s tok pay hChk hRead eqFields
      have eqSz : n1 = binding.size := Option.some.inj (hN1.symm.trans sizeEq)
      have eqBytes := content w bytes w3 hP
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      have hfits : Hydra.Evaluator.PostgresJournal.Protected.fits n1 offset maxChunkBytes bytes = true := hguard.2
      unfold Hydra.Evaluator.PostgresJournal.Protected.fits at hfits; simp only [decide_eq_true_eq] at hfits
      have hle : offset ≤ 1073741823 := Nat.le_trans (eqSz ▸ hfits.1) cap; have wire : maxChunkBytes ≤ 1073741823 := by decide
      exact ⟨binding, reports, served, count, eqSz, by rw [eqBytes, Nat.min_eq_left hle, Nat.min_eq_left wire]⟩
    · obtain ⟨_, _, hThrow, _⟩ := Hydra.WP.EIO.bind_ok r3; exact False.elim (Hydra.WP.EIO.throw_ok_absurd hThrow)
  · exact False.elim (Hydra.WP.EIO.throw_ok_absurd hDec)

/-- A protected Begin fixes the source of every successful reply, independently of the snapshot token. -/
public theorem slices {server : JournalAuthority.Id} {h : Protected server} {attempt : Journal.Attempt} {ordinal serverBudget : Nat}
    {state : State Remote.PageHistory.Entry} {producer : Journal.Store ByteArray ByteArray ByteArray} {source : ByteArray} {written : List ByteArray}
    {outcome : Option ByteArray} {x y : World} (rows : Rows h attempt ordinal serverBudget state)
    (writes : Remote.PageHistory.Writes state producer attempt source x written outcome y) (token : ByteArray) :
    OpenSource.Slices (openSourceChunks h) attempt ordinal serverBudget token source := by
  intro offset a c b ran _; obtain ⟨binding, _, served, _, size, data⟩ := observed (rows offset a) ran
  have same : binding = source := (writes.prefix served).1; subst binding; exact ⟨size, data⟩

/-- After a protected seal, no subsequent eligible SQL reply can supply even a single open slice at any requested frontier. -/
public theorem after_seal {server : JournalAuthority.Id} {h : Protected server} {attempt : Journal.Attempt} {ordinal offset serverBudget : Nat}
    {state : State Remote.PageHistory.Entry} {producer : Journal.Store ByteArray ByteArray ByteArray} {source value : ByteArray} {written : List ByteArray}
    {a b x y : World} {c : Journal.OpenSourceChunk} (row : RowAt h attempt ordinal serverBudget state offset a)
    (writes : Remote.PageHistory.Writes state producer attempt source x written (some value) y) :
    ¬ Returns (openSourceChunks h attempt ordinal offset maxChunkBytes serverBudget) a (.chunk c) b := by
  intro ran; obtain ⟨_, _, served, _⟩ := observed row ran; cases ((writes.prefix served).2.2 value rfl).2

/-- A qualified PostgreSQL open-source fallback returns the open page and witnesses an eligible open snapshot above the cut. -/
public theorem readPage {endpoint : Endpoint} {deadline ordinal clientBudget serverBudget limit : Nat} {attempt : Journal.Attempt}
    {id server : JournalAuthority.Id} {base : _root_.Grpc.Server} {handlers : BlobHandlers} {h : Protected id}
    {producer : Journal.Store ByteArray ByteArray ByteArray} {written : List ByteArray} {outcome : Option ByteArray}
    {state : State Remote.PageHistory.Entry} {absent rpc : _root_.Grpc.Status} {s t u w w' v x y : World} {echo : Option String} {source : ByteArray} {result : BytesResult}
    (valid : 0 < limit ∧ limit ≤ maxPageReports) (started : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (exhausted : Fallback.Exhausted endpoint deadline (some id) attempt ordinal limit t u)
    (missing : Returns (readRanges endpoint deadline attempt ordinal (some id) clientBudget) u (.error (0, .status absent)) w) (code : absent.code = .notFound)
    (small : (encodeBlobRequest attempt (.terminal ordinal) 0 maxChunkBytes).size ≤ maxRequestBytes)
    (termUnary : Returns (readUnary endpoint deadline ReadMethod.blob.qualified
      (ReadMethod.wrap .blob id.val (encodeBlobRequest attempt (.terminal ordinal) 0 maxChunkBytes)) (maxPageBytes + ReadMethod.blob.allowance)) w (.error (.status rpc)) w')
    (nf : rpc.code = .notFound)
    (paired : OpenSource.Paired endpoint deadline id attempt ordinal clientBudget base handlers (openSourceChunks h) server serverBudget)
    (rows : Rows h attempt ordinal serverBudget state) (writes : Remote.PageHistory.Writes state producer attempt source x written outcome y)
    (openOk : Returns (readOpenSource endpoint deadline attempt ordinal (some id) clientBudget rpc) w' (.ok (echo, result)) v) :
    server = id ∧ source.size ≤ clientBudget ∧ source.size ≤ serverBudget ∧ outcome = none ∧
      (∃ reports, Remote.PageHistory.Served state attempt ⟨source, reports, none⟩ ∧ written <+: reports ∧ reports.length = ordinal) ∧
      (readerAtAuthority endpoint id clientBudget).reader.readPage attempt ordinal limit s = .ok (.page ⟨attempt, source, ordinal, #[], none⟩) v := by
  obtain ⟨same, first, a, b, resp0, _, _, _, _, _, ofSrc⟩ := OpenSource.reconstructed paired openOk
  obtain ⟨hEcho, cf, sf, page⟩ := ofSrc source (slices rows writes _)
  obtain ⟨binding, reports, served, count, _⟩ := observed (rows 0 a) resp0
  obtain ⟨fixed, prior, closed⟩ := writes.prefix served; change binding = source at fixed; subst binding
  have unsealed : outcome = none := by cases eq : outcome with | none => rfl | some val => cases (closed val eq).2
  refine ⟨same, cf, sf, unsealed, ⟨reports, served, prior, count⟩, ?_⟩
  rw [hEcho, page] at openOk; exact Fallback.terminal_linked valid started exhausted missing code (TerminalRange.first_status small termUnary (by simp [nf]; exact openOk))

end Hydra.Evaluator.Grpc.OpenSource.Postgres
end
