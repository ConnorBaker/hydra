module

public import HydraEvaluationPostgres.Journal
public import HydraEvaluationPostgres.Protected
public import HydraEvaluationPostgres.Protected.Reads
public import HydraEvaluationRpc.Grpc.Client
public import HydraEvaluationRpcLaws.ReportRanges.Terminal
import HydraFoundationProof.WP
import all HydraEvaluationPostgres.Journal
import all HydraEvaluationPostgres.Protected
import all HydraEvaluationPostgres.Protected.Reads
import all HydraEvaluationRpc.Grpc.Client
import all HydraEvaluationRpcLaws.ReportRanges.Terminal
import all HydraEvaluationLaws.ReportRanges.Poll

namespace Hydra.Evaluator.Grpc.TerminalRange.Postgres

open ReportRanges (World Returns)
open PostgresJournal
open Hydra.Evaluator.PostgresJournal.Protected (frontierQuery)
open scoped Hydra.WP

variable {id server : JournalAuthority.Id} {h : Protected server} {attempt : Journal.Attempt}
  {count serverBudget : Nat} {source outcome : ByteArray}

/-- Every data row returned by the guarded query describes the same retained
seal. Decimal fields specify the split. The decoded payload concatenates
the two SQL substrings. No relation on the opaque label is required. -/
public def Rows (h : Protected server) (attempt : Journal.Attempt) (count serverBudget : Nat)
    (source outcome : ByteArray) : Prop :=
  ∀ offset a answer b s o token payload,
    Returns (Protected.read h (frontierQuery attempt count offset maxChunkBytes serverBudget true))
      a answer b →
    answer.splitOn ":" = [s, o, token, payload] →
    s.toNat? = some source.size ∧ o.toNat? = some outcome.size ∧
    ∀ u bytes v, Returns (parseHex payload) u bytes v →
      bytes = source.extract offset (offset + maxChunkBytes) ++
        outcome.extract (offset - source.size) (offset - source.size +
          min (min maxChunkBytes 1073741823) (offset + maxChunkBytes - source.size))

section
open scoped Hydra.WP
set_option experimental.vcgen true

/-- Invert the callback through its actual query and parsers. The two
SQL slice lengths give exactly one wire interval, including a split. -/
public theorem slices (rows : Rows h attempt count serverBudget source outcome) :
    Slices h.terminalChunks attempt count serverBudget source outcome := by
  intro offset a c b ran
  unfold Returns Protected.terminalChunks at ran
  obtain ⟨_, u0, _, rest⟩ := Hydra.WP.EIO.bind_ok ran
  obtain ⟨answer, u1, query, rest⟩ := Hydra.WP.EIO.bind_ok rest
  rcases fields : answer.splitOn ":" with _ | ⟨s, _ | ⟨o, _ | ⟨token, _ | ⟨payload, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    rw [fields] at rest
  · simp only at rest; exact False.elim (Hydra.WP.EIO.throw_ok_absurd rest)
  · by_cases ha : s = "absent"
    · subst ha; cases (Hydra.WP.EIO.pure_ok rest).1
    · by_cases hl : s = "large"
      · subst hl; cases (Hydra.WP.EIO.pure_ok rest).1
      · simp [ha, hl] at rest; exact False.elim (Hydra.WP.EIO.throw_ok_absurd rest)
  · simp only at rest; exact False.elim (Hydra.WP.EIO.throw_ok_absurd rest)
  · simp only at rest; exact False.elim (Hydra.WP.EIO.throw_ok_absurd rest)
  · simp only at rest
    obtain ⟨srcSz, u2, hsrc, rest⟩ := Hydra.WP.EIO.bind_ok rest
    obtain ⟨outSz, u3, hout, rest⟩ := Hydra.WP.EIO.bind_ok rest
    obtain ⟨snapshot, u4, _, rest⟩ := Hydra.WP.EIO.bind_ok rest
    obtain ⟨bytes, u5, hbytes, rest⟩ := Hydra.WP.EIO.bind_ok rest
    split at rest
    · rename_i hguard
      obtain ⟨hc, rfl⟩ := Hydra.WP.EIO.pure_ok rest
      cases hc
      obtain ⟨srcEq, dstEq, content⟩ := rows offset u0 answer u1 s o token payload query fields
      unfold parseOrdinal at hsrc hout
      rw [srcEq] at hsrc
      rw [dstEq] at hout
      obtain ⟨hs, _⟩ := Hydra.WP.EIO.pure_ok hsrc
      obtain ⟨ho, _⟩ := Hydra.WP.EIO.pure_ok hout
      subst srcSz outSz
      have eq := content u4 bytes u5 hbytes
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      have hfits : Protected.fits (source.size + outcome.size) offset maxChunkBytes bytes = true := hguard.2
      simp only [Protected.fits, decide_eq_true_eq] at hfits
      have wire : maxChunkBytes ≤ 1073741823 := by decide
      have endEq : offset - source.size + min maxChunkBytes (offset + maxChunkBytes - source.size) =
          offset + maxChunkBytes - source.size := by omega
      refine ⟨rfl, rfl, ?_⟩
      rw [eq, Nat.min_eq_left wire, endEq]
      ext1
      simp only [ByteArray.data_append, ByteArray.data_extract, Array.extract_append, ByteArray.size_data]
    · obtain ⟨_, _, hthrow, _⟩ := Hydra.WP.EIO.bind_ok rest
      exact False.elim (Hydra.WP.EIO.throw_ok_absurd hthrow)
  · simp only at rest; exact False.elim (Hydra.WP.EIO.throw_ok_absurd rest)

end

variable {endpoint : Endpoint} {deadline budget : Nat} {s t : World}
  {base : _root_.Grpc.Server} {echo : Option String} {absent : _root_.Grpc.Status}

/-- If the terminal fallback is paired with the protected PostgreSQL
handler under its own authority, the public read recovers that journal's
retained page under both reconstruction budgets. -/
public theorem readPage {limit : Nat} {u w v : World} {p : Journal.Page ByteArray ByteArray ByteArray}
    (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (started : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (exhausted : Fallback.Exhausted endpoint deadline (some id) attempt count limit t u)
    (missing : Returns (readRanges endpoint deadline attempt count (some id) budget)
      u (.error (0, .status absent)) w)
    (code : absent.code = .notFound)
    (paired : Paired endpoint deadline id attempt count budget base h.terminalChunks server serverBudget)
    (rows : Rows h attempt count serverBudget source outcome)
    (terminal : Returns (readTerminal endpoint deadline attempt count (some id) budget absent)
      w (.ok (echo, .page p)) v)
    (closed : p.terminal.isSome) :
    server = id ∧ source.size + outcome.size ≤ budget ∧ source.size + outcome.size ≤ serverBudget ∧
      (readerAtAuthority endpoint id budget).reader.readPage attempt count limit s =
        .ok (.page ⟨attempt, source, count, #[], some ⟨count, outcome⟩⟩) v :=
  TerminalRange.readPage valid started exhausted missing code paired (slices rows) terminal closed

end Hydra.Evaluator.Grpc.TerminalRange.Postgres
