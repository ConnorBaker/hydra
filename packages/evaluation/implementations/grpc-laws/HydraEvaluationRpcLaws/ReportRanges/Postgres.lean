import Batteries.Tactic.OpenPrivate
import HydraEvaluationPostgres.Journal
import HydraEvaluationPostgres.Protected
import HydraEvaluationPostgres.Protected.Reads
import HydraEvaluationRpc.Grpc.Client
import HydraEvaluationRpcLaws.ReportRanges.Terminal
import HydraFoundation.EST

namespace Hydra.Evaluator.Grpc.TerminalRange.Postgres

open ReportRanges (World Returns)
open PostgresJournal
open private parseOrdinal parseHex from HydraEvaluationPostgres.Journal
open private Protected.read from HydraEvaluationPostgres.Protected
open private frontierQuery from HydraEvaluationPostgres.Protected.Reads
open private readRanges readTerminal from HydraEvaluationRpc.Grpc.Client

variable {id server : JournalAuthority.Id} {h : Protected server} {attempt : Journal.Attempt}
  {count serverBudget : Nat} {source outcome : ByteArray}

/-- Every data row returned by the guarded query describes the same retained
seal. Decimal fields specify the split. The decoded payload concatenates
the two SQL substrings. No relation on the opaque label is required. -/
def Rows (h : Protected server) (attempt : Journal.Attempt) (count serverBudget : Nat)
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

private theorem ioStep {α β : Type} {x : IO α} {k : α → IO β} {b : β} {s t : World} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := Hydra.EST.bind_ok

/-- Invert the callback through its actual query and parsers. The two
SQL slice lengths give exactly one wire interval, including a split. -/
theorem slices (rows : Rows h attempt count serverBudget source outcome) :
    Slices h.terminalChunks attempt count serverBudget source outcome := by
  intro offset a c b ran
  unfold Returns Protected.terminalChunks at ran
  obtain ⟨_, u, _, rest⟩ := ioStep.mp ran
  obtain ⟨answer, v, query, result⟩ := ioStep.mp rest
  generalize fields : answer.splitOn ":" = parts at result
  split at result <;> try cases result
  obtain ⟨src, dst, content⟩ := rows offset u answer v _ _ _ _ query fields
  obtain ⟨left, a₁, l, rest⟩ := ioStep.mp result
  obtain ⟨right, a₂, r, rest⟩ := ioStep.mp rest
  obtain ⟨_, a₃, _, rest⟩ := ioStep.mp rest
  obtain ⟨bytes, a₄, parse, finish⟩ := ioStep.mp rest
  have eq := content _ _ _ parse
  unfold parseOrdinal at l r
  rw [src] at l
  rw [dst] at r
  cases l
  cases r
  dsimp only at finish
  split at finish <;> cases finish
  refine ⟨rfl, rfl, ?_⟩
  have wire : maxChunkBytes ≤ 1073741823 := by decide
  dsimp only
  rw [eq, ByteArray.extract_append, Nat.min_eq_left wire]
  have endEq : offset - source.size + min maxChunkBytes (offset + maxChunkBytes - source.size) =
      offset + maxChunkBytes - source.size := by omega
  rw [endEq]

variable {endpoint : Endpoint} {deadline budget : Nat} {s t : World}
  {base : _root_.Grpc.Server} {echo : Option String} {absent : _root_.Grpc.Status}

/-- If the terminal fallback is paired with the protected PostgreSQL
handler under its own authority, the public read recovers that journal's
retained page under both reconstruction budgets. -/
theorem readPage {limit : Nat} {u w v : World} {p : Journal.Page ByteArray ByteArray ByteArray}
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
