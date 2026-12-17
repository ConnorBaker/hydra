import Batteries.Tactic.OpenPrivate
import HydraEvaluationLaws.Remote.JournalPrefix
import HydraEvaluationPostgres.Journal
import HydraEvaluationPostgres.Protected
import HydraEvaluationPostgres.Protected.Reads
import HydraEvaluationRpc.Grpc.Client
import HydraEvaluationRpcLaws.ReportRanges.Fallback
import HydraEvaluationRpcLaws.ReportRanges.OpenSource
import HydraEvaluationRpcLaws.ReportRanges.Serving
import HydraFoundation.EST

namespace Hydra.Evaluator.Grpc.OpenSource.Postgres

open ReportRanges (World Returns)
open PostgresJournal PageWire
open Remote.PageHistory (Entry Writes)
open Hydra.AuthorityPromotion (State)
open private parseOrdinal parseHex from HydraEvaluationPostgres.Journal
open private Protected.read from HydraEvaluationPostgres.Protected
open private checkRequest frontierQuery from HydraEvaluationPostgres.Protected.Reads
open private readRanges readOpenSource readUnary ReadMethod.wrap from HydraEvaluationRpc.Grpc.Client
open private TerminalRange.body from HydraEvaluationRpcLaws.ReportRanges.Serving

variable {id server : JournalAuthority.Id} {h : Protected server} {attempt : Journal.Attempt}
  {ordinal serverBudget : Nat} {source : ByteArray} {state : State Entry}

/-- A three-field result reflects an eligible open snapshot of this
attempt at the requested frontier. The SQL bytea slice uses capped
arguments. The snapshots need not be identical across queries. -/
def RowAt (h : Protected server) (attempt : Journal.Attempt) (ordinal serverBudget : Nat)
    (state : State Entry) (offset : Nat) (start : World) : Prop :=
  ∀ a answer b size token payload,
    Returns (checkRequest offset maxChunkBytes) start () a →
    Returns (Protected.read h (frontierQuery attempt ordinal offset maxChunkBytes serverBudget false))
      a answer b →
    answer.splitOn ":" = [size, token, payload] →
    ∃ binding reports, Remote.PageHistory.Served state attempt ⟨binding, reports, none⟩ ∧ reports.length = ordinal ∧
      binding.size ≤ 1073741823 ∧ size.toNat? = some binding.size ∧
      ∀ u bytes v, Returns (parseHex payload) u bytes v →
        bytes = binding.extract (min offset 1073741823)
          (min offset 1073741823 + min maxChunkBytes 1073741823)

/-- All open slices used by the generic reconstruction premise are
served above a common protected cut. -/
def Rows (h : Protected server) (attempt : Journal.Attempt) (ordinal serverBudget : Nat)
    (state : State Entry) : Prop :=
  ∀ offset start, RowAt h attempt ordinal serverBudget state offset start

private theorem ioStep {α β : Type} {x : IO α} {k : α → IO β} {b : β} {s t : World} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := Hydra.EST.bind_ok

/-- Invert the guarded query, parsing and length check. An accepted
offset is in bounds, so the PostgreSQL cap does not change the interval. -/
theorem observed {offset a c b}
    (row : RowAt h attempt ordinal serverBudget state offset a)
    (ran : Returns (h.openSourceChunks attempt ordinal offset maxChunkBytes serverBudget) a (.chunk c) b) :
    ∃ binding reports, Remote.PageHistory.Served state attempt ⟨binding, reports, none⟩ ∧ reports.length = ordinal ∧
      c.sourceSize = binding.size ∧ c.bytes = binding.extract offset (offset + maxChunkBytes) := by
  unfold Returns Protected.openSourceChunks at ran
  obtain ⟨⟨⟩, u, request, rest⟩ := ioStep.mp ran
  obtain ⟨answer, v, query, result⟩ := ioStep.mp rest
  generalize fields : answer.splitOn ":" = parts at result
  split at result <;> try cases result
  obtain ⟨binding, reports, served, count, cap, size, content⟩ :=
    row u answer v _ _ _ request query fields
  obtain ⟨_, _, parsed, rest⟩ := ioStep.mp result
  obtain ⟨_, _, _, rest⟩ := ioStep.mp rest
  obtain ⟨bytes, _, parse, finish⟩ := ioStep.mp rest
  have eq := content _ _ _ parse
  unfold parseOrdinal at parsed
  rw [size] at parsed
  cases parsed
  dsimp only at finish
  split at finish
  case isFalse => cases finish
  rename_i checked
  cases finish
  simp only [Bool.and_eq_true, Protected.fits, decide_eq_true_eq] at checked
  have wire : maxChunkBytes ≤ 1073741823 := by decide
  rw [Nat.min_eq_left (Nat.le_trans checked.2.1 cap), Nat.min_eq_left wire] at eq
  exact ⟨binding, reports, served, count, rfl, eq⟩

variable {producer : Journal.Store ByteArray ByteArray ByteArray} {written : List ByteArray}
  {outcome : Option ByteArray} {x y : World}

/-- A protected Begin fixes the source of every successful reply,
independently of the snapshot token. -/
theorem slices (rows : Rows h attempt ordinal serverBudget state)
    (writes : Writes state producer attempt source x written outcome y) (token : ByteArray) :
    Slices h.openSourceChunks attempt ordinal serverBudget token source := by
  intro offset a c b ran _
  obtain ⟨binding, _, served, _, size, data⟩ := observed (rows offset a) ran
  have same : binding = source := (writes.prefix served).1
  subst binding
  exact ⟨size, data⟩

/-- After a protected seal, no subsequent eligible SQL reply can
supply even a single open slice at any requested frontier. -/
theorem after_seal {offset a c b value} (row : RowAt h attempt ordinal serverBudget state offset a)
    (writes : Writes state producer attempt source x written (some value) y) :
    ¬ Returns (h.openSourceChunks attempt ordinal offset maxChunkBytes serverBudget) a (.chunk c) b := by
  intro ran
  obtain ⟨_, _, served, _⟩ := observed row ran
  cases ((writes.prefix served).2.2 value rfl).2

variable {endpoint : Endpoint} {deadline limit budget : Nat} {s t u w z v : World}
  {base : _root_.Grpc.Server} {missing terminal : _root_.Grpc.Status}

/-- Two zero-offset misses select the open callback under the original
deadline. The public page identifies the protected source and its count.
The successful observation witnesses an open snapshot above the cut. -/
theorem readPage {echo result}
    (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (started : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (exhausted : Fallback.Exhausted endpoint deadline (some id) attempt ordinal limit t u)
    (report : Returns (readRanges endpoint deadline attempt ordinal (some id) budget)
      u (.error (0, .status missing)) w)
    (code : missing.code = .notFound)
    (small : (TerminalRange.body attempt ordinal 0).size ≤ maxRequestBytes)
    (unary : Returns (readUnary endpoint deadline ReadMethod.terminal.qualified
      (ReadMethod.wrap .terminal id.val (TerminalRange.body attempt ordinal 0))
      (maxPageBytes + ReadMethod.terminal.allowance)) w (.error (.status terminal)) z)
    (absent : terminal.code = .notFound)
    (paired : Paired endpoint deadline id attempt ordinal budget base h.openSourceChunks server serverBudget)
    (rows : Rows h attempt ordinal serverBudget state)
    (writes : Writes state producer attempt source x written outcome y)
    (opened : Returns (readOpenSource endpoint deadline attempt ordinal (some id) budget terminal)
      z (.ok (echo, result)) v) :
    server = id ∧ source.size ≤ budget ∧ source.size ≤ serverBudget ∧ outcome = none ∧
      (∃ reports, Remote.PageHistory.Served state attempt ⟨source, reports, none⟩ ∧
        written <+: reports ∧ reports.length = ordinal) ∧
      (readerAtAuthority endpoint id budget).reader.readPage attempt ordinal limit s =
        .ok (.page ⟨attempt, source, ordinal, #[], none⟩) v := by
  obtain ⟨same, first, a, b, called, _, _, _, _, _, recover⟩ := reconstructed paired opened
  obtain ⟨label, clientFit, serverFit, page⟩ := recover source (slices rows writes _)
  obtain ⟨binding, reports, served, count, _⟩ := observed (rows 0 a) called
  obtain ⟨fixed, prior, closed⟩ := writes.prefix served
  change binding = source at fixed
  subst binding
  have unsealed : outcome = none := by
    cases eq : outcome with
    | none => rfl
    | some value => cases (closed value eq).2
  refine ⟨same, clientFit, serverFit, unsealed, ⟨reports, served, prior, count⟩, ?_⟩
  rw [label, page] at opened
  apply Fallback.terminal_linked valid started exhausted report code
  apply TerminalRange.first_status small unary
  rw [ite_eq_left (show (terminal.code == .notFound) = true from by rw [absent]; rfl)]
  exact opened

end Hydra.Evaluator.Grpc.OpenSource.Postgres
