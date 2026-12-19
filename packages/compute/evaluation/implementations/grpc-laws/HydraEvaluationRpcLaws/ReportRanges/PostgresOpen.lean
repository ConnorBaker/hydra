module

public import HydraEvaluationLaws.Remote.JournalPrefix
public import HydraEvaluationPostgres.Journal
public import HydraEvaluationPostgres.Protected
public import HydraEvaluationPostgres.Protected.Reads
public import HydraEvaluationRpc.Grpc.Client
public import HydraEvaluationRpcLaws.ReportRanges.Fallback
public import HydraEvaluationRpcLaws.ReportRanges.OpenSource
public import HydraEvaluationRpcLaws.ReportRanges.Serving
import HydraFoundationProof.WP
import all HydraEvaluationPostgres.Journal
import all HydraEvaluationPostgres.Protected
import all HydraEvaluationPostgres.Protected.Reads
import all HydraEvaluationRpc.Grpc.Client
import all HydraEvaluationRpcLaws.ReportRanges.OpenSource
import all HydraEvaluationRpcLaws.ReportRanges.Serving
import all HydraEvaluationLaws.ReportRanges.Poll

namespace Hydra.Evaluator.Grpc.OpenSource.Postgres

open ReportRanges (World Returns)
open PostgresJournal PageWire
open Remote.PageHistory (Entry Writes)
open Hydra.AuthorityPromotion (State)
open Hydra.Evaluator.PostgresJournal.Protected (checkRequest frontierQuery)
open scoped Hydra.WP

variable {id server : JournalAuthority.Id} {h : Protected server} {attempt : Journal.Attempt}
  {ordinal serverBudget : Nat} {source : ByteArray} {state : State Entry}

/-- A three-field result reflects an eligible open snapshot of this
attempt at the requested frontier. The SQL bytea slice uses capped
arguments. The snapshots need not be identical across queries. -/
public def RowAt (h : Protected server) (attempt : Journal.Attempt) (ordinal serverBudget : Nat)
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
public def Rows (h : Protected server) (attempt : Journal.Attempt) (ordinal serverBudget : Nat)
    (state : State Entry) : Prop :=
  ∀ offset start, RowAt h attempt ordinal serverBudget state offset start

section
open scoped Hydra.WP
set_option experimental.vcgen true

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

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem eio_throw_ne_ok {ε α : Type} {e : ε} {a : α} {s t : World}
    (h : (throw e : EIO ε α) s = .ok a t) : False := by
  apply Hydra.WP.Triple.of_ok h
  vcgen

/-- Invert the guarded query, parsing and length check. An accepted
offset is in bounds, so the PostgreSQL cap does not change the interval. -/
public theorem observed {offset a c b}
    (row : RowAt h attempt ordinal serverBudget state offset a)
    (ran : Returns (h.openSourceChunks attempt ordinal offset maxChunkBytes serverBudget) a (.chunk c) b) :
    ∃ binding reports, Remote.PageHistory.Served state attempt ⟨binding, reports, none⟩ ∧ reports.length = ordinal ∧
      c.sourceSize = binding.size ∧ c.bytes = binding.extract offset (offset + maxChunkBytes) := by
  unfold Returns Protected.openSourceChunks at ran
  obtain ⟨_, u0, req, rest⟩ := io_bind_ok.mp ran
  obtain ⟨answer, u1, query, rest⟩ := io_bind_ok.mp rest
  rcases fields : answer.splitOn ":" with _ | ⟨s, _ | ⟨token, _ | ⟨payload, _ | ⟨_, _⟩⟩⟩⟩ <;>
    rw [fields] at rest
  · simp only at rest; exact False.elim (eio_throw_ne_ok rest)
  · by_cases ha : s = "absent"
    · subst ha; cases (eio_pure_ok rest).1
    · by_cases hl : s = "large"
      · subst hl; cases (eio_pure_ok rest).1
      · simp [ha, hl] at rest; exact False.elim (eio_throw_ne_ok rest)
  · simp only at rest; exact False.elim (eio_throw_ne_ok rest)
  · simp only at rest
    obtain ⟨size, u2, hsz, rest⟩ := io_bind_ok.mp rest
    obtain ⟨snapshot, u3, _, rest⟩ := io_bind_ok.mp rest
    obtain ⟨bytes, u4, hbytes, rest⟩ := io_bind_ok.mp rest
    split at rest
    · rename_i hguard
      obtain ⟨hc, rfl⟩ := eio_pure_ok rest
      cases hc
      obtain ⟨binding, reports, served, count, cap, sizeEq, content⟩ :=
        row u0 answer u1 s token payload req query fields
      unfold parseOrdinal at hsz
      rw [sizeEq] at hsz
      obtain ⟨hs, _⟩ := eio_pure_ok hsz
      subst size
      have eq := content u3 bytes u4 hbytes
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      have hfits : Protected.fits binding.size offset maxChunkBytes bytes = true := hguard.2
      unfold Protected.fits at hfits
      simp only [decide_eq_true_eq] at hfits
      have hle : offset ≤ 1073741823 := Nat.le_trans hfits.1 cap
      have wire : maxChunkBytes ≤ 1073741823 := by decide
      refine ⟨binding, reports, served, count, rfl, ?_⟩
      rw [eq, Nat.min_eq_left hle, Nat.min_eq_left wire]
    · obtain ⟨_, _, hthrow, _⟩ := io_bind_ok.mp rest
      exact False.elim (eio_throw_ne_ok hthrow)
  · simp only at rest; exact False.elim (eio_throw_ne_ok rest)

end

variable {producer : Journal.Store ByteArray ByteArray ByteArray} {written : List ByteArray}
  {outcome : Option ByteArray} {x y : World}

/-- A protected Begin fixes the source of every successful reply,
independently of the snapshot token. -/
public theorem slices (rows : Rows h attempt ordinal serverBudget state)
    (writes : Writes state producer attempt source x written outcome y) (token : ByteArray) :
    Slices h.openSourceChunks attempt ordinal serverBudget token source := by
  intro offset a c b ran _
  obtain ⟨binding, _, served, _, size, data⟩ := observed (rows offset a) ran
  have same : binding = source := (writes.prefix served).1
  subst binding
  exact ⟨size, data⟩

/-- After a protected seal, no subsequent eligible SQL reply can
supply even a single open slice at any requested frontier. -/
public theorem after_seal {offset a c b value} (row : RowAt h attempt ordinal serverBudget state offset a)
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
public theorem readPage {echo result}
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
