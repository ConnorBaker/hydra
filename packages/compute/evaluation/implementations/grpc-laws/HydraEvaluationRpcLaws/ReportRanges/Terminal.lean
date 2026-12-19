module

import HydraFoundationProof.WP
public import HydraEvaluationRpc.Grpc.Client
public import HydraEvaluationRpcLaws.ReportRanges.Fallback
public import HydraEvaluationRpcLaws.ReportRanges.OpenSource
public import HydraEvaluationRpcLaws.ReportRanges.Serving
import all HydraEvaluationRpc.Grpc.Client
import all HydraEvaluationRpcLaws.ReportRanges.Fallback
import all HydraEvaluationRpcLaws.ReportRanges.OpenSource
import all HydraEvaluationRpcLaws.ReportRanges.Serving
import all HydraEvaluationLaws.ReportRanges.Poll
import all HydraEvaluationLaws.ReportRanges.Refinement

/-! Recover the retained terminal from all responses in a qualified pull.
The retained source and outcome are supplied independently of the wire. -/

namespace Hydra.Evaluator.Grpc.TerminalRange

open ReportRanges (Session World Returns)
open PageWire
open scoped Hydra.WP

set_option experimental.vcgen true

variable {endpoint : Endpoint} {deadline count budget serverBudget : Nat}
  {attempt : Journal.Attempt} {id server : JournalAuthority.Id} {s t : World}
  {base : _root_.Grpc.Server} {reader : Journal.TerminalChunks}
  {source outcome : ByteArray} {echo : Option String} {absent : _root_.Grpc.Status}

private abbrev State (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count : Nat) :=
  Session ⟨some id.val, attempt, count, maxChunkBytes⟩

/-- Every successful terminal callback for this attempt and count serves
the split and slice of the independently retained bytes. -/
public def Slices (reader : Journal.TerminalChunks) (attempt : Journal.Attempt)
    (count serverBudget : Nat) (source outcome : ByteArray) : Prop :=
  ∀ offset a c b, Returns (reader attempt count offset maxChunkBytes serverBudget) a (.chunk c) b →
    c.sourceSize = source.size ∧ c.outcomeSize = outcome.size ∧
      c.bytes = (source ++ outcome).extract offset (offset + maxChunkBytes)

private theorem openResult {prior : State id attempt count} {fuel result}
    (pull : OpenSource.Pull endpoint deadline id attempt count budget prior s fuel echo result t) :
    ∃ bytes, result = .page ⟨attempt, bytes, count, #[], none⟩ := by
  induction pull with
  | done => exact ⟨_, rfl⟩
  | more _ _ _ _ ih => exact ih

private theorem ioStep {α β : Type} {x : IO α} {k : α → IO β} {b : β} :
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

private theorem terminalStep
    {cur : Journal.PullSession (Option ReportRanges.Header × Option Nat)}
    {a b : World}
    {val : Sum (Journal.PullSession (Option ReportRanges.Header × Option Nat))
      (Option String × BytesResult)}
    (step : readTerminalStep endpoint deadline attempt count (some id) budget absent cur a =
      .ok (.ok val) b) :
    let prior : State id attempt count := ⟨cur.header.1, cur.bytes, none⟩
    (∃ e p, val = .inr (e, .page p) ∧ p.terminal = none) ∨
    ∃ tag c next,
      Decoded endpoint deadline id attempt count prior.bytes.size budget a b tag c ∧
      prior.accept ⟨tag, ⟨c.attempt, c.reportCount, c.offset,
        ⟨c.sourceSize + c.outcomeSize, c.snapshot⟩, none, c.bytes⟩⟩ = some next ∧
      ((next.bytes.size = c.sourceSize + c.outcomeSize ∧
          ∃ page, terminalPage? attempt count c next.bytes = some page ∧
            val = .inr (tag, page)) ∨
        (next.bytes.size ≠ c.sourceSize + c.outcomeSize ∧
          val = .inl ⟨(next.header, some c.sourceSize), next.bytes⟩)) := by
  unfold readTerminalStep at step
  dsimp only at step ⊢
  obtain ⟨answer, u, call, decided⟩ := ioStep.mp step
  rcases answer with failure | ⟨tag, bytes⟩
  · cases failure
    case invalidRequest | transport | invalidReply => cases (eio_pure_ok decided).1
    dsimp only at decided
    split at decided
    · obtain ⟨result, v, opened, done⟩ := ioStep.mp decided
      cases result with
      | error => cases (eio_pure_ok done).1
      | ok res =>
        obtain ⟨hd, rfl⟩ := eio_pure_ok done
        obtain ⟨w, eq⟩ := openResult (OpenSource.calls opened)
        exact .inl ⟨res.1, ⟨attempt, w, count, #[], none⟩,
          (Except.ok.inj hd).symm.trans (congrArg Sum.inr (Prod.ext rfl eq)), rfl⟩
    · cases (eio_pure_ok decided).1
  dsimp only at decided
  cases decoded : decodeTerminalChunk attempt count cur.bytes.size budget bytes with
  | error =>
    rw [decoded] at decided
    cases (eio_pure_ok decided).1
  | ok c =>
    rw [decoded] at decided
    have success : Decoded endpoint deadline id attempt count cur.bytes.size budget a u tag c :=
      ⟨bytes, call, decoded⟩
    dsimp only at decided
    split at decided
    · cases (eio_pure_ok decided).1
    let prior : State id attempt count := ⟨cur.header.1, cur.bytes, none⟩
    rcases accepted : prior.accept ⟨tag, ⟨c.attempt, c.reportCount, c.offset,
        ⟨c.sourceSize + c.outcomeSize, c.snapshot⟩, none, c.bytes⟩⟩ with _ | next
    · rw [accepted] at decided
      cases (eio_pure_ok decided).1
    rw [accepted] at decided
    dsimp only at decided
    by_cases full : next.bytes.size = c.sourceSize + c.outcomeSize
    · simp only [terminalPage?, full, beq_self_eq_true, ↓reduceIte] at decided
      obtain ⟨hd, rfl⟩ := eio_pure_ok decided
      exact .inr ⟨tag, c, next, success, accepted, .inl ⟨full, _, by simp [terminalPage?, full],
        (Except.ok.inj hd).symm⟩⟩
    · simp only [terminalPage?, beq_eq_false_iff_ne.mpr full, Bool.false_eq_true, ↓reduceIte] at decided
      obtain ⟨hd, rfl⟩ := eio_pure_ok decided
      exact .inr ⟨tag, c, next, success, accepted, .inr ⟨full, (Except.ok.inj hd).symm⟩⟩

/-- An installed qualified terminal read that returns a sealed page recovers
the retained source and outcome. The open fallback cannot yield a seal. -/
public theorem reassembled {p : Journal.Page ByteArray ByteArray ByteArray}
    (paired : Paired endpoint deadline id attempt count budget base reader server serverBudget)
    (stored : Slices reader attempt count serverBudget source outcome)
    (ok : Returns (readTerminal endpoint deadline attempt count (some id) budget absent)
      s (.ok (echo, .page p)) t)
    (closed : p.terminal.isSome) :
    server = id ∧ echo = some id.val ∧ source.size + outcome.size ≤ budget ∧
      source.size + outcome.size ≤ serverBudget ∧
      p = ⟨attempt, source, count, #[], some ⟨count, outcome⟩⟩ := by
  unfold Returns readTerminal Journal.PullSession.pull at ok
  refine Qualified.pull_ok (P := fun _ cur _ =>
      cur.bytes = (source ++ outcome).extract 0 cur.bytes.size →
      server = id ∧ echo = some id.val ∧ source.size + outcome.size ≤ budget ∧
        source.size + outcome.size ≤ serverBudget ∧
        p = ⟨attempt, source, count, #[], some ⟨count, outcome⟩⟩)
    ok ?_ ?_ (by simp [Journal.PullSession.start])
  · intro m cur u hStep prefixOk
    rcases terminalStep hStep with ⟨_, _, eq, openTerm⟩ |
        ⟨tag, c, next, success, accepted, ⟨full, page, gotPage, eq⟩ | ⟨_, eq⟩⟩
    · obtain ⟨_, eq⟩ := Prod.mk.inj (Sum.inr.inj eq)
      cases eq
      simp [openTerm] at closed
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
      obtain ⟨_, _, _, _, _, response⟩ := associated paired success
      obtain ⟨src, dst, slice⟩ := stored _ _ _ _ response
      change c.sourceSize = source.size at src
      change c.outcomeSize = outcome.size at dst
      obtain ⟨same, label, left, right⟩ := completed paired success accepted full prefixOk
        (fun a b raw res => stored _ a raw b res)
      obtain ⟨_, cf, sf, _⟩ := associated paired success
      rw [src, dst] at cf sf
      unfold terminalPage? at gotPage
      simp only [full, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at gotPage
      cases gotPage
      exact ⟨same, label, cf, sf, by rw [left, right]⟩
    · cases eq
  · intro m cur u v nextCur hStep ih prefixOk
    rcases terminalStep hStep with ⟨_, _, eq, _⟩ |
        ⟨tag, c, next, success, accepted, ⟨_, _, _, eq⟩ | ⟨partialRead, eq⟩⟩
    · cases eq
    · cases eq
    · cases eq
      apply ih
      obtain ⟨_, _, _, _, _, response⟩ := associated paired success
      obtain ⟨_, _, slice⟩ := stored _ _ _ _ response
      have len := (ReportRanges.Session.checked accepted).2.2.2.2.2
      have short : cur.bytes.size + maxChunkBytes ≤ c.sourceSize + c.outcomeSize := by
        apply Nat.le_of_not_gt
        intro long
        exact partialRead (len.trans (Nat.min_eq_right (Nat.le_of_lt long)))
      change next.bytes.size = min (cur.bytes.size + maxChunkBytes) (c.sourceSize + c.outcomeSize) at len
      rw [len, Nat.min_eq_left short]
      rw [← Journal.append_report_chunk_preserves_prefix _ _ _ _ _ prefixOk slice]
      unfold ReportRanges.Session.accept at accepted
      split at accepted
      · cases accepted
        split
        · change ByteArray.empty ++ cur.bytes ++ c.bytes = _
          simp
        · rfl
      · contradiction

/-- The public authority reader returns the retained terminal under the
original limit and deadline. A NOT_FOUND observation at report byte zero
selects this pull. Its successful echo follows from reconstruction. -/
public theorem readPage {limit : Nat} {u w v : World} {p : Journal.Page ByteArray ByteArray ByteArray}
    (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (started : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (exhausted : Fallback.Exhausted endpoint deadline (some id) attempt count limit t u)
    (missing : Returns (readRanges endpoint deadline attempt count (some id) budget)
      u (.error (0, .status absent)) w)
    (code : absent.code = .notFound)
    (paired : Paired endpoint deadline id attempt count budget base reader server serverBudget)
    (stored : Slices reader attempt count serverBudget source outcome)
    (terminal : Returns (readTerminal endpoint deadline attempt count (some id) budget absent)
      w (.ok (echo, .page p)) v)
    (closed : p.terminal.isSome) :
    server = id ∧ source.size + outcome.size ≤ budget ∧ source.size + outcome.size ≤ serverBudget ∧
      (readerAtAuthority endpoint id budget).reader.readPage attempt count limit s =
        .ok (.page ⟨attempt, source, count, #[], some ⟨count, outcome⟩⟩) v := by
  obtain ⟨same, label, cf, sf, recovered⟩ := reassembled paired stored terminal closed
  rw [label, recovered] at terminal
  exact ⟨same, cf, sf, Fallback.terminal_linked valid started exhausted missing code terminal⟩

/-- A failed positive-offset terminal call ends the public read, including
when the suffix returns NOT_FOUND after earlier accepted data. -/
public theorem readPage_interrupted {limit n : Nat} {u w v : World} {failure : ReadError}
    (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (started : Returns (liftM endpoint.deadline : IO Nat) s deadline t)
    (exhausted : Fallback.Exhausted endpoint deadline (some id) attempt count limit t u)
    (missing : Returns (readRanges endpoint deadline attempt count (some id) budget)
      u (.error (0, .status absent)) w)
    (code : absent.code = .notFound)
    (calls : Interrupted endpoint deadline id attempt count budget failure v (.start _) none w n)
    (within : n ≤ rangeFuel budget) :
    (readerAtAuthority endpoint id budget).reader.readPage attempt count limit s =
      .error (Fallback.readerError failure) v :=
  Fallback.terminal_failed valid started exhausted missing code (interrupted calls within)

end Hydra.Evaluator.Grpc.TerminalRange
