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

private abbrev Value := Except ReadError (Option String × BytesResult)
private abbrev State (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count : Nat) :=
  Session ⟨some id.val, attempt, count, maxChunkBytes⟩
private abbrev Frame (id : JournalAuthority.Id) (attempt : Journal.Attempt) (count : Nat) :=
  Option Value × State id attempt count × Option Nat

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

private theorem loop {P : Prop} {xs : List Nat} {result : Value}
    {step : Nat → Frame id attempt count → IO (ForInStep (Frame id attempt count))}
    {finish : Frame id attempt count → IO Value}
    (run : (forIn xs (none, .start _, none) step >>= finish) s = .ok result t)
    (done : ∀ pair u, finish pair u = .ok result t → pair.1 = some result)
    (one : ∀ n (prior : State id attempt count) boundary a b out,
      prior.bytes = (source ++ outcome).extract 0 prior.bytes.size →
      step n (none, prior, boundary) a = .ok out b →
      match out with
      | .done value => value.1 = some result → P
      | .yield value => value.1 = none ∧
          value.2.1.bytes = (source ++ outcome).extract 0 value.2.1.bytes.size) : P := by
  obtain ⟨last, u, ran, ret⟩ := ioStep.mp run
  have eq := done _ _ ret
  suffices ∀ (p : State id attempt count) boundary a,
      p.bytes = (source ++ outcome).extract 0 p.bytes.size →
      forIn xs (none, p, boundary) step a = .ok last u → P by
    exact this _ _ _ (by simp [Session.start]) ran
  clear ran run
  induction xs with
  | nil =>
    intro p _ _ _ h
    rw [List.forIn_nil] at h
    obtain ⟨hh, _⟩ := eio_pure_ok h
    cases hh
    cases eq
  | cons n ns ih =>
    intro p boundary a prefixOk h
    rw [List.forIn_cons] at h
    obtain ⟨out, b, read, rest⟩ := ioStep.mp h
    have valid := one n p boundary a b out prefixOk read
    rcases out with v | ⟨tag, q, split⟩
    · dsimp only at rest
      obtain ⟨rfl, _⟩ := eio_pure_ok rest
      exact valid eq
    · obtain ⟨rfl, next⟩ := valid
      exact ih q split b next rest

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
  unfold Returns readTerminal at ok
  dsimp only at ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  refine loop (id := id) (attempt := attempt) (count := count) (source := source) (outcome := outcome) ok ?_ ?_
  · rintro ⟨_ | status, prior⟩ v ret
    · cases (eio_pure_ok ret).1
    · obtain ⟨hr, _⟩ := eio_pure_ok ret
      cases hr
      rfl
  intro n prior boundary a b out prefixOk step
  obtain ⟨answer, u, call, decided⟩ := ioStep.mp step
  rcases answer with failure | ⟨tag, bytes⟩
  · cases failure
    case invalidRequest | transport | invalidReply =>
      dsimp only at decided
      obtain ⟨hd, _⟩ := eio_pure_ok decided
      cases hd
      intro impossible
      cases impossible
    dsimp only at decided
    split at decided
    · obtain ⟨result, v, opened, done⟩ := ioStep.mp decided
      obtain ⟨hd, _⟩ := eio_pure_ok done
      cases hd
      intro same
      cases same
      obtain ⟨_, eq⟩ := openResult (OpenSource.calls opened)
      cases eq
      contradiction
    · obtain ⟨hd, _⟩ := eio_pure_ok decided
      cases hd
      intro impossible
      cases impossible
  dsimp only at decided
  cases decoded : decodeTerminalChunk attempt count prior.bytes.size budget bytes with
  | error =>
    rw [decoded] at decided
    dsimp only at decided
    obtain ⟨hd, _⟩ := eio_pure_ok decided
    cases hd
    intro impossible
    cases impossible
  | ok c =>
    rw [decoded] at decided
    have success : Decoded endpoint deadline id attempt count prior.bytes.size budget a u tag c :=
      ⟨bytes, call, decoded⟩
    dsimp only at decided
    split at decided
    · obtain ⟨hd, _⟩ := eio_pure_ok decided
      cases hd
      intro impossible
      cases impossible
    rcases accepted : prior.accept ⟨tag, ⟨c.attempt, c.reportCount, c.offset, c.sourceSize + c.outcomeSize,
        c.snapshot, none, c.bytes⟩⟩ with _ | next
    · rw [accepted] at decided
      dsimp only at decided
      obtain ⟨hd, _⟩ := eio_pure_ok decided
      cases hd
      intro impossible
      cases impossible
    rw [accepted] at decided
    obtain ⟨same, cf, sf, a', b', response⟩ := associated paired success
    obtain ⟨src, dst, slice⟩ := stored _ _ _ _ response
    rw [src, dst] at cf sf
    by_cases full : next.bytes.size = c.sourceSize + c.outcomeSize
    · simp only [terminalPage?, full, beq_self_eq_true, ↓reduceIte] at decided
      obtain ⟨hd, _⟩ := eio_pure_ok decided
      cases hd
      intro actual
      cases actual
      obtain ⟨_, label, left, right⟩ := completed paired success accepted full prefixOk
        (fun a b raw res => stored _ a raw b res)
      exact ⟨same, label, cf, sf, by rw [left, right]⟩
    · simp only [terminalPage?, beq_eq_false_iff_ne.mpr full, Bool.false_eq_true, ↓reduceIte] at decided
      obtain ⟨hd, _⟩ := eio_pure_ok decided
      cases hd
      refine ⟨rfl, ?_⟩
      have len := (Session.checked accepted).2.2.2.2.2
      have short : prior.bytes.size + maxChunkBytes ≤ c.sourceSize + c.outcomeSize := by
        apply Nat.le_of_not_gt
        intro long
        exact full (len.trans (Nat.min_eq_right (Nat.le_of_lt long)))
      rw [len, Nat.min_eq_left short]
      rw [← Journal.append_report_chunk_preserves_prefix _ _ _ _ _ prefixOk slice]
      unfold Session.accept at accepted
      split at accepted
      · cases accepted
        split
        · change ByteArray.empty ++ prior.bytes ++ c.bytes = _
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
