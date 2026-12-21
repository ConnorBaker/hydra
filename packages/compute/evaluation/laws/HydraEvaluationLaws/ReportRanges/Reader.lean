module

public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import HydraAuthority.AuthorityPromotion
public import HydraEvaluation.IetsJournal.Reader
public import HydraEvaluation.ReportRanges
public import HydraEvaluation.ReportRanges.Reader
public import HydraEvaluationLaws.Remote.Poll
public import HydraEvaluationSession.Protocol.EvaluationPages
public import HydraEvaluationSession.Protocol.RangeSession
public import HydraEvaluationSession.Protocol.RangeSession.Global
public import HydraFoundationProof.WP
public import Mathlib.Data.Set.Function
import all HydraAuthority.AuthorityPromotion
import all HydraEvaluation.IetsJournal.Reader
import all HydraEvaluation.ReportRanges
import all HydraEvaluation.ReportRanges.Reader
import all HydraEvaluationApi.Journal
import all HydraEvaluationApi.Remote
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraIngestion.Remote

/-! Origin labelling, range-reducer refinement, bounded range reads, IO session
reconstruction, journal pull, and Iets line polling. -/

namespace Hydra.Evaluator.ReportRanges.Origin

variable {Piece Value Label : Type}

/-- Each labelled observation was actually obtained from a possible
origin with the advertised identity. A piece can be unlabelled before
publication of a terminal result. -/
@[expose] public def Faithful (pieces : List Piece) (label : Piece → Option Label)
    (possible : Set Value) (identity : Value → Label)
    (taken : Piece → Value → Prop) : Prop :=
  ∀ p ∈ pieces, ∀ tag, label p = some tag →
    ∃ value, value ∈ possible ∧ identity value = tag ∧ taken p value

/-- The first label binds every following piece, provided it persists
and the origin relation and identity are truthful on this read. -/
public theorem together {first : Piece} {rest : List Piece} {tag : Label}
    {label : Piece → Option Label} {possible : Set Value}
    {identity : Value → Label} {taken : Piece → Value → Prop}
    (faithful : Faithful (first :: rest) label possible identity taken)
    (separate : Set.InjOn identity possible)
    (initial : label first = some tag)
    (kept : ∀ p ∈ rest, label p = some tag) :
    ∃ value, value ∈ possible ∧ identity value = tag ∧ ∀ p ∈ first :: rest, taken p value := by
  obtain ⟨v, member, same, start⟩ := faithful first (by simp) _ initial
  refine ⟨v, member, same, fun p h => ?_⟩
  rcases List.mem_cons.mp h with rfl | later
  · exact start
  exact separate (faithful p h _ (kept p later)).choose_spec.1 member ((faithful p h _ (kept p later)).choose_spec.2.1.trans same.symm) ▸ (faithful p h _ (kept p later)).choose_spec.2.2

/-- Two different origins can each truthfully supply their piece and
advertise the same label when that label fails to distinguish them. -/
public theorem shared_label :
    Faithful [false, true] (fun _ => some ()) Set.univ (fun _ : Bool => ()) Eq ∧
      ¬ ∃ value, ∀ p ∈ [false, true], p = value := by
  refine ⟨fun p _ _ _ => ⟨p, Set.mem_univ _, rfl, rfl⟩, ?_⟩
  rintro ⟨value, same⟩
  exact Bool.false_ne_true ((same false (by simp)).trans (same true (by simp)).symm)

end Hydra.Evaluator.ReportRanges.Origin

namespace Hydra.Evaluator.ReportRanges

open Journal (Page ReadResult Terminal)
open Hydra.AuthorityPromotion (State)
open Hydra.Protocol.EvaluationPages (Accepts Cursor)
open Hydra.Protocol.RangeSession
open Hydra.WP Std.WP

/-- Provider obligation for one position. Each fragment at its advertised
offset must be a slice of the same retained report. -/
@[expose] public def Supplies (r : Request) (source report : ByteArray) (f : Fragment) : Prop :=
  f.echo = r.authority → f.chunk.attempt = r.attempt → f.chunk.ordinal = r.ordinal →
    f.chunk.header.source = source ∧ f.chunk.header.size = report.size ∧
      f.chunk.bytes = report.extract f.chunk.offset (f.chunk.offset + r.limit)

variable {r : Request} {fs : List Fragment} {s : Session r} {source report : ByteArray}
  {page : Page ByteArray ByteArray ByteArray}

private theorem reserve (n : Nat) (b : ByteArray) : ByteArray.emptyWithCapacity n ++ b = b := by
  change ByteArray.empty ++ b = b; simp

private def Header.bound (r : Request) (source report : ByteArray) (h : Header) : Prop :=
  h.source = source ∧ h.size = report.size ∧
    ∀ marker, h.terminal = some marker → r.ordinal < marker.reportCount

private theorem accept_spec {next : Session r} {f : Fragment}
    (accepted : s.accept f = some next) :
    s.valid f = true ∧
    next.header = some (s.header.getD ⟨f.chunk.header.source, f.chunk.header.size, f.chunk.terminal⟩) ∧
    next.bytes = s.bytes ++ f.chunk.bytes ∧
    next.observedSeal = (s.observedSeal <|> f.chunk.terminal) := by
  unfold Session.accept at accepted; split at accepted
  · cases accepted; refine ⟨‹_›, rfl, ?_, rfl⟩; dsimp only; split <;> simp [reserve]
  · contradiction

private theorem finish_spec (done : s.finish = some page) :
    ∃ h, s.header = some h ∧ (s.bytes.size == h.size) = true ∧
      page = ⟨r.attempt, h.source, r.ordinal, #[⟨r.ordinal, s.bytes⟩], h.terminal⟩ := by
  unfold Session.finish at done; split at done
  · contradiction
  · rename_i h hdr; split at done
    · cases done; exact ⟨h, hdr, ‹_›, rfl⟩
    · contradiction

/-- A successful step checks the requested position and advances the byte
cursor by the entire bounded slice, including a possible empty report. -/
public theorem Session.checked {next : Session r} {f : Fragment}
    (accepted : s.accept f = some next) :
    f.echo = r.authority ∧ f.chunk.attempt = r.attempt ∧ f.chunk.ordinal = r.ordinal ∧
    f.chunk.offset = s.bytes.size ∧ 0 < r.limit ∧
    next.bytes.size = min (s.bytes.size + r.limit) f.chunk.header.size := by
  obtain ⟨valid, _, bytesEq, _⟩ := accept_spec accepted; simp [Session.valid, and_assoc] at valid
  exact ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1, valid.2.2.2.2.1, by simp [bytesEq, ByteArray.size_append]; omega⟩

/-- A transition accepts one fragment at the request fixed for this pull.
A rejected fragment has no successor. -/
@[expose] public def reducer (r : Request) : Cslib.LTS (Session r) Fragment where
  Tr prior f next := prior.accept f = some next

/-- The reader keeps its newest fragment first. The reducer consumes the
same observations in chronological order. -/
public theorem trace_iff_mtr :
    Trace r fs s ↔ (reducer r).MTr (Session.start r) fs.reverse s := by
  induction fs generalizing s with
  | nil => rw [List.reverse_nil, Cslib.LTS.MTr.nil_iff]; exact ⟨fun h => by cases h; rfl, fun h => h ▸ .start⟩
  | cons f fs ih =>
    rw [List.reverse_cons, Cslib.LTS.MTr.append_iff]; simp only [Cslib.LTS.MTr.singleton_iff, ← ih]
    exact ⟨fun h => by cases h with | step p a => exact ⟨_, p, a⟩, fun ⟨_, p, a⟩ => .step p a⟩

/-- Every accepted fragment addresses the requested position. This
discharges the identity premises in the provider obligation. -/
public theorem Trace.position (trace : Trace r fs s) {f : Fragment} (mem : f ∈ fs) :
    f.echo = r.authority ∧ f.chunk.attempt = r.attempt ∧ f.chunk.ordinal = r.ordinal := by
  obtain ⟨_, _, split⟩ := List.append_of_mem (List.mem_reverse.mpr mem)
  obtain ⟨_, _, rest⟩ := (split ▸ trace_iff_mtr.mp trace).split
  obtain ⟨_, accepted, _⟩ := Cslib.LTS.MTr.cons_iff.mp rest
  exact ⟨(Session.checked accepted).1, (Session.checked accepted).2.1, (Session.checked accepted).2.2.1⟩

/-- The first accepted fragment starts at byte zero. Its header survives
every subsequent accepted transition. -/
public theorem Trace.first_header {later : List Fragment} {first : Fragment}
    (trace : Trace r (later ++ [first]) s) :
    first.chunk.offset = 0 ∧
      s.header = some ⟨first.chunk.header.source, first.chunk.header.size, first.chunk.terminal⟩ := by
  have run := trace_iff_mtr.mp trace
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at run
  obtain ⟨next, accepted, rest⟩ := Cslib.LTS.MTr.cons_iff.mp run
  refine ⟨(Session.checked accepted).2.2.2.1, Cslib.LTS.mtrInv_of_trInv (p := fun t => t.header = _)
    (fun _ _ _ step known => (accept_spec step).2.1.trans (by rw [known]; rfl)) _ _ _ rest (accept_spec accepted).2.1⟩

/-- Independently of byte provenance, a completed pull returns the input
binding and seal from offset zero. Later markers cannot promote an open
page to a sealed one. -/
public theorem Trace.first_snapshot {later : List Fragment} {first : Fragment}
    (trace : Trace r (later ++ [first]) s) (done : s.finish = some page) :
    page.source = first.chunk.header.source ∧ page.terminal = first.chunk.terminal := by
  obtain ⟨h, hdr, _, rfl⟩ := finish_spec done
  rw [trace.first_header.2] at hdr; cases hdr; exact ⟨rfl, rfl⟩

private theorem invariant (trace : Trace r fs s)
    (provider : ∀ f ∈ fs, Supplies r source report f) :
    s.bytes = report.extract 0 s.bytes.size ∧
      ∀ h, s.header = some h → h.bound r source report := by
  induction trace with
  | start => simp [Session.start]
  | @step prior next f fs _ accepted ih =>
    obtain ⟨part, header⟩ := ih fun g mem => provider g (by simp [mem])
    obtain ⟨valid, hdrEq, bytesEq, _⟩ := accept_spec accepted; simp [Session.valid, and_assoc] at valid
    obtain ⟨echo, attempt, ordinal, offset, _, _, len, markerBound, _⟩ := valid
    obtain ⟨src, size, slice⟩ := provider f (by simp) echo attempt ordinal
    refine ⟨?_, fun h hh => ?_⟩
    · rw [bytesEq]; simp only [ByteArray.size_append]; rw [offset] at slice len; rw [size] at len
      rw [Journal.append_report_chunk_preserves_prefix _ _ _ _ _ part slice, len]
      simp [ByteArray.ext_iff]; rw [Array.extract_eq_extract_right]
      change min (_ - _) (report.size - _) = min (_ - _) (report.size - _); omega
    · rw [hdrEq, Option.some.injEq] at hh; subst h
      cases old : prior.header with | some oldHeader => exact header oldHeader old | none => exact ⟨src, size, fun m seen => by simpa [show f.chunk.terminal = some m from seen] using markerBound⟩

/-- An accepted prefix consists of exactly the bytes through its current offset. -/
public theorem Trace.prefix (trace : Trace r fs s)
    (provider : ∀ f ∈ fs, Supplies r source report f) :
    s.bytes = report.extract 0 s.bytes.size :=
  (invariant trace provider).1

/-- A successful pull returns the requested ordinal exactly once and the
full retained bytes, with any seal bounding that ordinal. -/
public theorem Trace.exact_page (trace : Trace r fs s)
    (provider : ∀ f ∈ fs, Supplies r source report f) (done : s.finish = some page) :
    ∃ terminal, page = ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, report⟩], terminal⟩ ∧
      ∀ marker, terminal = some marker → r.ordinal < marker.reportCount := by
  obtain ⟨part, headers⟩ := invariant trace provider; obtain ⟨h, hdr, complete, rfl⟩ := finish_spec done
  obtain ⟨src, size, markerBound⟩ := headers h hdr
  exact ⟨h.terminal, by simp [src, Journal.retained_report_of_complete_prefix _ _ part ((eq_of_beq complete).trans size)], markerBound⟩

/-- The page discharges the limit-one consumer contract at the expected
source and ordinal. A previously retained seal must still allow the ordinal
and agree with any newly reported marker. -/
public theorem Trace.accepts (trace : Trace r fs s)
    (provider : ∀ f ∈ fs, Supplies r source report f) (done : s.finish = some page)
    (prior : Option (Terminal ByteArray))
    (unread : ∀ m, prior = some m → r.ordinal < m.reportCount)
    (agrees : ∀ m n, prior = some m → page.terminal = some n → n = m) :
    let cursor : Cursor ByteArray ByteArray := ⟨r.attempt, source, r.ordinal, prior⟩
    Accepts cursor 1 page ∧ (cursor.advance page).ordinal = r.ordinal + 1 := by
  obtain ⟨terminal, rfl, count⟩ := trace.exact_page provider done
  exact ⟨⟨rfl, rfl, rfl, by simp, fun _ => by simp, agrees, fun m known => by cases prior with | none => exact count m known | some => exact unread m known, fun _ => by simp⟩, rfl⟩

private def position : Request := ⟨none, ⟨1, 1⟩, 0, 1⟩
private def fragment (i : Nat) (x : UInt8) : Fragment := ⟨none, ⟨position.attempt, 0, i, ⟨2, .empty⟩, none, ⟨#[x]⟩⟩⟩
private def stage (bytes : ByteArray) : Session position := ⟨some ⟨.empty, 2, none⟩, bytes, none⟩

/-- If successive calls can use different histories at one position, each
slice can be genuine while their concatenation belongs to neither report. -/
public theorem splice_counterexample :
    ∃ (r : Request) (first last : Fragment) (s : Session r) (source a b mixed : ByteArray),
      Trace r [last, first] s ∧
      Supplies r source a first ∧ Supplies r source b last ∧
      s.finish = some ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, mixed⟩], none⟩ ∧
      mixed ≠ a ∧ mixed ≠ b := by
  refine ⟨position, fragment 0 0, fragment 1 1, stage ⟨#[0, 1]⟩, .empty, ⟨#[0, 0]⟩, ⟨#[1, 1]⟩, ⟨#[0, 1]⟩,
    .step (.step .start (next := stage ⟨#[0]⟩) (by simp [Session.accept, Session.valid, Session.start, Header.agrees, fragment, position, stage, reserve]; decide))
      (by simp [Session.accept, Session.valid, Header.agrees, fragment, position, stage]; decide),
    fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩, rfl, by decide, by decide⟩

/-- All seals in one pull agree, including seals seen only after an
initially open range. An unmarked range cannot erase a prior marker. -/
public theorem Trace.observed_seal (trace : Trace r fs s) {f : Fragment}
    (mem : f ∈ fs) (seen : f.chunk.terminal = some marker) :
    s.observedSeal = some marker := by

  induction trace with
  | start => contradiction
  | @step prior next g fs _ accepted ih =>
    obtain ⟨valid, _, _, sealEq⟩ := accept_spec accepted; rw [sealEq]
    rcases List.mem_cons.mp mem with rfl | prev
    · cases old : prior.observedSeal with
      | none => simp [seen]
      | some m =>
        obtain ⟨c1, o1⟩ := marker; obtain ⟨c2, o2⟩ := m
        have eq : ((c1 == c2) && (o1 == o2)) = true := by simpa [Session.valid, old, seen] using (Bool.and_eq_true_iff.mp valid).2
        simp at eq; simp [eq]
    · simp [ih prev]

private theorem consistent (trace : Trace r fs s) :
    match s.header with
    | none => fs = []
    | some header => ∀ m, header.terminal = some m →
        s.observedSeal = some m ∧ ∀ f ∈ fs, f.chunk.terminal = some m := by
  induction trace with
  | start => rfl
  | @step prior next f fs previous accepted ih =>
    obtain ⟨valid, hdrEq, _, sealEq⟩ := accept_spec accepted; rw [hdrEq, sealEq]
    cases old : prior.header with
    | none => rw [old] at ih; change fs = [] at ih; subst fs; cases previous; simp [Session.start]
    | some header =>
      rw [old] at ih; simp only [Option.getD_some]
      intro m known; obtain ⟨kept, all⟩ := ih m known
      refine ⟨by simp [kept], fun g mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | prev
      · cases h : g.chunk.terminal with
        | none => simp [Session.valid, old, Header.agrees, known, h] at valid
        | some t => simp [Session.valid, kept, h] at valid; exact congrArg some valid.2
      · exact all g prev

/-- If the page is sealed, every accepted fragment carried that same
count and outcome, independently of any assumptions about storage. -/
public theorem Trace.returned_seal (trace : Trace r fs s) (done : s.finish = some page)
    {marker : Terminal ByteArray} (returned : page.terminal = some marker) :
    ∀ f ∈ fs, f.chunk.terminal = some marker := by
  have h := consistent trace
  obtain ⟨hdr, eq, _, rfl⟩ := finish_spec done
  rw [eq] at h; exact (h marker returned).2

/-- The reducer stores fragments newest first. Expose actual echoed
authorities and chunks in the order in which the reader saw them. -/
@[expose] public def replies (fs : List Fragment) : List Reply :=
  fs.reverse.map fun f => (f.echo, f.chunk)

/-- Every accepted range has one exact call at the byte count actually
accumulated from earlier replies. This also covers an empty report. -/
public theorem Trace.ranges (trace : Trace r fs s) :
    Rounds r.authority r.attempt r.ordinal r.limit (replies fs) ∧
    payload (replies fs) = s.bytes := by
  induction trace with
  | start => exact ⟨by simp [Rounds, replies], rfl⟩
  | @step prior next f fs _ accepted ih =>
    obtain ⟨rounds, bytes⟩ := ih
    obtain ⟨echo, attempt, ordinal, offset, positive, _⟩ := Session.checked accepted
    obtain ⟨valid, _, bytesEq, _⟩ := accept_spec accepted
    rw [show replies (f :: fs) = replies fs ++ [(f.echo, f.chunk)] by simp [replies]]
    simp [Session.valid, and_assoc] at valid
    obtain ⟨_, _, _, _, _, within, len, _⟩ := valid
    exact ⟨Rounds.push rounds ⟨echo, attempt, ordinal, bytes ▸ offset, positive, (bytes ▸ offset) ▸ within,
      by rw [bytes, ← offset]; exact len⟩, by simp [payload, List.foldl_append] at bytes ⊢; simp [bytes, bytesEq]⟩

/-- A chronological projection of a completed pull. Only the first
reply supplies page metadata. Later ranges can see a different seal
when the first reply was open. The projection alone does not
enforce the stopping rule of the actual calls. -/
@[expose] public def Projected (r : Request) (fs : List Fragment)
    (page : Page ByteArray ByteArray ByteArray) : Prop :=
  Rounds r.authority r.attempt r.ordinal r.limit (replies fs) ∧
  ∃ first later, replies fs = first :: later ∧
    page = ⟨r.attempt, first.2.header.source, r.ordinal,
      #[⟨r.ordinal, payload (replies fs)⟩], first.2.terminal⟩

/-- The completed reducer exposes exactly the bytes delivered, in
order. No storage hypothesis is needed for this projection. -/
public theorem Trace.projected (trace : Trace r fs s) (done : s.finish = some page) :
    Projected r fs page := by
  obtain ⟨rounds, bytes⟩ := trace.ranges; refine ⟨rounds, ?_⟩
  cases fs using List.reverseRecOn with
  | nil => cases trace; contradiction
  | append_singleton later first =>
    obtain ⟨source, terminal⟩ := trace.first_snapshot done; obtain ⟨_, _, _, rfl⟩ := finish_spec done
    exact ⟨(first.echo, first.chunk), replies later, by simp [replies], by rw [bytes, ← source, ← terminal]⟩

/-- Even complete, correctly positioned exchanges can splice equal-sized
reports into a payload matching neither. Each range has a valid source
of bytes when considered separately. -/
public theorem projected_splice :
    ∃ (r : Request) (first last : Fragment) (s : Session r) (source a b mixed : ByteArray),
      Trace r [last, first] s ∧
      s.finish = some ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, mixed⟩], none⟩ ∧
      Projected r [last, first] ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, mixed⟩], none⟩ ∧
      Supplies r source a first ∧ Supplies r source b last ∧
      a.size = b.size ∧ mixed ≠ a ∧ mixed ≠ b := by
  obtain ⟨r, first, last, s, source, a, b, mixed, trace, h₁, h₂, done, ha, hb⟩ := splice_counterexample
  refine ⟨r, first, last, s, source, a, b, mixed, trace, done, trace.projected done, h₁, h₂, ?_, ha, hb⟩
  obtain ⟨e₁, t₁, o₁⟩ := trace.position (f := first) (by simp); obtain ⟨e₂, t₂, o₂⟩ := trace.position (f := last) (by simp)
  rw [← (h₁ e₁ t₁ o₁).2.1, ← (h₂ e₂ t₂ o₂).2.1]
  cases trace with | step prior second => cases prior with | step base initial =>
    cases base; have ⟨_, hdr, _, _⟩ := accept_spec initial; have ⟨valid, _⟩ := accept_spec second
    simp [Session.valid, Session.start, hdr, Header.agrees] at valid; grind

private theorem sizes (trace : Trace r fs s) :
    (fs = [] ∧ s = Session.start r) ∨
    ∃ h, s.header = some h ∧ ∀ before response after, replies fs = before ++ response :: after →
      response.2.header.size = h.size ∧ (before ≠ [] → response.2.offset < response.2.header.size) := by
  induction trace with
  | start => exact .inl ⟨rfl, rfl⟩
  | @step prior next f fs _ accepted ih =>
    right; obtain ⟨valid, hdrEq, _, _⟩ := accept_spec accepted; refine ⟨_, hdrEq, fun before response after eq => ?_⟩
    have app : replies fs ++ [(f.echo, f.chunk)] = before ++ response :: after := by simpa [replies] using eq
    cases after using List.reverseRecOn with
    | nil =>
      obtain ⟨rfl, pair⟩ := List.append_inj' app rfl; cases pair
      rcases ih with ⟨rfl, rfl⟩ | ⟨h, hdr, _⟩
      · simp [Session.start, replies]
      · simp [Session.valid, hdr, Header.agrees, and_assoc] at valid; simp [hdr]; grind
    | append_singleton later last =>
      rw [← List.cons_append, ← List.append_assoc] at app; have cut := List.append_inj_left' app rfl
      rcases ih with ⟨rfl, rfl⟩ | ⟨h, hdr, old⟩
      · simp [replies] at cut
      · simpa [hdr] using old _ _ _ cut

/-- Completion of the reducer forces a common total, even when the
first response covers zero bytes. -/
public theorem Trace.complete (trace : Trace r fs s) (done : s.finish = some page) :
    Complete (replies fs) := by
  obtain ⟨_, first, later, split, _⟩ := trace.projected done
  refine ⟨by simp [split], ?_⟩
  rcases sizes trace with ⟨rfl, _⟩ | ⟨h, hdr, old⟩
  · simp [replies] at split
  obtain ⟨h', hdr', full, _⟩ := finish_spec done
  rw [hdr] at hdr'; cases hdr'; rwa [trace.ranges.2, eq_of_beq full]

/-- One byte of a two-byte report can satisfy both local projections
and run the projected network to termination. The reader still needs
a second call. -/
public theorem premature :
    ∃ (r : Request) (f : Fragment) (s : Session r) (p : Page ByteArray ByteArray ByteArray),
      Trace r [f] s ∧ s.finish = none ∧
      Projected r [f] p ∧ PageExchange ⟨r.attempt, p.source, r.ordinal, none⟩ p ∧
      Exchanges (messages r.authority r.attempt r.ordinal r.limit (replies [f]))
        (labels r.authority r.attempt r.ordinal r.limit (replies [f])) ∧
      ¬ Complete (replies [f]) := by
  let q : Request := ⟨some "A", ⟨2, 3⟩, 7, 1⟩
  let x : Fragment := ⟨q.authority, ⟨q.attempt, 7, 0, ⟨2, .empty⟩, none, ⟨#[1]⟩⟩⟩
  let partialPage : Page ByteArray ByteArray ByteArray := ⟨q.attempt, .empty, 7, #[⟨7, ⟨#[1]⟩⟩], none⟩
  let t : Session q := ⟨some ⟨.empty, 2, none⟩, ⟨#[1]⟩, none⟩
  have one : Trace q [x] t := .step .start (by simp [Session.accept, Session.start, Session.valid, q, x, t]; constructor <;> rfl)
  refine ⟨q, x, t, partialPage, one, rfl, ⟨one.ranges.1, _, [], rfl, rfl⟩,
    page_exchange ⟨rfl, rfl, rfl, by decide, fun ⟨i, hi⟩ => by cases i with | zero => rfl | succ => simp [partialPage] at hi,
      by simp, by simp [partialPage, Cursor.advance], by simp [partialPage]⟩,
    exchanges _ _ _ _ _, fun full => by have wrong : 2 = 1 := (full.size [] (x.echo, x.chunk) [] rfl).1; contradiction⟩

variable {ε : Type}

/-- The opaque state token threaded by Lean's IO action. -/
public abbrev World := Hydra.WP.World

/-- A successful IO transition with the indicated input and output tokens. -/
@[expose] public def Returns {α : Type} (action : IO α) (before : World) (value : α) (after : World) : Prop :=
  action before = .ok value after

/-- Successful decoded calls, most recent first. Each read starts in the
preceding call's output state and uses that prefix's exact next offset. -/
public inductive Calls (r : Request) (read : Nat → IO (Except ε Fragment)) (initial : World) :
    List Fragment → Session r → World → Prop where
  /-- The empty prefix has performed no reads. -/
  | start : Calls r read initial [] (.start r) initial
  /-- The loop read another range because the preceding prefix was incomplete. -/
  | step {prior next : Session r} {f : Fragment} {fs : List Fragment} {before after : World}
      (previous : Calls r read initial fs prior before) (more : prior.finish = none)
      (returned : Returns (read prior.bytes.size) before (.ok f) after)
      (accepted : prior.accept f = some next) :
      Calls r read initial (f :: fs) next after

variable {read : Nat → IO (Except ε Fragment)} {initial after : World}

/-- Forget the IO tokens while retaining exactly the decoded fragments. -/
public theorem Calls.trace {fs s} (calls : Calls r read initial fs s after) : Trace r fs s := by
  induction calls with
  | start => exact .start
  | step _ _ _ accepted ih => exact .step ih accepted

public theorem returns_bind {α β : Type} {action : IO α} {rest : α → IO β} {w w' : World} {value : β}
    (ok : Returns (action >>= rest) w value w') :
    ∃ a v, Returns action w a v ∧ Returns (rest a) v value w' := EIO.bind_ok ok

public theorem returns_pure {α : Type} {w w' : World} {value x : α}
    (ok : Returns (pure x) w value w') : x = value ∧ w = w' := EIO.pure_ok ok

public theorem returns_throw {α : Type} {e : IO.Error} {w w' : World} {value : α}
    (err : Returns (throw e) w value w') : False := EIO.throw_ok_absurd err

public theorem returns_ofExcept {ε α : Type} [ToString ε] {x : Except ε α} {w w' : World}
    {value : α} (ok : Returns (IO.ofExcept x) w value w') : x = .ok value ∧ w = w' := IO.ofExcept_ok ok

variable {invalid : String → ε} {fuel : Nat} {echo : Option String}
  {result : ReadResult ByteArray ByteArray ByteArray}

/-- Effect signature for bounded range reads at a byte offset. -/
public inductive ReadOp (ε : Type) : Type → Type where
  /-- Read one fragment starting at the given byte offset. -/
  | read (offset : Nat) : ReadOp ε (Except ε Fragment)

/-- Interpret `ReadOp` using a concrete range-read callback in any monad `m`. -/
@[expose] public def ReadOp.interp {m : Type → Type _} (read : Nat → m (Except ε Fragment)) :
    {ι : Type} → ReadOp ε ι → m ι
  | _, .read offset => read offset

/-- Free-monad syntax tree of the bounded reconstruction loop. -/
@[expose] public def loopFree (r : Request) (invalid : String → ε) (fuel : Nat) (s : Session r) :
    Cslib.FreeM (ReadOp ε) (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray)) :=
  loopM r (fun offset => Cslib.FreeM.lift (ReadOp.read offset)) invalid fuel s

/-- Free-monad syntax tree of a bounded pull from byte zero. -/
@[expose] public def pullFree (r : Request) (fuel : Nat) (invalid : String → ε) :
    Cslib.FreeM (ReadOp ε) (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray)) :=
  pullM r fuel (fun offset => Cslib.FreeM.lift (ReadOp.read offset)) invalid

/-- Any monad homomorphism commutes with `loopM`. -/
public theorem map_loopM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (r : Request) (read : Nat → m (Except ε Fragment)) (invalid : String → ε)
    (fuel : Nat) (s : Session r) :
    f (loopM r read invalid fuel s) = loopM r (fun off => f (read off)) invalid fuel s := by
  induction fuel generalizing s with
  | zero => exact hf.map_pure _
  | succ n ih =>
    simp only [loopM, hf.map_bind]; congr 1; funext reply
    cases reply with
    | error => exact hf.map_pure _
    | ok => dsimp only; split <;> [exact hf.map_pure _; split <;> [exact hf.map_pure _; exact ih _]]

/-- Any monad homomorphism commutes with `pullM`. -/
public theorem map_pullM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (r : Request) (fuel : Nat) (read : Nat → m (Except ε Fragment)) (invalid : String → ε) :
    f (pullM r fuel read invalid) = pullM r fuel (fun off => f (read off)) invalid :=
  map_loopM f hf r read invalid fuel (.start r)

/-- Interpreting `loopFree` into any lawful monad `m` agrees with `loopM`. -/
public theorem liftM_loopFree {m : Type → Type _} [Monad m] [LawfulMonad m]
    (r : Request) (read : Nat → m (Except ε Fragment)) (invalid : String → ε)
    (fuel : Nat) (s : Session r) :
    (loopFree r invalid fuel s).liftM (ReadOp.interp read) = loopM r read invalid fuel s := by
  unfold loopFree
  refine (map_loopM (fun {α} x => x.liftM (ReadOp.interp read)) (Cslib.FreeM.isMonadHom_liftM (ReadOp.interp read))
    r (fun offset => Cslib.FreeM.lift (ReadOp.read offset)) invalid fuel s).trans ?_
  congr 1; funext off; exact Cslib.FreeM.liftM_lift (m := m) (ReadOp.interp read) (ReadOp.read off)

/-- Interpreting `pullFree` into any lawful monad `m` agrees with `pullM`. -/
public theorem liftM_pullFree {m : Type → Type _} [Monad m] [LawfulMonad m]
    (r : Request) (fuel : Nat) (read : Nat → m (Except ε Fragment)) (invalid : String → ε) :
    (pullFree r fuel invalid).liftM (ReadOp.interp read) = pullM r fuel read invalid :=
  liftM_loopFree r read invalid fuel (.start r)

/-- Universal property of `pullFree`: any interpreter extending `ReadOp.interp read`
evaluates `pullFree` to `pullM`. -/
public theorem pullFree_unique {m : Type → Type _} [Monad m] [LawfulMonad m]
    (r : Request) (fuel : Nat) (read : Nat → m (Except ε Fragment)) (invalid : String → ε)
    {interp : Cslib.FreeM (ReadOp ε)
      (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray)) →
      m (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray))}
    (h : Cslib.FreeM.Interprets (ReadOp.interp read) interp) :
    interp (pullFree r fuel invalid) = pullM r fuel read invalid := by
  rw [h.eq]; exact liftM_pullFree r fuel read invalid

/-- Relational semantics of a `FreeM (ReadOp ε)` tree in `IO`, expressed as a
`Cslib.FreeM.foldFreeM` algebra over world tokens. -/
@[expose] public def ReturnsFold {α : Type} (read : Nat → IO (Except ε Fragment))
    (prog : Cslib.FreeM (ReadOp ε) α) (before : World) (value : α) (after : World) : Prop :=
  Cslib.FreeM.foldFreeM (β := World → α → World → Prop) (fun a w value w' => a = value ∧ w = w')
    (fun op k w value w' => match op with | .read off => ∃ reply u, Returns (read off) w reply u ∧ k reply u value w')
    prog before value after

/-- Executing a `FreeM (ReadOp ε)` tree in `IO` via `ReadOp.interp read` returns
`value` at `after` from `before` iff `ReturnsFold read prog before value after` holds. -/
public theorem returns_liftM_iff {α : Type} (read : Nat → IO (Except ε Fragment))
    (prog : Cslib.FreeM (ReadOp ε) α) (before : World) (value : α) (after : World) :
      Returns (prog.liftM (ReadOp.interp read)) before value after ↔
        ReturnsFold read prog before value after := by
  induction prog generalizing before with
  | pure a => simp [Cslib.FreeM.liftM_pure, ReturnsFold, Returns, EIO.pure_ok_iff]
  | lift_bind op cont ih => cases op with | read off =>
    rw [Cslib.FreeM.bind_eq_bind, Cslib.FreeM.liftM_lift_bind]
    simp only [ReadOp.interp, ReturnsFold, Cslib.FreeM.foldFreeM_lift_bind']
    exact ⟨fun h => let ⟨r, u, hr, hrest⟩ := EIO.bind_ok h; ⟨r, u, hr, (ih r u).mp hrest⟩,
      fun ⟨r, u, hr, hrest⟩ => (EIO.bind_of_ok _ hr).trans ((ih r u).mpr hrest)⟩

private theorem loop_mapError_fold {δ : Type} (tag : Nat → ε → δ) (failure : String → δ) {s : Session r} {before : World}
    (ok : ReturnsFold read (loopFree r invalid fuel s) before (.ok (echo, result)) after) :
    ReturnsFold (fun off => do return (← read off).mapError (tag off)) (loopFree r failure fuel s) before (.ok (echo, result)) after := by
  induction fuel generalizing before s with
  | zero => simp [loopFree, loopM, ReturnsFold] at ok
  | succ n ih =>
    simp only [loopFree, loopM, ReturnsFold, Cslib.FreeM.foldFreeM_lift_bind'] at ok ⊢
    obtain ⟨reply, w, returned, rest⟩ := ok
    cases reply with | error => simp at rest | ok f =>
      refine ⟨.ok f, w, by unfold Returns; rw [EIO.bind_of_ok _ returned]; exact EIO.pure_eq _ _, ?_⟩
      dsimp only at rest ⊢; split at rest
      · simp at rest
      · split at rest <;> [simpa only [Cslib.FreeM.foldFreeM_pure, Except.ok.injEq] using rest; exact ih rest]

/-- Relabelling failures by their byte position preserves a successful
pull and both its IO endpoints. -/
public theorem pull_mapError {δ : Type} (tag : Nat → ε → δ) (failure : String → δ)
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    Returns (pullM r fuel (fun off => do return (← read off).mapError (tag off))
      failure) initial (.ok (echo, result)) after := by
  rw [← liftM_pullFree, returns_liftM_iff] at ok ⊢; exact loop_mapError_fold tag failure ok

private theorem loop_trace_fold {fs s before} (prior : Calls r read initial fs s before) (more : s.finish = none)
    (ok : ReturnsFold read (loopFree r invalid fuel s) before (.ok (echo, result)) after) :
    ∃ gs t page, Calls r read initial gs t after ∧ t.finish = some page ∧ result = .page page ∧ echo = r.authority ∧ gs.length ≤ fs.length + fuel := by
  induction fuel generalizing fs s before with
  | zero => simp [loopFree, loopM, ReturnsFold] at ok
  | succ n ih =>
    simp only [loopFree, loopM, ReturnsFold, Cslib.FreeM.foldFreeM_lift_bind'] at ok
    obtain ⟨reply, w, returned, rest⟩ := ok
    cases reply with | error => simp at rest | ok f =>
      dsimp only at rest; split at rest
      · simp at rest
      · rename_i next accepted; have calls := Calls.step prior more returned accepted; split at rest
        · rename_i page done; simp only [Cslib.FreeM.foldFreeM_pure, Except.ok.injEq, Prod.mk.injEq] at rest
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := rest; have ⟨valid, _⟩ := accept_spec accepted; simp [Session.valid] at valid
          exact ⟨_, _, page, calls, done, rfl, by grind, by simp⟩
        · obtain ⟨gs, t, page, c, done, value, bound, len⟩ := ih calls (by assumption) rest
          exact ⟨gs, t, page, c, done, value, bound, by simp at len; omega⟩

/-- Every successful pull used a finite chain of actual decoded reads. The
final accepted session supplies the returned page and the requested echo.
Claims about retained bytes require the additional store hypothesis. -/
public theorem pull_trace
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    ∃ fs s page, Calls r read initial fs s after ∧ Trace r fs s ∧ s.finish = some page ∧
      result = .page page ∧ echo = r.authority ∧ fs.length ≤ fuel := by
  rw [← liftM_pullFree, returns_liftM_iff] at ok
  obtain ⟨fs, s, page, c, done, value, bound, len⟩ := loop_trace_fold .start rfl ok
  exact ⟨fs, s, page, c, c.trace, done, value, bound, by simpa using len⟩

/-- The actual bounded loop has the projected session, with precisely
the fragments read by the connected IO calls. -/
public theorem pull_session
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    echo = r.authority ∧ ∃ fs s page, Calls r read initial fs s after ∧
      s.finish = some page ∧ result = .page page ∧ fs.length ≤ fuel ∧ Projected r fs page := by
  obtain ⟨fs, s, page, calls, trace, done, eq, bound, size⟩ := pull_trace ok
  exact ⟨bound, fs, s, page, calls, done, eq, size, trace.projected done⟩

private theorem map_pullBlobM_go {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f) {Ext α : Type} (r : Request) (exhausted : ε) (invalid : String → ε)
    (read : Nat → Ext → m (Except ε (Fragment × Ext))) (finish : Ext → Session r → Fragment → Except ε (Option α)) (fuel : Nat) (state : Session r × Ext) :
    f (pullBlobM.go r exhausted invalid read finish fuel state) = pullBlobM.go r exhausted invalid (fun off ext => f (read off ext)) finish fuel state := by
  induction fuel generalizing state with
  | zero => exact hf.map_pure _
  | succ k ih =>
    rcases state with ⟨s, ext⟩; simp only [pullBlobM.go.eq_2, hf.map_bind]; congr 1; funext reply
    cases reply with
    | error => exact hf.map_pure _
    | ok => dsimp only; split <;> [exact hf.map_pure _; split <;> [exact hf.map_pure _; exact hf.map_pure _; exact ih _]]

/-- Any monad homomorphism commutes with `pullBlobM`. -/
public theorem map_pullBlobM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    {Ext α : Type} (r : Request) (fuel : Nat) (initialExt : Ext) (exhausted : ε)
    (invalid : String → ε) (read : Nat → Ext → m (Except ε (Fragment × Ext)))
    (finish : Ext → Session r → Fragment → Except ε (Option α)) :
    f (pullBlobM r fuel initialExt exhausted invalid read finish) =
      pullBlobM r fuel initialExt exhausted invalid (fun off ext => f (read off ext)) finish :=
  map_pullBlobM_go f hf r exhausted invalid read finish fuel (.start r, initialExt)

/-- Successful stateful range calls, most recent first. Each read starts in the
preceding call's output token and external state, at that prefix's byte offset. -/
public inductive BlobCalls {Ext : Type} (r : Request)
    (read : Nat → Ext → IO (Except ε (Fragment × Ext)))
    (initialExt : Ext) (initial : World) :
    List Fragment → Session r → Ext → World → Prop where
  /-- The empty prefix has performed no reads. -/
  | start : BlobCalls r read initialExt initial [] (.start r) initialExt initial
  /-- The loop read another range and advanced both the session and external state. -/
  | step {prior next : Session r} {f : Fragment} {fs : List Fragment}
      {prevExt nextExt : Ext} {before after : World}
      (previous : BlobCalls r read initialExt initial fs prior prevExt before)
      (returned : Returns (read prior.bytes.size prevExt) before (.ok (f, nextExt)) after)
      (accepted : prior.accept f = some next) :
      BlobCalls r read initialExt initial (f :: fs) next nextExt after

/-- Forget the IO tokens and external state while retaining the accepted trace. -/
public theorem BlobCalls.trace {Ext : Type} {r : Request}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))}
    {initialExt ext : Ext} {initial after : World} {fs : List Fragment} {s : Session r}
    (calls : BlobCalls r read initialExt initial fs s ext after) : Trace r fs s := by
  induction calls with
  | start => exact .start
  | step _ _ accepted ih => exact .step ih accepted

/-- Evidence that every step in a `BlobCalls` chain continued (`finish` returned `.ok none`). -/
public inductive BlobContinuing {Ext α : Type} {r : Request}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))}
    {initialExt : Ext} {initial : World}
    (finish : Ext → Session r → Fragment → Except ε (Option α)) :
    {fs : List Fragment} → {s : Session r} → {ext : Ext} → {after : World} →
    BlobCalls r read initialExt initial fs s ext after → Prop where
  /-- An empty prefix has no intermediate stopping checks. -/
  | start : BlobContinuing finish .start
  /-- The step continued because earlier steps continued and `finish` returned `.ok none`. -/
  | step {prior next : Session r} {f : Fragment} {fs : List Fragment}
      {prevExt nextExt : Ext} {before after : World}
      {previous : BlobCalls r read initialExt initial fs prior prevExt before}
      {returned : Returns (read prior.bytes.size prevExt) before (.ok (f, nextExt)) after}
      {accepted : prior.accept f = some next}
      (prevCont : BlobContinuing finish previous)
      (cont : finish nextExt next f = .ok none) :
      BlobContinuing finish (.step previous returned accepted)

private theorem pullBlobM_go_trace {Ext α : Type} {r : Request} {exhausted : ε} {invalid : String → ε}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))} {finish : Ext → Session r → Fragment → Except ε (Option α)}
    {initialExt ext : Ext} {initial before after : World} {fs : List Fragment} {s : Session r} {fuel : Nat} {value : α}
    (prior : BlobCalls r read initialExt initial fs s ext before)
    (ok : Returns (pullBlobM.go r exhausted invalid read finish fuel (s, ext)) before (.ok value) after) :
    ∃ gs t lastExt, BlobCalls r read initialExt initial gs t lastExt after ∧ Trace r gs t ∧
      (∃ rest head, gs = head :: rest ∧ finish lastExt t head = .ok (some value)) ∧ gs.length ≤ fs.length + fuel := by
  induction fuel generalizing fs s ext before with
  | zero => rw [pullBlobM.go.eq_1] at ok; cases (EIO.pure_ok ok).1
  | succ n ih =>
    rw [pullBlobM.go.eq_2] at ok; obtain ⟨reply, w, hread, hrest⟩ := EIO.bind_ok ok
    cases reply with | error => cases (EIO.pure_ok hrest).1 | ok pair => ?_
    rcases pair with ⟨f, nextExt⟩; dsimp only at hrest
    cases hacc : s.accept f with | none => simp only [hacc, EIO.pure_ok_iff] at hrest; cases hrest.1 | some next =>
      have calls := BlobCalls.step prior hread hacc; simp only [hacc] at hrest
      cases hfin : finish nextExt next f with | error => simp only [hfin, EIO.pure_ok_iff] at hrest; cases hrest.1 | ok res =>
        simp only [hfin] at hrest; cases res with
        | some val => obtain ⟨eq, rfl⟩ := EIO.pure_ok hrest; cases eq; exact ⟨_, _, _, calls, calls.trace, ⟨fs, f, rfl, hfin⟩, by simp⟩
        | none => obtain ⟨gs, t, lastExt, gc, gtrace, fin, len⟩ := ih calls hrest; exact ⟨_, _, _, gc, gtrace, fin, by simp at len; omega⟩

/-- Every successful stateful blob pull used a finite chain of decoded reads
ending at a fragment where `finish` yielded the returned value. -/
public theorem pullBlobM_trace {Ext α : Type}
    {r : Request} {fuel : Nat} {initialExt : Ext} {exhausted : ε} {invalid : String → ε}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))}
    {finish : Ext → Session r → Fragment → Except ε (Option α)}
    {before after : World} {value : α}
    (ok : Returns (pullBlobM r fuel initialExt exhausted invalid read finish)
      before (.ok value) after) :
    ∃ fs s ext, BlobCalls r read initialExt before fs s ext after ∧ Trace r fs s ∧
      (∃ rest head, fs = head :: rest ∧ finish ext s head = .ok (some value)) ∧
      fs.length ≤ fuel := by
  obtain ⟨fs, s, ext, calls, trace, fin, len⟩ := pullBlobM_go_trace .start ok
  exact ⟨fs, s, ext, calls, trace, fin, by simpa using len⟩

private theorem BlobCalls.prefix_go {Ext α : Type} {r : Request} {exhausted : ε} {invalid : String → ε}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))} {finish : Ext → Session r → Fragment → Except ε (Option α)}
    {initialExt ext : Ext} {before mid after : World} {fs : List Fragment} {s : Session r}
    {calls : BlobCalls r read initialExt before fs s ext mid} (cont : BlobContinuing finish calls) {rem : Nat} {result : Except ε α}
    (rest : Returns (pullBlobM.go r exhausted invalid read finish rem (s, ext)) mid result after) :
    Returns (pullBlobM.go r exhausted invalid read finish (fs.length + rem) (.start r, initialExt)) before result after := by
  induction cont generalizing rem with
  | start => simpa using rest
  | @step prior next f fs prevExt nextExt w0 w1 previous returned accepted _ stepCont ih =>
    have stepRun : Returns (pullBlobM.go r exhausted invalid read finish (rem + 1) (prior, prevExt)) w0 result after := by
      unfold Returns; rw [pullBlobM.go.eq_2, EIO.bind_of_ok _ returned]; dsimp only; rw [accepted]; dsimp only; rw [stepCont]; exact rest
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih stepRun

/-- A failing read after a continuing `BlobCalls` prefix propagates its error
as the outcome of `pullBlobM` whenever fuel remains. -/
public theorem pullBlobM_error_step {Ext α : Type}
    {r : Request} {fuel : Nat} {initialExt ext : Ext} {exhausted : ε} {invalid : String → ε}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))}
    {finish : Ext → Session r → Fragment → Except ε (Option α)}
    {before mid after : World} {fs : List Fragment} {s : Session r} {err : ε}
    (calls : BlobCalls r read initialExt before fs s ext mid)
    (cont : BlobContinuing finish calls)
    (within : fs.length < fuel)
    (failed : Returns (read s.bytes.size ext) mid (.error err) after) :
    Returns (pullBlobM r fuel initialExt exhausted invalid read finish) before (.error err) after := by
  have tail : Returns (pullBlobM.go r exhausted invalid read finish (fuel - fs.length) (s, ext)) mid (.error err) after := by
    rw [show fuel - fs.length = (fuel - fs.length - 1) + 1 by omega, pullBlobM.go.eq_2]; exact (EIO.bind_of_ok _ failed).trans (EIO.pure_eq _ _)
  have full := BlobCalls.prefix_go cont tail; rwa [show fs.length + (fuel - fs.length) = fuel by omega] at full

namespace BlobRange

/-- Elements of `xs` whose byte interval `[offsetOf x, offsetOf x + (bytesOf x).size)` covers `i`. -/
@[expose] public def covering {α : Type} (offsetOf : α → Nat) (bytesOf : α → ByteArray)
    (i : Nat) (xs : List α) : List α :=
  xs.filter fun x => decide (offsetOf x ≤ i ∧ i < offsetOf x + (bytesOf x).size)

/-- Sequential byte concatenation where each piece starts at the preceding
prefix's byte length. -/
public inductive RangeSequence {α : Type} (offsetOf : α → Nat) (bytesOf : α → ByteArray) :
    ByteArray → List α → ByteArray → Prop where
  /-- An empty list leaves the byte prefix unchanged. -/
  | nil {bytes : ByteArray} : RangeSequence offsetOf bytesOf bytes [] bytes
  /-- A chunk starting at the current prefix length extends the prefix. -/
  | cons {x : α} {xs : List α} {prior total : ByteArray}
      (atOffset : offsetOf x = prior.size)
      (rest : RangeSequence offsetOf bytesOf (prior ++ bytesOf x) xs total) :
      RangeSequence offsetOf bytesOf prior (x :: xs) total

/-- A `RangeSequence` never shrinks the byte prefix. -/
public theorem RangeSequence.lower {α : Type} {offsetOf : α → Nat} {bytesOf : α → ByteArray}
    {prior total : ByteArray} {xs : List α}
    (seq : RangeSequence offsetOf bytesOf prior xs total) : prior.size ≤ total.size := by
  induction seq with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => simp only [ByteArray.size_append] at ih; omega

/-- Bytes already present in the initial prefix are preserved across the sequence. -/
public theorem RangeSequence.stable {α : Type} {offsetOf : α → Nat} {bytesOf : α → ByteArray}
    {prior total : ByteArray} {xs : List α}
    (seq : RangeSequence offsetOf bytesOf prior xs total) {i : Nat} (hi : i < prior.size) :
    total[i]? = prior[i]? := by
  induction seq with
  | nil => rfl
  | @cons x _ prior total _ _ ih =>
    have hlt : i < (prior ++ bytesOf x).size := by simp [ByteArray.size_append]; omega
    rw [ih hlt, getElem?_pos (prior ++ bytesOf x) i hlt, getElem?_pos prior i hi, ByteArray.getElem_append_left hi]

/-- Appending a chunk at the end of a `RangeSequence` extends it. -/
public theorem RangeSequence.snoc {α : Type} {offsetOf : α → Nat} {bytesOf : α → ByteArray}
    {prior mid : ByteArray} {xs : List α} {x : α}
    (seq : RangeSequence offsetOf bytesOf prior xs mid) (atOffset : offsetOf x = mid.size) :
    RangeSequence offsetOf bytesOf prior (xs ++ [x]) (mid ++ bytesOf x) := by
  induction seq with
  | nil => exact .cons atOffset .nil
  | cons h _ ih => exact .cons h (ih atOffset)

private theorem RangeSequence.covering_lt {α : Type} {offsetOf : α → Nat} {bytesOf : α → ByteArray}
    {prior total : ByteArray} {xs : List α} (seq : RangeSequence offsetOf bytesOf prior xs total) {i : Nat} (hi : i < prior.size) :
    covering offsetOf bytesOf i xs = [] := by
  induction seq with
  | nil => rfl
  | @cons x xs prior total atOffset rest ih =>
    have hlt : i < (prior ++ bytesOf x).size := by simp [ByteArray.size_append]; omega
    have htail := ih hlt; simp only [covering, List.filter_cons, atOffset] at htail ⊢
    rw [htail]; split <;> [exfalso; rfl]; simp only [decide_eq_true_eq] at *; omega

/-- Every byte added by a `RangeSequence` is covered by a unique chunk in `xs`
whose slice supplies that byte. -/
public theorem RangeSequence.byte {α : Type} {offsetOf : α → Nat} {bytesOf : α → ByteArray}
    {prior total : ByteArray} {xs : List α}
    (seq : RangeSequence offsetOf bytesOf prior xs total) {i : Nat}
    (lo : prior.size ≤ i) (hi : i < total.size) :
    ∃ x ∈ xs, covering offsetOf bytesOf i xs = [x] ∧
      offsetOf x ≤ i ∧ i < offsetOf x + (bytesOf x).size ∧
      total[i]? = (bytesOf x)[i - offsetOf x]? := by
  induction seq with
  | nil => omega
  | @cons x xs prior total atOffset rest ih =>
    by_cases hlt : i < (prior ++ bytesOf x).size
    · have hlt' : i < prior.size + (bytesOf x).size := by simpa [ByteArray.size_append] using hlt
      have hcov : covering offsetOf bytesOf i (x :: xs) = [x] := by
        have htail := rest.covering_lt hlt; simp only [covering, List.filter_cons, atOffset] at htail ⊢
        rw [htail]; split <;> [rfl; exfalso]; simp only [decide_eq_true_eq] at *; omega
      refine ⟨x, by simp, hcov, by omega, by omega, ?_⟩
      rw [rest.stable hlt, getElem?_pos (prior ++ bytesOf x) i hlt, getElem?_pos (bytesOf x) (i - offsetOf x) (by omega), ByteArray.getElem_append_right lo]
      simp [atOffset]
    · obtain ⟨y, mem, hcov, hlo, hhi, eq⟩ := ih (Nat.le_of_not_lt hlt) hi
      have hlt' : ¬ (i < offsetOf x + (bytesOf x).size) := by simp [ByteArray.size_append] at hlt; omega
      exact ⟨y, by simp [mem], by simpa [covering, hlt'] using hcov, hlo, hhi, eq⟩

end BlobRange

/-- An accepted reducer trace forms a `RangeSequence` in chronological order. -/
public theorem Trace.rangeSequence {r : Request} {fs : List Fragment} {s : Session r}
    (trace : Trace r fs s) :
    BlobRange.RangeSequence (·.chunk.offset) (·.chunk.bytes) .empty fs.reverse s.bytes := by
  induction trace with
  | start => exact .nil
  | @step prior next f fs _ accepted ih =>
    rw [List.reverse_cons]; obtain ⟨valid, _, bytesEq, _⟩ := accept_spec accepted
    simp only [Session.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
    exact bytesEq ▸ ih.snoc valid.1.1.1.1.1.1.2

/-- Every assembled byte in an accepted trace is uniquely covered by one fragment
in chronological order. -/
public theorem Trace.byte_coverage {r : Request} {fs : List Fragment} {s : Session r}
    (trace : Trace r fs s) {i : Nat} (hi : i < s.bytes.size) :
    ∃ f ∈ fs, BlobRange.covering (·.chunk.offset) (·.chunk.bytes) i fs.reverse = [f] ∧
      f.chunk.offset ≤ i ∧ i < f.chunk.offset + f.chunk.bytes.size ∧
      s.bytes[i]? = f.chunk.bytes[i - f.chunk.offset]? := by
  obtain ⟨f, mem, cov, hlo, hhi, eq⟩ := trace.rangeSequence.byte (Nat.zero_le i) hi
  exact ⟨f, List.mem_reverse.mp mem, cov, hlo, hhi, eq⟩

namespace History

open Journal (BlobChunks ReportChunk ReportHeader)
open Remote.PageHistory (Snapshot Applied)

/-- Successful payload projection at one journal snapshot. Framing,
metadata budgets and failures remain with the provider. -/
@[expose] public def readChunk (r : Request) (source : ByteArray) (rows : List ByteArray)
    (terminal : Option (Terminal ByteArray)) (offset : Nat) :
    Option (ReportChunk ByteArray ByteArray) := do
  let report ← rows[r.ordinal]?
  if offset ≤ report.size then
    some ⟨r.attempt, r.ordinal, offset, ⟨report.size, source⟩, terminal,
      report.extract offset (offset + r.limit)⟩
  else none

/-- The chunk has a reference explanation at some applied snapshot of
the requested attempt. Different ranges may have different witnesses,
epochs and terminal observations. This existential evidence does not
identify the actual serving route or authenticate its authority echo. -/
@[expose] public def Served (start : State ByteArray) (r : Request) (f : Fragment) : Prop :=
  ∃ finish epoch source rows terminal offset,
    Relation.ReflTransGen State.Step start finish ∧
    finish.CanServe epoch (source :: rows) ∧
    readChunk r source rows terminal offset = some f.chunk

variable {start : State ByteArray} {source report : ByteArray}
  {rows : List ByteArray}

private theorem protected_row {start : State ByteArray} {r : Request} {source report : ByteArray}
    {rows : List ByteArray} (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report) {finish epoch actual reports}
    (steps : Relation.ReflTransGen State.Step start finish)
    (applied : finish.CanServe epoch (actual :: reports)) :
    actual = source ∧ rows <+: reports ∧ reports[r.ordinal]? = some report := by
  obtain ⟨extra, eq⟩ := covered.trans (State.served_prefix_of_steps steps applied)
  rw [List.cons_append] at eq; obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  exact ⟨rfl, List.prefix_append _ _, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).choose, stored]⟩

/-- Protection through this ordinal suffices to discharge the common
source and payload obligation for any later successful range. -/
public theorem served_supplies (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report) {f : Fragment} (served : Served start r f) :
    Supplies r source report f := by
  obtain ⟨_, _, _, _, _, _, steps, applied, read⟩ := served
  obtain ⟨rfl, _, retained⟩ := protected_row covered stored steps applied
  unfold readChunk at read; rw [retained] at read; simp at read
  intro _ _ _; rw [← read.2]; exact ⟨rfl, rfl, rfl⟩

/-- A completed pull, including one across promotion or a change from
open to sealed, returns the exact protected report. Only the marker's
ordinal bound is claimed here. -/
public theorem protected_page (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report)
    {fs : List Fragment} {s : Session r} {page : Page ByteArray ByteArray ByteArray}
    (trace : Trace r fs s) (served : ∀ f ∈ fs, Served start r f) (done : s.finish = some page) :
    ∃ terminal, page = ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, report⟩], terminal⟩ ∧
      ∀ marker, terminal = some marker → r.ordinal < marker.reportCount :=
  trace.exact_page (fun f mem => served_supplies covered stored (served f mem)) done

/-- This range agrees with the supplied sealed snapshot at its advertised
offset. The snapshot's complete report list determines the count. The
provider must independently justify that this list and outcome are the
actual seal of the requested attempt. Compatibility alone is insufficient. -/
@[expose] public def SealedRange (start : State ByteArray) (r : Request)
    (source : ByteArray) (rows : List ByteArray) (outcome : ByteArray) (f : Fragment) : Prop :=
  ∃ finish epoch, Relation.ReflTransGen State.Step start finish ∧
    finish.CanServe epoch (source :: rows) ∧
    readChunk r source rows (some ⟨rows.length, outcome⟩) f.chunk.offset = some f.chunk

/-- A single sealed range anywhere in a completed pull suffices for
agreement with that snapshot if the page returns a marker. A page that
started open can still be unmarked. In either case it satisfies the page
contract for a cursor already carrying the independently known seal. -/
public theorem sealed_page {start : State ByteArray} {r : Request} {fs : List Fragment}
    {s : Session r} {page : Page ByteArray ByteArray ByteArray}
    {source report finalSource outcome : ByteArray}
    {rows finalRows : List ByteArray} {witness : Fragment}
    (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report)
    (trace : Trace r fs s) (done : s.finish = some page)
    (seen : witness ∈ fs)
    (trusted : SealedRange start r finalSource finalRows outcome witness)
    (others : ∀ f ∈ fs, f ≠ witness → Served start r f) :
    let final : Terminal ByteArray := ⟨finalRows.length, outcome⟩
    finalSource = source ∧ rows <+: finalRows ∧ finalRows[r.ordinal]? = some report ∧
    page.reports = #[⟨r.ordinal, report⟩] ∧
    (∀ m, page.terminal = some m → m = final) ∧
    Accepts ⟨r.attempt, source, r.ordinal, some final⟩ 1 page := by
  classical
  obtain ⟨finish, epoch, steps, applied, read⟩ := trusted
  have served : ∀ f ∈ fs, Served start r f := fun f mem =>
    if same : f = witness then same ▸ ⟨finish, epoch, finalSource, finalRows, _, _, steps, applied, read⟩ else others f mem same
  obtain ⟨rfl, prefixRows, retained⟩ := protected_row covered stored steps applied
  have agree : ∀ m, page.terminal = some m → m = (⟨finalRows.length, outcome⟩ : Terminal ByteArray) := fun m returned => by
    have h := trace.returned_seal done returned witness seen
    simp [readChunk, retained] at read; rw [← read.2] at h; simpa using (Option.some.inj h).symm
  have supplies := fun f mem => served_supplies covered stored (served f mem)
  refine ⟨rfl, prefixRows, retained, (trace.exact_page supplies done).choose_spec.1 ▸ rfl, agree,
    (trace.accepts supplies done (some ⟨finalRows.length, outcome⟩)
      (fun _ h => Option.some.inj h ▸ (List.getElem?_eq_some_iff.mp retained).choose)
      (fun _ m h ret => Option.some.inj h ▸ agree m ret)).1⟩

/-- Without seal evidence a single protected two-report journal admits
a completed pull claiming any positive count and any outcome, even a
count of one that would hide the second retained report. -/
public theorem unjustified_seal :
    ∃ (start : State ByteArray) (request : Request),
      start.protectedLog = [.empty, .empty, .empty] ∧ request.ordinal = 0 ∧
      ∀ (n : Nat) (outcome : ByteArray), ∃ (f : Fragment) (session : Session request),
        Served start request f ∧ Trace request [f] session ∧
        session.finish = some ⟨request.attempt, .empty, 0, #[⟨0, .empty⟩], some ⟨n + 1, outcome⟩⟩ := by
  let log : List ByteArray := [.empty, .empty, .empty]
  let state : State ByteArray := ⟨⟨1, log⟩, log, List.prefix_rfl⟩
  let request : Request := ⟨some "journal", ⟨1, 1⟩, 0, 1⟩
  refine ⟨state, request, rfl, rfl, fun n outcome => ?_⟩
  let marker : Option (Terminal ByteArray) := some ⟨n + 1, outcome⟩
  let f : Fragment := ⟨request.authority, ⟨request.attempt, 0, 0, ⟨0, .empty⟩, marker, .empty⟩⟩
  refine ⟨f, ⟨some ⟨.empty, 0, marker⟩, .empty, marker⟩,
    ⟨state, 1, .empty, [.empty, .empty], marker, 0, .refl, ⟨rfl, List.prefix_rfl, List.prefix_rfl⟩, rfl⟩,
    .step .start (by simp [Session.start, Session.accept, Session.valid, request, f, marker, ByteArray.emptyWithCapacity]; rfl), rfl⟩

/-- Transport premise for this position. The client and journal have
separate IO states. Each decoded success has a matching handler return
at the same offset and bound. This does not prove physical call identity
or ordering on the server. -/
@[expose] public def Delivered (r : Request) (read : Nat → IO (Except ε Fragment))
    (handler : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray)) (metadata : Nat) : Prop :=
  ∀ offset before f after, Returns (read offset) before (.ok f) after →
    ∃ u v, Returns (handler r.attempt r.ordinal offset r.limit metadata) u (.chunk f.chunk) v

/-- Each successful handler call reads a single applied snapshot. The
predicate `journal` specifies authentic snapshots of this attempt,
including outcomes. Distinct calls can observe distinct prefixes. -/
@[expose] public def Reads (r : Request)
    (handler : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray)) (metadata : Nat)
    (start : State ByteArray) (journal : Snapshot → Prop) : Prop :=
  ∀ offset u chunk v, Returns (handler r.attempt r.ordinal offset r.limit metadata) u (.chunk chunk) v →
    ∃ snap, journal snap ∧ Applied start snap ∧
      readChunk r snap.source snap.rows snap.terminal offset = some chunk

/-- A page reader and a successful range exchange agree at this exact
position. The relay requires an unmarked page, even if later fragments
were served after close. Attribution of the handler and its snapshots
is explicit. -/
@[expose] public def OpenRelay (start : State ByteArray) (journal : Snapshot → Prop)
    (authority : Option String) (raw : Journal.Reader ByteArray ByteArray ByteArray)
    (attempt : Journal.Attempt) (ordinal : Nat) (s t : World) : Prop :=
  ∃ (ε : Type) (r : Request) (read : Nat → IO (Except ε Fragment)),
    ∃ handler metadata fuel invalid initial after echo page,
    r.authority = authority ∧ r.attempt = attempt ∧ r.ordinal = ordinal ∧
    Delivered r read handler metadata ∧ Reads r handler metadata start journal ∧
    Returns (pullM r fuel read invalid) initial (.ok (echo, .page page)) after ∧
    raw.readPage attempt ordinal 1 s = .ok (.page page) t ∧ page.terminal = none

variable {read : Nat → IO (Except ε Fragment)}
  {handler : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray)} {metadata : Nat}
  {journal : Snapshot → Prop}

private theorem calls_delivered (wire : Delivered r read handler metadata)
    (calls : Calls r read initial fs s after) :
    ∀ f ∈ fs, ∃ u v, Returns (handler r.attempt r.ordinal f.chunk.offset r.limit metadata) u (.chunk f.chunk) v := by
  induction calls with
  | start => simp
  | @step prior next f fs before after _ _ returned accepted ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | prev
    · rw [(Session.checked accepted).2.2.2.1]; exact wire _ _ _ _ returned
    · exact ih _ prev

/-- Every accepted fragment has an explanation at its actual offset
using one common snapshot for that call's metadata and bytes. -/
public theorem observed_ranges (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (calls : Calls r read initial fs s after) :
    ∀ f ∈ fs, ∃ snap, journal snap ∧ Applied start snap ∧
      readChunk r snap.source snap.rows snap.terminal f.chunk.offset = some f.chunk :=
  fun f mem => let ⟨_, _, served⟩ := calls_delivered wire calls f mem; store _ _ _ _ served

/-- When a completed page carries a seal, every observed range has a
sealed snapshot witness with that count and outcome. The snapshots need
not share unprotected bytes beyond the ordinal of interest. -/
public theorem observed_seal (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (calls : Calls r read initial fs s after) {page : Journal.Page ByteArray ByteArray ByteArray}
    (done : s.finish = some page) {marker : Terminal ByteArray} (seen : page.terminal = some marker) :
    ∀ f ∈ fs, ∃ snap, journal snap ∧ Applied start snap ∧ snap.terminal = some marker ∧
      SealedRange start r snap.source snap.rows marker.outcome f := by
  intro f mem
  obtain ⟨snap, authentic, applied, chunk⟩ := observed_ranges wire store calls f mem
  have sealAt := calls.trace.returned_seal done seen f mem
  have eq : snap.terminal = some marker := by simp [readChunk] at chunk; grind
  obtain ⟨finish, epoch, steps, serve⟩ := applied
  obtain ⟨outcome, present, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨snap, authentic, ⟨finish, epoch, steps, serve⟩, eq, finish, epoch, steps, serve,
    by simpa [Snapshot.terminal, present] using chunk⟩

/-- The decoded pull returns the protected report at the original position
and the terminal observation from the snapshot serving byte zero. An open
first read stays unmarked, even when a later range observes a seal. -/
public theorem protected_pull (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report) (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    echo = r.authority ∧ ∃ snap, journal snap ∧ Applied start snap ∧
      snap.source = source ∧ rows <+: snap.rows ∧ snap.rows[r.ordinal]? = some report ∧
      result = .page ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, report⟩], snap.terminal⟩ := by
  obtain ⟨fs, s, page, calls, trace, done, value, bound, _⟩ := pull_trace ok
  have observed := observed_ranges wire store calls
  obtain ⟨marker, eq, _⟩ := protected_page covered stored trace
    (fun f mem => let ⟨_, _, ⟨finish, epoch, steps, applied⟩, chunk⟩ := observed f mem; ⟨finish, epoch, _, _, _, _, steps, applied, chunk⟩) done
  obtain ⟨later, f, rfl⟩ : ∃ later f, fs = later ++ [f] := by
    cases fs using List.reverseRecOn with | nil => cases trace; contradiction | append_singleton later f => exact ⟨later, f, rfl⟩
  obtain ⟨zero, header⟩ := trace.first_header
  obtain ⟨snap, authentic, ⟨finish, epoch, steps, snapshot⟩, chunk⟩ := observed f (by simp)
  obtain ⟨sourceEq, prefixRows, retained⟩ := protected_row covered stored steps snapshot
  have same : marker = snap.terminal := by
    obtain ⟨_, hdr, _, eqPage⟩ := finish_spec done; rw [eq] at eqPage; cases eqPage
    rw [header, Option.some.injEq] at hdr; simp [readChunk, retained, zero] at chunk; grind
  exact ⟨bound, snap, authentic, ⟨finish, epoch, steps, snapshot⟩, sourceEq,
    prefixRows, retained, by rw [value, eq, same]⟩

/-- With delivery and applied storage evidence, the same exchanges
implement the one-ordinal page of the first snapshot for a consumer
without a prior terminal marker. -/
public theorem protected_session
    (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report)
    (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    let cursor : Cursor ByteArray ByteArray := ⟨r.attempt, source, r.ordinal, none⟩
    echo = r.authority ∧ ∃ fs s page snap,
      Calls r read initial fs s after ∧ result = .page page ∧ Projected r fs page ∧
      journal snap ∧ Applied start snap ∧ snap.source = source ∧
      snap.rows[r.ordinal]? = some report ∧
      page = ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, report⟩], snap.terminal⟩ ∧
      Accepts cursor 1 page ∧ (cursor.advance page).ordinal = r.ordinal + 1 ∧
      PageExchange cursor page := by
  obtain ⟨echoEq, fs, s, page, calls, done, rfl, _, projected⟩ := pull_session ok
  obtain ⟨_, snap, auth, applied, src, _, retained, eq⟩ := protected_pull covered stored wire store ok
  obtain ⟨valid, next⟩ := calls.trace.accepts (fun f mem =>
    let ⟨_, _, ⟨finish, epoch, steps, served⟩, chunk⟩ := observed_ranges wire store calls f mem
    served_supplies covered stored ⟨finish, epoch, _, _, _, _, steps, served, chunk⟩) done none (by simp) (by simp)
  exact ⟨echoEq, fs, s, page, snap, calls, rfl, projected, auth, applied, src, retained,
    Journal.ReadResult.page.inj eq, valid, next, page_exchange valid⟩

/-- The handler can supply this very chunk at the requested position.
The authority echo is checked separately by the caller. Handler state
tokens are local to each witness, with no server chronology asserted. -/
@[expose] public def Answered
    (handler : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray))
    (metadata : Nat) (q : Call) (x : Reply) : Prop :=
  ∃ u v, Returns (handler q.attempt q.ordinal q.offset q.limit metadata) u (.chunk x.2) v

/-- Delivery connects each decoded occurrence to a possible server
reply at its own offset. The reader supplies the stopping condition. -/
public theorem conversation (wire : Delivered r read handler metadata)
    (calls : Calls r read initial fs s after) {page : Journal.Page ByteArray ByteArray ByteArray}
    (done : s.finish = some page) :
    Conversation (Answered handler metadata) r.authority r.attempt r.ordinal r.limit (replies fs) := by
  refine ⟨calls.trace.ranges.1, calls.trace.complete done, fun x mem => ?_⟩
  obtain ⟨f, present, rfl⟩ := List.mem_map.mp mem
  exact calls_delivered wire calls f (List.mem_reverse.mp present)

/-- A successful bounded pull with delivery evidence supplies one
nonempty global conversation, its projected network, and the page
returned by the connected reader calls. Byte provenance and seal
authenticity still require journal evidence. -/
public theorem pull_conversation (wire : Delivered r read handler metadata)
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    echo = r.authority ∧ ∃ fs s page,
      Calls r read initial fs s after ∧ s.finish = some page ∧ result = .page page ∧
      fs.length ≤ fuel ∧ Projected r fs page ∧
      Conversation (Answered handler metadata) r.authority r.attempt r.ordinal r.limit (replies fs) ∧
      Exchanges (messages r.authority r.attempt r.ordinal r.limit (replies fs))
        (labels r.authority r.attempt r.ordinal r.limit (replies fs)) := by
  obtain ⟨bound, fs, s, page, calls, done, eq, size, projected⟩ := pull_session ok
  exact ⟨bound, fs, s, page, calls, done, eq, size, projected,
    conversation wire calls done, exchanges _ _ _ _ _⟩

section Poll
set_option experimental.vcgen true

variable {reader : Journal.Reader ByteArray ByteArray ByteArray}
  {cursor : Remote.Cursor ByteArray ByteArray ByteArray} {limit : Nat}
  {before : World} {marker : Option (Terminal ByteArray)}

private theorem single (active : cursor.outcome = none)
    (read : reader.readPage cursor.attempt cursor.next limit before = .ok (.page ⟨cursor.attempt, cursor.source, cursor.next, #[⟨cursor.next, report⟩], marker⟩) after)
    (pos : 0 < limit) (agree : ∀ m n, cursor.terminal = some m → marker = some n → n = m)
    (bound : ∀ m, cursor.terminal.or marker = some m → cursor.next < m.reportCount) :
    ∃ progress, Remote.poll reader cursor limit before = .ok (.ok progress) after := by
  let raw : Journal.Page ByteArray ByteArray ByteArray := ⟨cursor.attempt, cursor.source, cursor.next, #[⟨cursor.next, report⟩], marker⟩
  have valid : Remote.validatePage cursor.attempt cursor.source cursor.next cursor.terminal raw limit = .ok (cursor.terminal.or marker) := by
    cases old : cursor.terminal <;> cases new : marker <;>
      simp [old, new, raw, Remote.validatePage, Nat.ne_of_gt pos, Nat.not_lt.mpr pos, bind, Except.bind, pure, Except.pure, ← Array.forIn_toList] at agree bound ⊢
    all_goals first | exact bound | (rw [agree]; simp; exact bound)
  have fresh : Remote.pollFresh reader cursor.attempt cursor.source cursor.next cursor.terminal limit before = .ok (.ok {raw with terminal := cursor.terminal.or marker}) after := by
    unfold Remote.pollFresh; simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos), Bool.false_eq_true, ↓reduceIte]
    rw [EIO.bind_of_ok _ read]; apply Triple.ok_of; vcgen; all_goals try grind
    dsimp only [raw] at valid; rw [valid]
    cases cursor.terminal.or marker <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure]
  unfold Remote.poll; simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos), active, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ fresh]; exact ⟨_, Triple.ok_of (by vcgen)⟩

/-- The byte-zero snapshot fits the open consumer. Byte limits and report
limits are independent. The first marker retained by the consumer wins. -/
@[expose] public def Compatible (cursor : Remote.Cursor ByteArray ByteArray ByteArray)
    (limit : Nat) (r : Request) (snap : Snapshot) : Prop :=
  0 < limit ∧ r.attempt = cursor.attempt ∧ snap.source = cursor.source ∧ r.ordinal = cursor.next ∧
  (∀ m n, cursor.terminal = some m → snap.terminal = some n → n = m) ∧
  ∀ m, cursor.terminal.or snap.terminal = some m → cursor.next < m.reportCount

private theorem extend (stored : rows[cursor.next]? = some report) :
    (cursor.received.push report).toList <+: rows ↔ cursor.received.toList <+: rows := by
  rw [Array.toList_push]; refine ⟨(List.prefix_append _ _).trans, ?_⟩; rintro ⟨tail, rfl⟩
  rw [List.getElem?_append_right (by simp [Remote.Cursor.next])] at stored
  cases tail with | nil => simp at stored | cons head rest => simp [Remote.Cursor.next] at stored; exact ⟨rest, by simp [stored]⟩

/-- Link a protected reconstruction to the actual page result supplied to
an open poll. This assumes value agreement, independently of the transport
steps that chose range fallback. The poll accepts exactly the compatible
snapshot and appends one whole report, even at byte length zero. -/
public theorem protected_poll
    (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report)
    (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (pulled : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after)
    {before done : World}
    (linked : reader.readPage cursor.attempt cursor.next limit before = .ok result done)
    (active : cursor.outcome = none) :
    echo = r.authority ∧ ∃ snap, journal snap ∧ Applied start snap ∧ snap.source = source ∧ rows <+: snap.rows ∧
      snap.rows[r.ordinal]? = some report ∧
      result = .page ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, report⟩], snap.terminal⟩ ∧
      ((∃ p, Remote.poll reader cursor limit before = .ok (.ok p) done) ↔
        Compatible cursor limit r snap) ∧
      ∀ p, Remote.poll reader cursor limit before = .ok (.ok p) done →
        p.reports = #[⟨r.ordinal, report⟩] ∧
        p.cursor.received = cursor.received.push report ∧ p.cursor.next = cursor.next + 1 ∧
        p.cursor.terminal = cursor.terminal.or snap.terminal ∧
        (p.cursor.received.toList <+: rows ↔ cursor.received.toList <+: rows) := by
  obtain ⟨identity, snap, auth, applied, binding, prefixRows, retained, rfl⟩ :=
    protected_pull covered stored wire store pulled
  refine ⟨identity, snap, auth, applied, binding, prefixRows, retained, rfl, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, run⟩; obtain ⟨pos, raw, got, accepts, _⟩ := Remote.Poll.observed active run
    rw [linked] at got; cases got
    exact ⟨pos, accepts.sameAttempt, binding.trans accepts.sameSource, accepts.sameStart, accepts.sameTerminal, accepts.withinTerminal⟩
  · rintro ⟨pos, att, src, ordinal, agree, bound⟩; rw [att, ← binding, src, ordinal] at linked; exact single active linked pos agree bound
  · intro p run; obtain ⟨_, raw, got, accepted, fresh, appended, advanced⟩ := Remote.Poll.observed active run
    rw [linked] at got; cases got
    have pushed : p.cursor.received = cursor.received.push report := by simpa using appended
    have same : r.ordinal = cursor.next := accepted.sameStart
    exact ⟨fresh, pushed, congrArg Hydra.Protocol.EvaluationPages.Cursor.ordinal advanced,
      congrArg Hydra.Protocol.EvaluationPages.Cursor.terminal advanced, by rw [pushed]; exact extend (by rwa [← same])⟩

end Poll

end History

end Hydra.Evaluator.ReportRanges

namespace Hydra.Evaluator.IetsJournal

open Journal
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- A complete singleton page decodes only after its entire original
line has been assembled. Check any marker independently at byte zero. -/
public theorem poll_line {attempt : Attempt} {source : ByteArray} {ordinal limit : Nat}
    {raw : Reader ByteArray ByteArray ByteArray} {line : String} {report : Iets.Report}
    {snap : Remote.PageHistory.Snapshot} {s t : World}
    (read : raw.readPage attempt ordinal limit s =
      .ok (.page ⟨attempt, source, ordinal, #[⟨ordinal, line.toUTF8⟩], snap.terminal⟩) t)
    (valid : 0 < limit) (inside : ordinal < snap.rows.length)
    (parsed : Iets.parseLine line = .ok report)
    (marker : ∀ bytes, snap.outcome = some bytes → ∃ observed,
      decodeObservedTerminal attempt source bytes = .ok observed ∧
      observed.outcome.validReportCount snap.rows.length = true) :
    let logical := snap.outcome.bind fun bytes =>
      (decodeObservedTerminal attempt source bytes).toOption.map fun observed =>
        (⟨snap.rows.length, observed.outcome⟩ : Terminal TerminalOutcome)
    Remote.pollFresh (reader raw) attempt source ordinal none limit s =
      .ok (.ok ⟨attempt, source, ordinal, #[⟨ordinal, (report, line)⟩], logical⟩) t := by
  intro logical
  have event : (reader raw).readPage attempt ordinal limit s =
      .ok (.page ⟨attempt, source, ordinal, #[⟨ordinal, (report, line)⟩], logical⟩) t := by
    have decoded : decodeReport line.toUTF8 = .ok (report, line) := by
      simp [decodeReport, String.fromUTF8?, String.toUTF8_eq_toByteArray, line.isValidUTF8, String.fromUTF8_eq_ofByteArray, parsed]
    have single {α β : Type} (f : α → IO β) (a : α) : Array.mapM f #[a] = (do return #[← f a]) := by simp [Array.mapM, Array.mapM.map]
    unfold reader readWith payloadDecoder Remote.PayloadDecoder.reader; dsimp only; rw [EIO.bind_of_ok _ read]; dsimp only
    have harr : (Array.mapM (fun entry : ReportAt ByteArray => do
        let r ← IO.ofExcept ((decodeReport entry.report).mapError fun error => s!"cannot read Iets report at ordinal {entry.ordinal}: {error}")
        pure ({ ordinal := entry.ordinal, report := r } : ReportAt (Iets.Report × String)))
        #[⟨ordinal, line.toUTF8⟩] : IO _) t = .ok #[⟨ordinal, (report, line)⟩] t := by
      rw [single]; apply Triple.ok_of; vcgen; all_goals simp_all [Except.mapError]
    rw [EIO.bind_of_ok _ harr]; dsimp only [Remote.PageHistory.Snapshot.terminal, logical]
    cases h : snap.outcome with
    | none => rw [Option.map_none, Option.mapM, EIO.bind_of_ok _ (EIO.pure_eq (none : Option (Terminal TerminalOutcome)) t)]; exact EIO.pure_eq _ _
    | some bytes =>
      obtain ⟨observed, ok, count⟩ := marker _ h; simp only [Option.map_some, Option.mapM, ← LawfulMonad.bind_pure_comp]
      apply Triple.ok_of; vcgen; all_goals try grind
      all_goals simp_all [Except.toOption, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.mapError]
  unfold Remote.pollFresh; simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt valid), Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ event]
  have bound : ∀ m, logical = some m → ordinal < m.reportCount := by
    simp only [logical, Option.bind_eq_some_iff, Option.map_eq_some_iff]; rintro m ⟨_, _, _, _, rfl⟩; exact inside
  apply Triple.ok_of; vcgen; all_goals try grind
  cases h : logical with
  | none => simp [Remote.validatePage, Nat.ne_of_gt valid, Bind.bind, Except.bind, Pure.pure, Except.pure, ← Array.forIn_toList]
  | some val =>
    have hb := bound val h
    simp [Remote.validatePage, Nat.ne_of_gt valid, Nat.not_lt.mpr valid, Bind.bind, Except.bind, Pure.pure, Except.pure, ← Array.forIn_toList]
    rw [ite_eq_right (Nat.not_lt.mpr (by omega))]

end

end Hydra.Evaluator.IetsJournal
