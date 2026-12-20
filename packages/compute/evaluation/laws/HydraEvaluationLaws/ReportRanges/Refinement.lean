module

public import HydraAuthority.AuthorityPromotion
public import HydraEvaluation.ReportRanges
public import HydraEvaluationSession.Protocol.EvaluationPages
public import HydraEvaluationSession.Protocol.RangeSession
public import HydraEvaluationSession.Protocol.RangeSession.Global
public import Mathlib.Data.Set.Function
import all HydraAuthority.AuthorityPromotion
import all HydraEvaluation.ReportRanges
import all HydraEvaluationApi.Journal
import all HydraEvaluationSession.Protocol.EvaluationPages

/-! A label may identify a retained value across observations, and a finite
run of the range reducer tracks byte prefixes, terminal seals, and journal
snapshots across promotion and session projection. -/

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
  obtain ⟨w, other, eq, observed⟩ := faithful p h _ (kept p later)
  exact separate other member (eq.trans same.symm) ▸ observed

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

open Journal (Terminal Page)
open Hydra.AuthorityPromotion (State)
open Hydra.Protocol.EvaluationPages (Cursor Accepts)
open Hydra.Protocol.RangeSession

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

/-- A successful step checks the requested position and advances the byte
cursor by the entire bounded slice, including a possible empty report. -/
public theorem Session.checked {next : Session r} {f : Fragment}
    (accepted : s.accept f = some next) :
    f.echo = r.authority ∧ f.chunk.attempt = r.attempt ∧ f.chunk.ordinal = r.ordinal ∧
    f.chunk.offset = s.bytes.size ∧ 0 < r.limit ∧
    next.bytes.size = min (s.bytes.size + r.limit) f.chunk.header.size := by
  unfold Session.accept at accepted; split at accepted
  · rename_i valid
    simp [Session.valid, and_assoc] at valid
    obtain ⟨echo, attempt, ordinal, offset, positive, within, len, _⟩ := valid
    simp [reserve] at accepted; subst next
    exact ⟨echo, attempt, ordinal, offset, positive, by simp only [ByteArray.size_append]; omega⟩
  · contradiction

/-- A transition accepts one fragment at the request fixed for this pull.
A rejected fragment has no successor. -/
@[expose] public def reducer (r : Request) : Cslib.LTS (Session r) Fragment where
  Tr prior f next := prior.accept f = some next

/-- The reader keeps its newest fragment first. The reducer consumes the
same observations in chronological order. -/
public theorem trace_iff_mtr :
    Trace r fs s ↔ (reducer r).MTr (Session.start r) fs.reverse s := by
  induction fs generalizing s with
  | nil =>
    rw [List.reverse_nil, Cslib.LTS.MTr.nil_iff]
    exact ⟨fun h => by cases h; rfl, fun h => h ▸ .start⟩
  | cons f fs ih =>
    rw [List.reverse_cons, Cslib.LTS.MTr.append_iff]
    simp only [Cslib.LTS.MTr.singleton_iff, ← ih]
    exact ⟨fun h => by cases h with | step prior accepted => exact ⟨_, prior, accepted⟩,
      fun ⟨_, prior, accepted⟩ => .step prior accepted⟩

/-- Every accepted fragment addresses the requested position. This
discharges the identity premises in the provider obligation. -/
public theorem Trace.position (trace : Trace r fs s) {f : Fragment} (mem : f ∈ fs) :
    f.echo = r.authority ∧ f.chunk.attempt = r.attempt ∧ f.chunk.ordinal = r.ordinal := by
  obtain ⟨_, _, split⟩ := List.append_of_mem (List.mem_reverse.mpr mem)
  have run := trace_iff_mtr.mp trace; rw [split] at run
  obtain ⟨_, _, rest⟩ := run.split
  obtain ⟨_, accepted, _⟩ := Cslib.LTS.MTr.cons_iff.mp rest
  obtain ⟨echo, attempt, ordinal, _⟩ := Session.checked accepted
  exact ⟨echo, attempt, ordinal⟩

private theorem accept_header {next : Session r} {f : Fragment}
    (accepted : s.accept f = some next) :
    next.header = some (s.header.getD ⟨f.chunk.header.source, f.chunk.header.size, f.chunk.terminal⟩) := by
  unfold Session.accept at accepted; split at accepted
  · cases accepted; rfl
  · contradiction

/-- The first accepted fragment starts at byte zero. Its header survives
every subsequent accepted transition. -/
public theorem Trace.first_header {later : List Fragment} {first : Fragment}
    (trace : Trace r (later ++ [first]) s) :
    first.chunk.offset = 0 ∧
      s.header = some ⟨first.chunk.header.source, first.chunk.header.size, first.chunk.terminal⟩ := by
  have run := trace_iff_mtr.mp trace
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at run
  obtain ⟨next, accepted, rest⟩ := Cslib.LTS.MTr.cons_iff.mp run
  refine ⟨(Session.checked accepted).2.2.2.1, ?_⟩
  refine Cslib.LTS.mtrInv_of_trInv (p := fun t => t.header = _) ?_ _ _ _ rest (accept_header accepted)
  intro prior f next step known
  rw [accept_header step, known]; rfl

/-- Independently of byte provenance, a completed pull returns the input
binding and seal from offset zero. Later markers cannot promote an open
page to a sealed one. -/
public theorem Trace.first_snapshot {later : List Fragment} {first : Fragment}
    (trace : Trace r (later ++ [first]) s) (done : s.finish = some page) :
    page.source = first.chunk.header.source ∧ page.terminal = first.chunk.terminal := by
  unfold Session.finish at done; rw [trace.first_header.2] at done
  dsimp only at done; split at done
  · cases done; exact ⟨rfl, rfl⟩
  · contradiction

private theorem invariant (trace : Trace r fs s)
    (provider : ∀ f ∈ fs, Supplies r source report f) :
    s.bytes = report.extract 0 s.bytes.size ∧
      ∀ h, s.header = some h → h.bound r source report := by
  induction trace with
  | start => simp [Session.start]
  | @step prior next f fs _ accepted ih =>
    obtain ⟨part, header⟩ := ih fun g mem => provider g (by simp [mem])
    unfold Session.accept at accepted; split at accepted
    · rename_i valid
      simp [reserve] at accepted; subst next
      simp [Session.valid, and_assoc] at valid
      obtain ⟨echo, attempt, ordinal, offset, _, _, len, markerBound, _⟩ := valid
      obtain ⟨src, size, slice⟩ := provider f (by simp) echo attempt ordinal
      refine ⟨?_, fun h hh => ?_⟩
      · simp only [ByteArray.size_append]
        rw [offset] at slice len; rw [size] at len
        rw [Journal.append_report_chunk_preserves_prefix _ _ _ _ _ part slice, len]
        simp [ByteArray.ext_iff]
        rw [Array.extract_eq_extract_right]
        change min (_ - _) (report.size - _) = min (_ - _) (report.size - _); omega
      · simp only [Option.some.injEq] at hh; subst h
        cases old : prior.header with
        | some oldHeader => exact header oldHeader old
        | none =>
          refine ⟨src, size, fun marker seen => ?_⟩
          change f.chunk.terminal = some marker at seen
          simpa [seen] using markerBound
    · contradiction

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
  obtain ⟨part, headers⟩ := invariant trace provider
  unfold Session.finish at done; split at done
  · contradiction
  · rename_i h header
    obtain ⟨src, size, markerBound⟩ := headers h header
    split at done
    · rename_i complete
      have full := Journal.retained_report_of_complete_prefix _ _ part ((eq_of_beq complete).trans size)
      exact ⟨h.terminal, by simpa [src, full] using (Option.some.inj done).symm, markerBound⟩
    · contradiction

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
  refine ⟨⟨rfl, rfl, rfl, by simp, fun i => by simp, agrees, ?_, fun _ => by simp⟩, rfl⟩
  intro m known; cases prior with | none => exact count m known | some => exact unread m known

private def position : Request := ⟨none, ⟨1, 1⟩, 0, 1⟩
private def fragment (i : Nat) (x : UInt8) : Fragment :=
  ⟨none, ⟨position.attempt, 0, i, ⟨2, .empty⟩, none, ⟨#[x]⟩⟩⟩
private def stage (bytes : ByteArray) : Session position :=
  ⟨some ⟨.empty, 2, none⟩, bytes, none⟩

/-- If successive calls can use different histories at one position, each
slice can be genuine while their concatenation belongs to neither report. -/
public theorem splice_counterexample :
    ∃ (r : Request) (first last : Fragment) (s : Session r) (source a b mixed : ByteArray),
      Trace r [last, first] s ∧
      Supplies r source a first ∧ Supplies r source b last ∧
      s.finish = some ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, mixed⟩], none⟩ ∧
      mixed ≠ a ∧ mixed ≠ b := by
  refine ⟨position, fragment 0 0, fragment 1 1, stage ⟨#[0, 1]⟩,
    .empty, ⟨#[0, 0]⟩, ⟨#[1, 1]⟩, ⟨#[0, 1]⟩, ?_, fun _ _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ _ => ⟨rfl, rfl, rfl⟩, rfl, by decide, by decide⟩
  refine .step (.step .start (next := stage ⟨#[0]⟩) ?_) ?_ <;>
    simp [Session.accept, Session.valid, Session.start, Header.agrees, fragment, position, stage, reserve] <;>
    decide

private theorem same_marker {a b : Terminal ByteArray} (test : (a == b) = true) : a = b := by
  obtain ⟨count, outcome⟩ := a; obtain ⟨n, y⟩ := b
  change ((count == n) && (outcome == y)) = true at test
  simp at test; simp [test]

/-- All seals in one pull agree, including seals seen only after an
initially open range. An unmarked range cannot erase a prior marker. -/
public theorem Trace.observed_seal (trace : Trace r fs s) {f : Fragment}
    (mem : f ∈ fs) (seen : f.chunk.terminal = some marker) :
    s.observedSeal = some marker := by
  induction trace with
  | start => contradiction
  | @step prior next g fs _ accepted ih =>
    unfold Session.accept at accepted; split at accepted
    · rename_i valid; cases accepted
      rcases List.mem_cons.mp mem with rfl | prev
      · cases old : prior.observedSeal with
        | none => simp [seen]
        | some m =>
          have equal : (marker == m) = true := by
            simpa [Session.valid, old, seen] using (Bool.and_eq_true_iff.mp valid).2
          simp [same_marker equal]
      · simp [ih prev]
    · contradiction

private theorem consistent (trace : Trace r fs s) :
    match s.header with
    | none => fs = []
    | some header => ∀ m, header.terminal = some m →
        s.observedSeal = some m ∧ ∀ f ∈ fs, f.chunk.terminal = some m := by
  induction trace with
  | start => rfl
  | @step prior next f fs previous accepted ih =>
    unfold Session.accept at accepted; split at accepted
    · rename_i valid; cases accepted
      cases old : prior.header with
      | none =>
        rw [old] at ih; change fs = [] at ih; subst fs; cases previous; simp [Session.start]
      | some header =>
        rw [old] at ih; simp only [Option.getD_some]
        intro m known; obtain ⟨kept, all⟩ := ih m known
        refine ⟨by simp [kept], fun g mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | prev
        · cases h : g.chunk.terminal with
          | none => simp [Session.valid, old, Header.agrees, known, h] at valid
          | some t => simp [Session.valid, kept, h] at valid; exact congrArg some valid.2
        · exact all g prev
    · contradiction

/-- If the page is sealed, every accepted fragment carried that same
count and outcome, independently of any assumptions about storage. -/
public theorem Trace.returned_seal (trace : Trace r fs s) (done : s.finish = some page)
    {marker : Terminal ByteArray} (returned : page.terminal = some marker) :
    ∀ f ∈ fs, f.chunk.terminal = some marker := by
  have h := consistent trace
  unfold Session.finish at done; split at done
  · contradiction
  · rename_i header eq; rw [eq] at h; split at done
    · cases done; exact (h marker returned).2
    · contradiction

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
    rw [show replies (f :: fs) = replies fs ++ [(f.echo, f.chunk)] by simp [replies]]
    unfold Session.accept at accepted; split at accepted
    · rename_i valid; cases accepted
      refine ⟨?_, ?_⟩
      · apply Rounds.push rounds
        simp [Session.valid, and_assoc] at valid
        obtain ⟨_, _, _, _, _, within, len, _⟩ := valid
        rw [bytes]
        exact ⟨echo, attempt, ordinal, offset, positive, offset ▸ within, by rw [← offset]; exact len⟩
      · simp [payload, List.foldl_append] at bytes ⊢; simp [reserve, bytes]
    · contradiction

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
  obtain ⟨rounds, bytes⟩ := trace.ranges
  refine ⟨rounds, ?_⟩
  cases fs using List.reverseRecOn with
  | nil => cases trace; contradiction
  | append_singleton later first =>
    obtain ⟨source, terminal⟩ := trace.first_snapshot done
    refine ⟨(first.echo, first.chunk), replies later, by simp [replies], ?_⟩
    rw [bytes]; unfold Session.finish at done; split at done
    · contradiction
    · split at done
      · cases done; rw [← source, ← terminal]
      · contradiction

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
  obtain ⟨r, first, last, s, source, a, b, mixed, trace, h₁, h₂, done, ha, hb⟩ :=
    splice_counterexample
  refine ⟨r, first, last, s, source, a, b, mixed, trace, done, trace.projected done, h₁, h₂, ?_, ha, hb⟩
  obtain ⟨e₁, t₁, o₁⟩ := trace.position (f := first) (by simp)
  obtain ⟨e₂, t₂, o₂⟩ := trace.position (f := last) (by simp)
  rw [← (h₁ e₁ t₁ o₁).2.1, ← (h₂ e₂ t₂ o₂).2.1]
  cases trace with
  | step prior second =>
    cases prior with
    | step base initial =>
      cases base; unfold Session.accept at initial; split at initial
      · cases initial; simp [Session.accept, Session.valid, Session.start, Header.agrees] at second; grind
      · contradiction

private theorem sizes (trace : Trace r fs s) :
    (fs = [] ∧ s = Session.start r) ∨
    ∃ h, s.header = some h ∧ ∀ before response after, replies fs = before ++ response :: after →
      response.2.header.size = h.size ∧ (before ≠ [] → response.2.offset < response.2.header.size) := by
  induction trace with
  | start => exact .inl ⟨rfl, rfl⟩
  | @step prior next f fs _ accepted ih =>
    right; unfold Session.accept at accepted; split at accepted
    · rename_i valid; cases accepted
      refine ⟨_, rfl, fun before response after eq => ?_⟩
      have app : replies fs ++ [(f.echo, f.chunk)] = before ++ response :: after := by
        simpa [replies] using eq
      cases after using List.reverseRecOn with
      | nil =>
        obtain ⟨rfl, pair⟩ := List.append_inj' app rfl; cases pair
        rcases ih with ⟨rfl, rfl⟩ | ⟨h, hdr, _⟩
        · simp [Session.start, replies]
        · simp [Session.valid, hdr, Header.agrees, and_assoc] at valid; simp [hdr]; grind
      | append_singleton later last =>
        rw [← List.cons_append, ← List.append_assoc] at app
        have cut := List.append_inj_left' app rfl
        rcases ih with ⟨rfl, rfl⟩ | ⟨h, hdr, old⟩
        · simp [replies] at cut
        · simpa [hdr] using old _ _ _ cut
    · contradiction

/-- Completion of the reducer forces a common total, even when the
first response covers zero bytes. -/
public theorem Trace.complete (trace : Trace r fs s) (done : s.finish = some page) :
    Complete (replies fs) := by
  obtain ⟨_, first, later, split, _⟩ := trace.projected done
  refine ⟨by simp [split], ?_⟩
  rcases sizes trace with ⟨rfl, _⟩ | ⟨h, hdr, old⟩
  · simp [replies] at split
  unfold Session.finish at done; rw [hdr] at done; dsimp only at done; split at done
  · rename_i full; rw [trace.ranges.2, eq_of_beq full]; exact old
  · contradiction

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
    page_exchange ⟨rfl, rfl, rfl, by decide, ?_, by simp, by simp [partialPage, Cursor.advance], by simp [partialPage]⟩,
    exchanges _ _ _ _ _, fun full => by have wrong : 2 = 1 := (full.size [] (x.echo, x.chunk) [] rfl).1; contradiction⟩
  intro i; have eq : i = ⟨0, by decide⟩ := Fin.ext (by change i.val = 0; have hi : i.val < 1 := i.isLt; omega)
  subst i; rfl

namespace History

open Journal (ReportChunk)
open Hydra.AuthorityPromotion (State)
open Hydra.Protocol.EvaluationPages (Accepts)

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

variable {start : State ByteArray} {r : Request} {source report : ByteArray}
  {rows : List ByteArray}

/-- Protection through this ordinal suffices to discharge the common
source and payload obligation for any later successful range. -/
public theorem served_supplies (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report) {f : Fragment} (served : Served start r f) :
    Supplies r source report f := by
  obtain ⟨finish, epoch, actual, reports, marker, offset, steps, applied, read⟩ := served
  obtain ⟨more, eq⟩ := covered.trans (State.served_prefix_of_steps steps applied)
  rw [List.cons_append] at eq; obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp stored
  unfold readChunk at read
  rw [List.getElem?_append_left inside, stored] at read; simp at read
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
    if same : f = witness then same ▸ ⟨finish, epoch, finalSource, finalRows, _, _, steps, applied, read⟩
    else others f mem same
  obtain ⟨extra, eq⟩ := covered.trans (State.served_prefix_of_steps steps applied)
  rw [List.cons_append] at eq; obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp stored
  have retained : (rows ++ extra)[r.ordinal]? = some report := by
    rw [List.getElem?_append_left inside, stored]
  have fits := (List.getElem?_eq_some_iff.mp retained).choose
  have agree : ∀ m, page.terminal = some m →
      m = (⟨(rows ++ extra).length, outcome⟩ : Terminal ByteArray) := by
    intro m returned
    have h := trace.returned_seal done returned witness seen
    simp [readChunk, retained] at read; rw [← read.2] at h; simpa using (Option.some.inj h).symm
  have supplies := fun f mem => served_supplies covered stored (served f mem)
  refine ⟨rfl, List.prefix_append _ _, retained, ?_, agree,
    (trace.accepts supplies done (some ⟨(rows ++ extra).length, outcome⟩) ?_ ?_).1⟩
  · obtain ⟨_, eqPage, _⟩ := trace.exact_page supplies done; rw [eqPage]
  · intro _ h; rw [← Option.some.inj h]; exact fits
  · rintro _ m h returned; rw [← Option.some.inj h]; exact agree m returned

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
  let session : Session request := ⟨some ⟨.empty, 0, marker⟩, .empty, marker⟩
  refine ⟨f, session, ⟨state, 1, .empty, [.empty, .empty], marker, 0, .refl,
    ⟨rfl, List.prefix_rfl, List.prefix_rfl⟩, rfl⟩, .step .start ?_, rfl⟩
  simp [Session.start, Session.accept, Session.valid, request, f, marker, session,
    ByteArray.emptyWithCapacity]; rfl

end History

end Hydra.Evaluator.ReportRanges
