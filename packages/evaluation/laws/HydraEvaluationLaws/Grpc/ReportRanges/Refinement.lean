module

public import HydraEvaluationRpc.Grpc.ReportRanges
import all HydraEvaluationRpc.Grpc.ReportRanges
public import HydraEvaluationLaws.Protocol.EvaluationPages
import all HydraEvaluationLaws.Protocol.EvaluationPages

/-!
A finite run of the adapter's reducer. The store supplies a single immutable
report at a given position. Range checks establish the position but cannot
establish this storage premise from metadata alone.
-/

namespace Hydra.Evaluator.Grpc.ReportRanges

open Journal (Terminal Page)
open Hydra.Protocol.EvaluationPages (Cursor Accepts)

/-- Provider obligation for one position. Each fragment at its advertised
offset must be a slice of the same retained report. -/
@[expose] public def Supplies (r : Request) (source report : ByteArray) (f : Fragment) : Prop :=
  f.echo = r.authority → f.chunk.attempt = r.attempt → f.chunk.ordinal = r.ordinal →
    f.chunk.source = source ∧ f.chunk.size = report.size ∧
      f.chunk.bytes = report.extract f.chunk.offset (f.chunk.offset + r.limit)

variable {r : Request} {fs : List Fragment} {s : Session r} {source report : ByteArray}
  {page : Page ByteArray ByteArray ByteArray}

private theorem reserve (n : Nat) (b : ByteArray) : ByteArray.emptyWithCapacity n ++ b = b := by
  change ByteArray.empty ++ b = b
  simp

private def Header.bound (r : Request) (source report : ByteArray) (h : Header) : Prop :=
  h.source = source ∧ h.size = report.size ∧
    ∀ marker, h.terminal = some marker → r.ordinal < marker.reportCount

/-- A successful step checks the requested position and advances the byte
cursor by the entire bounded slice, including a possible empty report. -/
public theorem Session.checked {next : Session r} {f : Fragment}
    (accepted : s.accept f = some next) :
    f.echo = r.authority ∧ f.chunk.attempt = r.attempt ∧ f.chunk.ordinal = r.ordinal ∧
    f.chunk.offset = s.bytes.size ∧ 0 < r.limit ∧
    next.bytes.size = min (s.bytes.size + r.limit) f.chunk.size := by
  unfold Session.accept at accepted
  split at accepted
  · rename_i valid
    simp [Session.valid, and_assoc] at valid
    obtain ⟨echo, attempt, ordinal, offset, positive, within, len, _⟩ := valid
    refine ⟨echo, attempt, ordinal, offset, positive, ?_⟩
    simp [reserve] at accepted
    subst next
    simp only [ByteArray.size_append]
    omega
  · contradiction

/-- Every accepted fragment addresses the requested position. This
discharges the identity premises in the provider obligation. -/
public theorem Trace.position (trace : Trace r fs s) {f : Fragment} (mem : f ∈ fs) :
    f.echo = r.authority ∧ f.chunk.attempt = r.attempt ∧ f.chunk.ordinal = r.ordinal := by
  induction trace with
  | start => contradiction
  | step _ accepted ih =>
    cases mem with
    | head =>
      obtain ⟨echo, attempt, ordinal, _⟩ := Session.checked accepted
      exact ⟨echo, attempt, ordinal⟩
    | tail _ later => exact ih later

private theorem accept_header {next : Session r} {f : Fragment}
    (accepted : s.accept f = some next) :
    next.header = some (s.header.getD ⟨f.chunk.source, f.chunk.size, f.chunk.terminal⟩) := by
  unfold Session.accept at accepted
  split at accepted
  · cases accepted; rfl
  · contradiction

private theorem initial_header {later : List Fragment} {first : Fragment}
    (trace : Trace r (later ++ [first]) s) :
    s.header = some ⟨first.chunk.source, first.chunk.size, first.chunk.terminal⟩ := by
  induction later generalizing s with
  | nil =>
    cases trace with
    | step previous accepted =>
      cases previous
      exact accept_header accepted
  | cons _ _ ih =>
    cases trace with
    | step previous accepted => rw [accept_header accepted, ih previous]; rfl

/-- Independently of byte provenance, a completed pull returns the input
binding and seal from offset zero. Later markers cannot promote an open
page to a sealed one. -/
public theorem Trace.first_snapshot {later : List Fragment} {first : Fragment}
    (trace : Trace r (later ++ [first]) s) (done : s.finish = some page) :
    page.source = first.chunk.source ∧ page.terminal = first.chunk.terminal := by
  unfold Session.finish at done
  rw [initial_header trace] at done
  simp only at done
  split at done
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
    unfold Session.accept at accepted
    split at accepted
    · rename_i valid
      simp [reserve] at accepted
      subst next
      simp [Session.valid, and_assoc] at valid
      obtain ⟨echo, attempt, ordinal, offset, _, _, len, markerBound, _⟩ := valid
      obtain ⟨src, size, slice⟩ := provider f (by simp) echo attempt ordinal
      constructor
      · simp only [ByteArray.size_append]
        rw [offset] at slice len
        rw [size] at len
        rw [Journal.append_report_chunk_preserves_prefix _ _ _ _ _ part slice]
        rw [len]
        simp [ByteArray.ext_iff]
        rw [Array.extract_eq_extract_right]
        change min (_ - _) (report.size - _) = min (_ - _) (report.size - _)
        omega
      · intro h hh
        simp only [Option.some.injEq] at hh
        subst h
        cases old : prior.header with
        | some oldHeader => exact header oldHeader old
        | none =>
          refine ⟨src, size, ?_⟩
          intro marker seen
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
  unfold Session.finish at done
  split at done
  · contradiction
  · rename_i h header
    obtain ⟨src, size, markerBound⟩ := headers h header
    split at done
    · rename_i complete
      have full := Journal.retained_report_of_complete_prefix _ _ part
        ((eq_of_beq complete).trans size)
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
  refine ⟨⟨rfl, rfl, rfl, by simp, ?_, agrees, ?_, ?_⟩, rfl⟩
  · intro i; simp
  · intro m known
    cases prior with
    | none => exact count m known
    | some old => exact unread m known
  · intros; simp

private def position : Request := ⟨none, ⟨1, 1⟩, 0, 1⟩
private def fragment (i : Nat) (x : UInt8) : Fragment :=
  ⟨none, ⟨position.attempt, 0, i, 2, .empty, none, ⟨#[x]⟩⟩⟩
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
    .empty, ⟨#[0, 0]⟩, ⟨#[1, 1]⟩, ⟨#[0, 1]⟩, ?_, ?_, ?_, rfl, by decide, by decide⟩
  · refine .step (.step .start (next := stage ⟨#[0]⟩) ?_) ?_ <;>
      simp [Session.accept, Session.valid, Session.start, Header.agrees, fragment, position, stage, reserve] <;> decide
  · intros _ _ _; exact ⟨rfl, rfl, rfl⟩
  · intros _ _ _; exact ⟨rfl, rfl, rfl⟩

end Hydra.Evaluator.Grpc.ReportRanges
