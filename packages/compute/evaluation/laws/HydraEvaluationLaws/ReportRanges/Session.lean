module

public import HydraEvaluationSession.Protocol.RangeSession
public import HydraEvaluationLaws.ReportRanges.JournalPull
import all HydraEvaluation.ReportRanges
import all HydraEvaluationSession.Protocol.EvaluationPages

/-! Project decoded range calls to successful chronological unary exchanges,
then to the single page observed by the consumer. Byte agreement with a
journal requires separate delivery and storage evidence. -/

namespace Hydra.Evaluator.ReportRanges

open Hydra.Protocol.RangeSession
open Hydra.Protocol.EvaluationPages (Cursor Accepts)
open Journal (Page Terminal ReadResult)

/-- The reducer stores fragments newest first. Expose actual echoed
authorities and chunks in the order in which the reader saw them. -/
@[expose] public def replies (fs : List Fragment) : List Reply :=
  fs.reverse.map fun f => (f.echo, f.chunk)

variable {r : Request} {fs : List Fragment} {s : Session r}
  {page : Page ByteArray ByteArray ByteArray}

/-- Every accepted range has one exact call at the byte count actually
accumulated from earlier replies. This also covers an empty report. -/
public theorem Trace.ranges (trace : Trace r fs s) :
    Rounds r.authority r.attempt r.ordinal r.limit (replies fs) ∧
    payload (replies fs) = s.bytes := by
  induction trace with
  | start =>
    refine ⟨?_, rfl⟩
    simp [Rounds, replies]
  | @step prior next f fs _ accepted ih =>
    obtain ⟨rounds, bytes⟩ := ih
    obtain ⟨echo, attempt, ordinal, offset, positive, _⟩ := Session.checked accepted
    have append : replies (f :: fs) = replies fs ++ [(f.echo, f.chunk)] := by simp [replies]
    rw [append]
    unfold Session.accept at accepted
    split at accepted
    · rename_i valid
      cases accepted
      constructor
      · apply Rounds.push rounds
        simp [Session.valid, and_assoc] at valid
        obtain ⟨_, _, _, _, _, within, len, _⟩ := valid
        rw [bytes]
        exact ⟨echo, attempt, ordinal, offset, positive, offset ▸ within, by rw [← offset]; exact len⟩
      · have reserve (n : Nat) (b : ByteArray) : ByteArray.emptyWithCapacity n ++ b = b := by
          change ByteArray.empty ++ b = b
          simp
        simp [payload, List.foldl_append] at bytes ⊢
        simp [reserve, bytes]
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
    rw [bytes]
    unfold Session.finish at done
    split at done
    · contradiction
    · split at done
      · cases done
        rw [← source, ← terminal]
      · contradiction

variable {ε : Type} {read : Nat → IO (Except ε Fragment)} {initial after : World}
  {fuel : Nat} {invalid : String → ε} {echo : Option String}
  {result : ReadResult ByteArray ByteArray ByteArray}

/-- The actual bounded loop has the projected session, with precisely
the fragments read by the connected IO calls. -/
public theorem pull_session
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    echo = r.authority ∧ ∃ fs s page, Calls r read initial fs s after ∧
      s.finish = some page ∧ result = .page page ∧ fs.length ≤ fuel ∧ Projected r fs page := by
  obtain ⟨fs, s, page, calls, trace, done, eq, bound, size⟩ := pull_trace ok
  exact ⟨bound, fs, s, page, calls, done, eq, size, trace.projected done⟩

namespace History

open Remote.PageHistory (Snapshot Applied)

/-- With delivery and applied storage evidence, the same exchanges
implement the one-ordinal page of the first snapshot for a consumer
without a prior terminal marker. -/
public theorem protected_session {start : Hydra.AuthorityPromotion.State ByteArray}
    {source report : ByteArray} {rows : List ByteArray}
    {handler : Journal.BlobChunks (Journal.ReportHeader ByteArray) (Journal.Terminal ByteArray)} {metadata : Nat}
    {journal : Snapshot → Prop}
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
  have supplied : ∀ f ∈ fs, Supplies r source report f := by
    intro f mem
    obtain ⟨_, _, ⟨finish, epoch, steps, served⟩, chunk⟩ := observed_ranges wire store calls f mem
    exact served_supplies covered stored ⟨finish, epoch, _, _, _, _, steps, served, chunk⟩
  obtain ⟨valid, next⟩ := calls.trace.accepts supplied done none (by simp) (by simp)
  exact ⟨echoEq, fs, s, page, snap, calls, rfl, projected, auth, applied, src, retained,
    Journal.ReadResult.page.inj eq, valid, next, page_exchange valid⟩

end History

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
      cases base
      unfold Session.accept at initial
      split at initial
      · cases initial
        simp [Session.accept, Session.valid, Session.start, Header.agrees] at second
        grind
      · contradiction

end Hydra.Evaluator.ReportRanges
