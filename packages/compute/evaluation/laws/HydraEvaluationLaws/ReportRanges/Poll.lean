module

public import HydraEvaluationLaws.ReportRanges.JournalPull
public import HydraEvaluationLaws.Remote.Poll
public import HydraEvaluation.IetsJournal.Reader
import all HydraEvaluation.IetsJournal.Reader
import all HydraIngestion.Remote
import all HydraEvaluationApi.Remote
import all HydraEvaluationSession.Protocol.EvaluationPages
import HydraFoundationProof.WP

/-! Feeding one completed range pull to the byte journal consumer. The
range loop and the page reader must agree on the returned value. -/

namespace Hydra.Evaluator.ReportRanges.History

open Remote.PageHistory (Snapshot Applied)
open Hydra.WP Std.WP

variable {reader : Journal.Reader ByteArray ByteArray ByteArray}
  {cursor : Remote.Cursor ByteArray ByteArray ByteArray} {limit : Nat}
  {before after : World} {report : ByteArray}
  {marker : Option (Journal.Terminal ByteArray)}

section
set_option experimental.vcgen true

private theorem single
    (active : cursor.outcome = none)
    (read : reader.readPage cursor.attempt cursor.next limit before =
      .ok (.page ⟨cursor.attempt, cursor.source, cursor.next,
        #[⟨cursor.next, report⟩], marker⟩) after)
    (pos : 0 < limit)
    (agree : ∀ m n, cursor.terminal = some m → marker = some n → n = m)
    (bound : ∀ m, cursor.terminal.or marker = some m → cursor.next < m.reportCount) :
    ∃ progress, Remote.poll reader cursor limit before = .ok (.ok progress) after := by
  let raw : Journal.Page ByteArray ByteArray ByteArray :=
    ⟨cursor.attempt, cursor.source, cursor.next, #[⟨cursor.next, report⟩], marker⟩
  have valid : Remote.validatePage cursor.attempt cursor.source cursor.next cursor.terminal
      raw limit = .ok (cursor.terminal.or marker) := by
    cases old : cursor.terminal <;> cases new : marker <;>
      simp [old, new, raw, Remote.validatePage, Nat.ne_of_gt pos, Nat.not_lt.mpr pos,
        bind, Except.bind, pure, Except.pure, ← Array.forIn_toList] at agree bound ⊢
    all_goals first | exact bound | (rw [agree]; simp; exact bound)
  unfold Remote.poll
  simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos), active, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte]
  have fresh : Remote.pollFresh reader cursor.attempt cursor.source cursor.next cursor.terminal
      limit before = .ok (.ok {raw with terminal := cursor.terminal.or marker}) after := by
    unfold Remote.pollFresh
    simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos), Bool.false_eq_true, ↓reduceIte]
    rw [EIO.bind_of_ok _ read]
    apply Triple.ok_of
    vcgen
    all_goals try grind
    dsimp only [raw] at valid
    rw [valid]
    cases cursor.terminal.or marker <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [EIO.bind_of_ok _ fresh]
  refine ⟨⟨⟨cursor.attempt, cursor.source, cursor.received ++ raw.reports.map (·.report),
    cursor.terminal.or marker⟩, raw.reports⟩, ?_⟩
  apply Triple.ok_of
  vcgen

end

variable {r : Request} {source : ByteArray} {ε : Type}

/-- The byte-zero snapshot fits the open consumer. Byte limits and report
limits are independent. The first marker retained by the consumer wins. -/
@[expose] public def Compatible (cursor : Remote.Cursor ByteArray ByteArray ByteArray)
    (limit : Nat) (r : Request) (snap : Snapshot) : Prop :=
  0 < limit ∧ r.attempt = cursor.attempt ∧ snap.source = cursor.source ∧ r.ordinal = cursor.next ∧
  (∀ m n, cursor.terminal = some m → snap.terminal = some n → n = m) ∧
  ∀ m, cursor.terminal.or snap.terminal = some m → cursor.next < m.reportCount

private theorem extend {rows : List ByteArray}
    (stored : rows[cursor.next]? = some report) :
    (cursor.received.push report).toList <+: rows ↔ cursor.received.toList <+: rows := by
  rw [Array.toList_push]
  constructor
  · exact (List.prefix_append _ _).trans
  · rintro ⟨tail, rfl⟩
    rw [List.getElem?_append_right (by simp [Remote.Cursor.next])] at stored
    cases tail with
    | nil => simp at stored
    | cons head rest =>
      simp [Remote.Cursor.next] at stored
      exact ⟨rest, by simp [stored]⟩

/-- Link a protected reconstruction to the actual page result supplied to
an open poll. This assumes value agreement, independently of the transport
steps that chose range fallback. The poll accepts exactly the compatible
snapshot and appends one whole report, even at byte length zero. -/
public theorem protected_poll
    {start : Hydra.AuthorityPromotion.State ByteArray} {rows : List ByteArray}
    {read : Nat → IO (Except ε Fragment)} {invalid : String → ε} {fuel : Nat}
    {handler : Journal.BlobChunks (Journal.ReportHeader ByteArray) (Journal.Terminal ByteArray)} {metadata : Nat}
    {journal : Snapshot → Prop} {initial final : World} {echo : Option String}
    {result : Journal.ReadResult ByteArray ByteArray ByteArray}
    (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report)
    (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (pulled : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) final)
    (linked : reader.readPage cursor.attempt cursor.next limit before = .ok result after)
    (active : cursor.outcome = none) :
    echo = r.authority ∧ ∃ snap, journal snap ∧ Applied start snap ∧ snap.source = source ∧ rows <+: snap.rows ∧
      snap.rows[r.ordinal]? = some report ∧
      result = .page ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, report⟩], snap.terminal⟩ ∧
      ((∃ p, Remote.poll reader cursor limit before = .ok (.ok p) after) ↔
        Compatible cursor limit r snap) ∧
      ∀ p, Remote.poll reader cursor limit before = .ok (.ok p) after →
        p.reports = #[⟨r.ordinal, report⟩] ∧
        p.cursor.received = cursor.received.push report ∧ p.cursor.next = cursor.next + 1 ∧
        p.cursor.terminal = cursor.terminal.or snap.terminal ∧
        (p.cursor.received.toList <+: rows ↔ cursor.received.toList <+: rows) := by
  obtain ⟨identity, snap, auth, applied, binding, prefixRows, retained, rfl⟩ :=
    protected_pull covered stored wire store pulled
  refine ⟨identity, snap, auth, applied, binding, prefixRows, retained, rfl, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, run⟩
    obtain ⟨pos, raw, got, accepts, _⟩ := Remote.Poll.observed active run
    rw [linked] at got
    cases got
    exact ⟨pos, accepts.sameAttempt, binding.trans accepts.sameSource, accepts.sameStart,
      accepts.sameTerminal, accepts.withinTerminal⟩
  · rintro ⟨pos, att, src, ordinal, agree, bound⟩
    rw [att, ← binding, src, ordinal] at linked
    exact single active linked pos agree bound
  · intro p run
    obtain ⟨_, raw, got, accepted, fresh, appended, advanced⟩ := Remote.Poll.observed active run
    rw [linked] at got
    cases got
    have pushed : p.cursor.received = cursor.received.push report := by simpa using appended
    refine ⟨fresh, pushed, congrArg Hydra.Protocol.EvaluationPages.Cursor.ordinal advanced,
      congrArg Hydra.Protocol.EvaluationPages.Cursor.terminal advanced, ?_⟩
    have same : r.ordinal = cursor.next := accepted.sameStart
    rw [pushed]
    exact extend (by rwa [← same])

end Hydra.Evaluator.ReportRanges.History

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
  have decoded : decodeReport line.toUTF8 = .ok (report,line) := by
    simp [decodeReport, String.fromUTF8?, String.toUTF8_eq_toByteArray, line.isValidUTF8,
      String.fromUTF8_eq_ofByteArray, parsed]
  have event : (reader raw).readPage attempt ordinal limit s =
      .ok (.page ⟨attempt, source, ordinal, #[⟨ordinal, (report, line)⟩], logical⟩) t := by
    have single {α β : Type} (f : α → IO β) (a : α) :
        Array.mapM f #[a] = (do return #[← f a]) := by simp [Array.mapM, Array.mapM.map]
    unfold reader readWith payloadDecoder Remote.PayloadDecoder.reader
    simp only
    rw [EIO.bind_of_ok _ read]
    dsimp only
    have harr : (Array.mapM (fun entry : ReportAt ByteArray => do
        let r ← IO.ofExcept ((decodeReport entry.report).mapError fun error =>
          s!"cannot read Iets report at ordinal {entry.ordinal}: {error}")
        pure ({ ordinal := entry.ordinal, report := r } : ReportAt (Iets.Report × String)))
        #[⟨ordinal, line.toUTF8⟩] : IO _) t = .ok #[⟨ordinal, (report, line)⟩] t := by
      rw [single]
      apply Triple.ok_of
      vcgen
      all_goals simp_all [Except.mapError]
    rw [EIO.bind_of_ok _ harr]
    dsimp only [Remote.PageHistory.Snapshot.terminal, logical]
    cases h : snap.outcome with
    | none =>
      simp only [Option.map_none, Option.mapM]
      rw [EIO.bind_of_ok _ (Triple.ok_of (by vcgen) : (pure none : IO (Option (Terminal TerminalOutcome))) t = .ok none t)]
      apply Triple.ok_of
      vcgen
      simp
    | some bytes =>
      obtain ⟨observed, ok, count⟩ := marker _ h
      simp only [Option.map_some, Option.mapM]
      rw [← LawfulMonad.bind_pure_comp]
      apply Triple.ok_of
      vcgen
      all_goals try grind
      all_goals simp_all [Except.toOption, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map, Except.mapError]
  unfold Remote.pollFresh
  simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt valid), Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ event]
  have bound : ∀ m, logical = some m → ordinal < m.reportCount := by
    simp only [logical, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    rintro m ⟨_, _, _, _, rfl⟩
    exact inside
  apply Triple.ok_of
  vcgen
  all_goals try grind
  cases h : logical with
  | none =>
    simp [Remote.validatePage, Nat.ne_of_gt valid, Bind.bind, Except.bind, Pure.pure, Except.pure, ← Array.forIn_toList]
  | some val =>
    have hb := bound val h
    simp [Remote.validatePage, Nat.ne_of_gt valid, Nat.not_lt.mpr valid,
      Bind.bind, Except.bind, Pure.pure, Except.pure, ← Array.forIn_toList]
    rw [ite_eq_right (Nat.not_lt.mpr (by omega))]

end
end Hydra.Evaluator.IetsJournal
