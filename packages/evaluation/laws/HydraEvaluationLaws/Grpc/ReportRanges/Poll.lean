module

public import HydraEvaluationLaws.Grpc.ReportRanges.JournalPull
public import HydraEvaluationLaws.Remote.Poll
import all HydraEvaluation.Remote
import all HydraEvaluationApi.Remote
import all HydraEvaluationLaws.Protocol.EvaluationPages
import HydraFoundation.EST
import all Init.System.ST

/-! Feeding one completed range pull to the byte journal consumer. The
range loop and the page reader must agree on the returned value. -/

namespace Hydra.Evaluator.Grpc.ReportRanges.History

open Remote.PageHistory (Snapshot Applied)

variable {reader : Journal.Reader ByteArray ByteArray ByteArray}
  {cursor : Remote.Cursor ByteArray ByteArray ByteArray} {limit : Nat}
  {before after : World} {report : ByteArray}
  {marker : Option (Journal.Terminal ByteArray)}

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
    erw [EST.bind_apply, read]
    dsimp only [raw] at valid ⊢
    simp [valid, bind, Except.bind]
    split <;> rfl
  erw [EST.bind_apply, fresh]
  exact ⟨_, rfl⟩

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
    {handler : Journal.ReportChunks ByteArray ByteArray} {metadata : Nat}
    {journal : Snapshot → Prop} {initial final : World} {echo : Option String}
    {result : Journal.ReadResult ByteArray ByteArray ByteArray}
    (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report)
    (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (pulled : Returns (pull r fuel read invalid) initial (.ok (echo, result)) final)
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

end Hydra.Evaluator.Grpc.ReportRanges.History
