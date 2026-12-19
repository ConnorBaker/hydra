module

public import HydraEvaluationLaws.Remote.PageHistory
import all HydraIngestion.Remote
import all HydraEvaluationApi.Remote
import all HydraEvaluationSession.Protocol.EvaluationPages
import HydraFoundationProof.WP

/-! A producer's acknowledged reports and a consumer's received reports can
advance independently. Compare them at one common protection watermark.
Each successful operation needs a storage explanation for the positions it
exposes. This need not be the same snapshot from one call to the next. -/

namespace Hydra.Evaluator.Remote.PageHistory

open Journal
open Hydra.AuthorityPromotion (State)
open Hydra.Protocol Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "BytesCursor" => Cursor ByteArray ByteArray ByteArray
local notation "BytesStore" => Store ByteArray ByteArray ByteArray

/-- A finite sequence of store observations from a fresh begin. Only
acknowledgements of the next ordinal count. An uncertain append can be
retried at that position by a store client. Capture itself stops on
an append error. Intervening work need not be observed. -/
public inductive Writes (state : State Entry) (store : BytesStore) (attempt : Attempt)
    (source : ByteArray) (initial : Token) : List ByteArray → Option ByteArray → Token → Prop where
  /-- Create the attempt and protect its source binding before counting appends. -/
  | begin {t} (fresh : store.begin attempt source initial = .ok .created t)
      (bound : Covered state attempt ⟨source, [], none⟩) : Writes state store attempt source initial [] none t
  /-- Acknowledge the next ordinal once, including replay after an uncertain append. -/
  | append {rows s t bytes receipt}
      (prior : Writes state store attempt source initial rows none s)
      (returned : store.append attempt rows.length bytes s = .ok receipt t)
      (accepted : receipt = .appended ∨ receipt = .replayed)
      (stored : ∃ snap, Covered state attempt snap ∧ snap.rows[rows.length]? = some bytes) :
      Writes state store attempt source initial (rows ++ [bytes]) none t
  /-- Acknowledge a protected terminal marker at the current count. -/
  | finish {rows s t outcome receipt}
      (prior : Writes state store attempt source initial rows none s)
      (returned : store.seal attempt ⟨rows.length, outcome⟩ s = .ok receipt t)
      (accepted : receipt = .sealed ∨ receipt = .replayed)
      (marker : ∃ snap, Covered state attempt snap ∧ snap.terminal = some ⟨rows.length, outcome⟩) :
      Writes state store attempt source initial rows (some outcome) t
  /-- An append error leaves the acknowledged count and rows unchanged. -/
  | lost {rows s t bytes cause}
      (prior : Writes state store attempt source initial rows none s)
      (cut : store.append attempt rows.length bytes s = .error cause t) :
      Writes state store attempt source initial rows none t
  /-- An intervening successful action preserves the recorded acknowledgements. -/
  | between {rows s t} {action : IO Unit}
      (prior : Writes state store attempt source initial rows none s)
      (ran : action s = .ok () t) : Writes state store attempt source initial rows none t

variable {state : State Entry} {store : BytesStore} {attempt : Attempt} {source : ByteArray}
  {start stop : Token} {written : List ByteArray} {later : Snapshot}

/-- The next write position counts receipts, including exact replays.
Its bytes form a prefix even if the final append reply was lost. -/
public theorem Writes.prefix {result : Option ByteArray}
    (writes : Writes state store attempt source start written result stop)
    (served : Served state attempt later) :
    later.source = source ∧ written <+: later.rows ∧
    ∀ outcome, result = some outcome → written = later.rows ∧ later.outcome = some outcome := by
  induction writes with
  | begin _ bound => exact ⟨(monotone bound served).source, List.nil_prefix, by simp⟩
  | between _ _ ih | lost _ _ ih => exact ih
  | @append rows s t bytes _ _ _ _ stored ih =>
    obtain ⟨snap, covered, atRow⟩ := stored
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp atRow
    have lookup := List.prefix_iff_getElem?.mp (monotone covered served).rows _ inside
    rw [same] at lookup
    obtain ⟨valid, eq⟩ := List.getElem?_eq_some_iff.mp lookup
    refine ⟨ih.1, List.prefix_iff_eq_take.mpr ?_, by simp⟩
    rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem valid,
      eq, ← List.prefix_iff_eq_take.mp ih.2.1]
  | finish _ _ _ marker ih =>
    refine ⟨ih.1, ih.2.1, ?_⟩
    intro answer matchAnswer
    cases matchAnswer
    obtain ⟨snap, covered, recorded⟩ := marker
    obtain ⟨value, found, equal⟩ := Option.map_eq_some_iff.mp recorded
    have preserved := (monotone covered served).sealed (by simp [found])
    subst later
    obtain ⟨count, rfl⟩ := Terminal.mk.inj equal
    exact ⟨ih.2.1.eq_of_length count.symm, found⟩

/-- A raw page can expose a shorter batch than requested. Protect its
actual slice and any visible seal. A missing marker makes no claim that
the producer is still running. This explains exposed bytes, without
requiring the witness to be the physical serving snapshot. -/
@[expose] public def CoveredPage (state : State Entry) (page : Page ByteArray ByteArray ByteArray) : Prop :=
  ∃ snap, Covered state page.attempt snap ∧ snap.source = page.source ∧
    page.reports.toList.map (·.report) <+: snap.rows.drop page.start ∧
    (page.terminal.isSome → snap.terminal = page.terminal)

/-- Successful active polls with a storage explanation for the actual
page returned. Readers, limits and visible seals may vary. -/
public inductive Reads (state : State Entry) (first : BytesCursor) (initial : Token) :
    List (ReportAt ByteArray) → BytesCursor → Token → Prop where
  /-- Start at the supplied cursor with no newly received rows. -/
  | start : Reads state first initial [] first initial
  /-- Advance by the actual rows and cursor from one successful active poll. -/
  | step {rows cursor s t limit} {reader : Reader ByteArray ByteArray ByteArray}
      {p : Progress ByteArray ByteArray ByteArray}
      (prior : Reads state first initial rows cursor s) (active : cursor.outcome = none)
      (ok : poll reader cursor limit s = .ok (.ok p) t)
      (storage : ∀ raw, reader.readPage cursor.attempt cursor.next limit s = .ok (.page raw) t →
        CoveredPage state raw) :
      Reads state first initial (rows ++ p.reports.toList) p.cursor t
  /-- A failed poll leaves the recorded rows and cursor available for retry. -/
  | retry {rows cursor s t limit cause} {reader : Reader ByteArray ByteArray ByteArray}
      (prior : Reads state first initial rows cursor s)
      (cut : poll reader cursor limit s = .error cause t) :
      Reads state first initial rows cursor t
  /-- An intervening successful action preserves the reader's observations. -/
  | between {rows cursor s t} {action : IO Unit}
      (prior : Reads state first initial rows cursor s) (ran : action s = .ok () t) :
      Reads state first initial rows cursor t

variable {first last : BytesCursor} {initial final : Token} {reports : List (ReportAt ByteArray)}

/-- An earlier marker can justify completion after a later page without one. -/
@[expose] public def CoveredMarker (state : State Entry) (attempt : Attempt) (cursor : BytesCursor) : Prop :=
  cursor.terminal.isSome → ∃ snap, Covered state attempt snap ∧ snap.terminal = cursor.terminal

/-- Derive per-ordinal protection from per-page storage observations. The
cursor's retained marker need not have been sent with the last row. -/
public theorem Reads.replay (reads : Reads state first initial reports last final)
    (resumed : ProtectedReplay state first [])
    (marker : CoveredMarker state first.attempt first) :
    Poll.Calls first initial reports last final ∧ last.attempt = first.attempt ∧
    last.source = first.source ∧ ProtectedReplay state first reports ∧
    CoveredMarker state first.attempt last := by
  induction reads with
  | start => exact ⟨.start, rfl, rfl, resumed, marker⟩
  | between _ ran ih => exact ⟨.between ih.1 ran, ih.2⟩
  | retry _ cut ih => exact ⟨.retry ih.1 cut, ih.2⟩
  | @step rows cursor s t limit reader p _ active ok storage ih =>
    obtain ⟨calls, att, src, previous, known⟩ := ih
    obtain ⟨_, raw, read, good, exactRows, _, advanced⟩ := Poll.observed active ok
    obtain ⟨snap, covered, _, slice, sealed⟩ := storage raw read
    have same : raw.attempt = cursor.attempt := good.sameAttempt
    rw [same, att] at covered
    have advance : p.cursor.attempt = cursor.attempt ∧ p.cursor.source = cursor.source ∧
        p.cursor.terminal = cursor.terminal.or raw.terminal := by
      exact ⟨congrArg EvaluationPages.Cursor.attempt advanced,
        congrArg EvaluationPages.Cursor.source advanced,
        congrArg EvaluationPages.Cursor.terminal advanced⟩
    refine ⟨.step calls active ok, advance.1.trans att, advance.2.1.trans src,
      ⟨previous.resumed, ?_⟩, ?_⟩
    · intro entry mem
      rcases List.mem_append.mp mem with old | fresh
      · exact previous.recorded entry old
      rw [exactRows] at fresh
      obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp fresh
      have row := List.prefix_iff_getElem?.mp slice i (by simpa using inside)
      rw [List.getElem?_drop, List.getElem_map, good.sameStart] at row
      refine ⟨snap, covered, ?_⟩
      have pos : raw.reports.toList[i].ordinal = (Poll.position cursor).ordinal + i := by
        rw [Array.getElem_toList]
        exact good.contiguous ⟨i, by simpa using inside⟩
      rw [pos]
      exact row
    · unfold CoveredMarker
      rw [advance.2.2]
      cases h : cursor.terminal with
      | none => exact fun seen => ⟨snap, covered, sealed seen⟩
      | some old =>
        obtain ⟨prior, bound, eq⟩ := known (by simp [h])
        exact fun _ => ⟨prior, bound, eq.trans h⟩

/-- Retries and idle reads do not consume ordinals. Account for every
physical row, including repeated bytes and non-job records. -/
public theorem Reads.positions (reads : Reads state first initial reports last final) :
    last.received.toList = first.received.toList ++ reports.map (·.report) ∧
    last.next = first.next + reports.length := by
  have calls : Poll.Calls first initial reports last final := by
    induction reads with
    | start => exact .start
    | between _ ran ih => exact .between ih ran
    | retry _ cut ih => exact .retry ih cut
    | step _ active ok _ ih => exact .step ih active ok
  exact ⟨calls.positions.1, calls.positions.2.1⟩

/-- A fresh begin protects the initial cursor even when neither process
has seen a report or a seal. -/
public theorem Writes.origin {result : Option ByteArray}
    (writes : Writes state store attempt source start written result stop) :
    ProtectedReplay state (Cursor.initial attempt source) [] := by
  suffices bound : Covered state attempt ⟨source, [], none⟩ from
    ⟨⟨_, bound, rfl, List.prefix_rfl⟩, by simp⟩
  induction writes with
  | begin _ bound => exact bound
  | append _ _ _ _ ih | finish _ _ _ _ ih | lost _ _ ih | between _ _ ih => exact ih

/-- Compare independent IO histories at a common protection cut. Each
side may lag the other. Having observed both completions, one knows the
same ordered bytes and outcome on both sides. This is about physical
rows before any interpretation, filtering or consumer callback. -/
public theorem prefixes {result : Option ByteArray}
    (writes : Writes state store attempt source start written result stop)
    (reads : Reads state (Cursor.initial attempt source) initial reports last final)
    (served : Served state attempt later) :
    later.source = source ∧ written <+: later.rows ∧ last.received.toList <+: later.rows ∧
    (written <+: last.received.toList ∨ last.received.toList <+: written) ∧
    ∀ a b, result = some a → last.outcome = some b →
      written = last.received.toList ∧ a = b := by
  obtain ⟨calls, _, _, recorded, marker⟩ := reads.replay writes.origin (by
    simp [CoveredMarker, Cursor.initial])
  obtain ⟨identity, produced, sealed⟩ := writes.prefix served
  have consumed := (replay_prefix calls recorded served).2
  refine ⟨identity, produced, consumed, List.prefix_or_prefix_of_prefix produced consumed, ?_⟩
  intro a b done finished
  have seen : last.terminal.isSome := by
    cases eq : last.terminal <;> simp [Cursor.outcome, Cursor.completedMarker, eq] at finished ⊢
  obtain ⟨allWritten, producer⟩ := sealed a done
  obtain ⟨allRead, consumer⟩ := replay_complete calls recorded finished (marker seen) served
  exact ⟨allWritten.trans allRead.symm, Option.some.inj (producer.symm.trans consumer)⟩

section
set_option experimental.vcgen true

/-- Even from an empty consumer cursor the protected row can be visible
despite an append error and zero acknowledged rows.
This example describes the observations alone. -/
public theorem consumer_ahead (s : Token) :
    ∃ state, ∃ store : BytesStore, ∃ attempt source later last reports,
      store.append attempt 0 ByteArray.empty s = .error (IO.userError "reply lost") s ∧
      Writes state store attempt source s [] none s ∧
      Reads state (Cursor.initial attempt source) s reports last s ∧
      Served state attempt later ∧ last.next = 1 ∧ last.outcome = none := by
  let attempt : Attempt := ⟨1, 0⟩
  let source := ByteArray.empty
  let snap : Snapshot := ⟨source, [source], none⟩
  let state : State Entry := ⟨⟨1, log attempt snap⟩, log attempt snap, List.prefix_rfl⟩
  let raw : Page ByteArray ByteArray ByteArray :=
    ⟨attempt, source, 0, #[⟨0, source⟩], none⟩
  let store : BytesStore := ⟨fun _ _ => pure .created,
    fun _ _ _ => throw (IO.userError "reply lost"), fun _ _ => pure .unknown,
    ⟨fun _ _ _ => pure (.page raw)⟩⟩
  let p : Progress ByteArray ByteArray ByteArray :=
    ⟨⟨attempt, source, #[source], none⟩, raw.reports⟩
  have hr : store.reader.readPage attempt 0 1 s = .ok (.page raw) s := by
    apply Triple.ok_of
    vcgen
  have hf : pollFresh store.reader attempt source 0 none 1 s = .ok (.ok raw) s := by
    unfold pollFresh
    simp only [show ((1 == 0) = true) = False by decide, ↓reduceIte]
    rw [EIO.bind_of_ok _ hr]
    apply Triple.ok_of
    vcgen
    cbv
  have ok : poll store.reader (Cursor.initial attempt source) 1 s = .ok (.ok p) s := by
    unfold poll
    simp only [show ((1 == 0) = true) = False by decide, ↓reduceIte,
      show (Cursor.initial (Report := ByteArray) (Outcome := ByteArray) attempt source).outcome.isSome = false by rfl,
      Bool.false_eq_true]
    change (pollFresh store.reader attempt source 0 none 1 >>= _) s = _
    rw [EIO.bind_of_ok _ hf]
    apply Triple.ok_of
    vcgen
    cbv
  have bound : Covered state attempt ⟨source, [], none⟩ := ⟨[.report source], rfl⟩
  refine ⟨state, store, attempt, source, snap, p.cursor, p.reports.toList,
    Triple.error_of (by vcgen),
    .lost (bytes := source) (cause := IO.userError "reply lost") (.begin (Triple.ok_of (by vcgen)) bound)
      (Triple.error_of (by vcgen)),
    .step .start rfl ok ?_, (served_iff (state := state) (attempt := attempt)
      (prior := snap) rfl).mpr ⟨rfl, List.prefix_rfl, fun _ => rfl⟩, rfl, rfl⟩
  intro page read
  have eq : ReadResult.page raw = .page page :=
    Triple.of_ok read (by vcgen; assumption)
  cases eq
  exact ⟨snap, List.prefix_rfl, rfl, List.prefix_rfl, fun _ => rfl⟩

end

end Hydra.Evaluator.Remote.PageHistory
