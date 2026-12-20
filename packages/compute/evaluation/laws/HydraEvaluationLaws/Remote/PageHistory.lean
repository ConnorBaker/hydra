module

public import HydraAuthority.AuthorityPromotion
public import HydraEvaluationApi.Journal
public import HydraEvaluationLaws.Remote.Poll
public import HydraEvaluationLaws.ReportReordering
public import HydraFoundationProof.WP
import all HydraAuthority.AuthorityPromotion
import all HydraEvaluationApi.Remote
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraIngestion.Remote

/-! Protected byte-journal snapshots, read/write prefix comparisons, and
delivered report inbox receipts. -/

namespace Hydra.Evaluator.Remote.PageHistory

open Hydra.AuthorityPromotion (State)
open Hydra.Protocol Hydra.WP Std.WP
open Journal

/-- One observation of an attempt. Its outcome, when present, seals all rows. -/
public structure Snapshot where
  /-- The retained input binding. -/
  source : ByteArray
  /-- Retained reports in ordinal order. -/
  rows : List ByteArray
  /-- The committed outcome in this observation, absent while open. -/
  outcome : Option ByteArray

/-- The seal count is the length of this snapshot, independent of page size. -/
@[expose] public def Snapshot.terminal (snap : Snapshot) : Option (Terminal ByteArray) :=
  snap.outcome.map fun outcome => ⟨snap.rows.length, outcome⟩

/-- The source and reports are applied at an eligible epoch above this cut. -/
@[expose] public def Applied (start : State ByteArray) (snap : Snapshot) : Prop :=
  ∃ finish epoch, Relation.ReflTransGen State.Step start finish ∧
    finish.CanServe epoch (snap.source :: snap.rows)

/-- The protected observations of one provisioned attempt, in commit order. -/
public inductive Entry where
  | bind (attempt : Attempt) (source : ByteArray)
  | report (bytes : ByteArray)
  | seal (marker : Terminal ByteArray)

/-- A sealed journal ends with its marker, even when it has no rows. -/
@[expose] public def log (attempt : Attempt) (snap : Snapshot) : List Entry :=
  .bind attempt snap.source :: (snap.rows.map Entry.report ++ snap.terminal.toList.map Entry.seal)

/-- A provisioned authority protected all the observations at this cut. -/
@[expose] public def Covered (state : State Entry) (attempt : Attempt) (snap : Snapshot) : Prop :=
  log attempt snap <+: state.protectedLog

/-- At an eligible serving epoch, a single applied snapshot above the cut. -/
@[expose] public def Served (state : State Entry) (attempt : Attempt) (snap : Snapshot) : Prop :=
  ∃ finish epoch, Relation.ReflTransGen State.Step state finish ∧
    finish.CanServe epoch (log attempt snap)

/-- Open prefixes may grow. A sealed attempt cannot gain or lose a report
or change its outcome. -/
public structure Extends (prior later : Snapshot) : Prop where
  source : later.source = prior.source
  rows : prior.rows <+: later.rows
  sealed : prior.outcome.isSome → later = prior

private def row : Entry → Option ByteArray
  | .report bytes => some bytes
  | _ => none

private def marker : Entry → Option (Terminal ByteArray)
  | .seal value => some value
  | _ => none

variable {state : State Entry} {attempt : Attempt} {prior later : Snapshot}

/-- Promotion preserves the whole protected observation. It imposes
no order between two independently served unprotected suffixes. -/
public theorem monotone (covered : Covered state attempt prior) (served : Served state attempt later) :
    Extends prior later := by
  obtain ⟨finish, epoch, steps, applied⟩ := served
  have pre := List.cons_prefix_cons.mp (List.IsPrefix.trans covered (State.served_prefix_of_steps steps applied))
  have source := (Entry.bind.inj pre.1).2.symm
  have rows : prior.rows <+: later.rows := by
    simpa [List.filterMap_map, Function.comp_def, row] using pre.2.filterMap row
  refine ⟨source, rows, ?_⟩
  have seals : prior.terminal.toList <+: later.terminal.toList := by
    simpa [List.filterMap_map, Function.comp_def, marker] using pre.2.filterMap marker
  cases prior with
  | mk src old terminal =>
    cases later with
    | mk actual new outcome =>
      cases terminal <;> cases outcome <;>
        simp [Snapshot.terminal] at rows source seals ⊢
      exact ⟨source, (rows.eq_of_length seals.1).symm, seals.2.symm⟩

/-- At an exact cut these conditions are also sufficient in the promotion
model. A permitted newer writer may carry any extension of an open prefix.
This does not promise physical availability of such a writer. -/
public theorem served_iff (exact : state.protectedLog = log attempt prior) :
    Served state attempt later ↔ Extends prior later := by
  refine ⟨monotone (by rw [Covered, exact]), fun ext => ?_⟩
  have allowed : state.protectedLog <+: log attempt later := by
    rw [exact]
    cases h : prior.outcome with
    | some => rw [ext.sealed (by simp [h])]
    | none =>
      obtain ⟨tail, rows⟩ := ext.rows
      simp [log, Snapshot.terminal, h, ← rows, ext.source, List.append_assoc]
  let candidate : Hydra.Semantics.FencedCell.Cell (List Entry) := ⟨state.writer.epoch + 1, log attempt later⟩
  exact ⟨_, candidate.epoch, .single (.promote state candidate ⟨Nat.lt_succ_self _, allowed⟩),
    rfl, allowed, List.prefix_rfl⟩

/-- Protecting only source and report bytes would admit a missing seal.
Protecting the terminal observation rules out that same reply. -/
public theorem missing_seal {bytes : State ByteArray}
    (covered : Covered state attempt prior) (done : prior.outcome.isSome)
    (applied : Applied bytes prior) :
    Applied bytes {prior with outcome := none} ∧
    ¬ Served state attempt {prior with outcome := none} := by
  refine ⟨applied, fun served => ?_⟩
  have eq := congrArg Snapshot.outcome ((monotone covered served).sealed done)
  simp [← eq] at done

/-- Deployment premise at one particular opening call. A successful page
has a witness at the requested authority and attempt, including the first
retained row if present and the marker visible at that snapshot. No guarantee
of delivery, producer progress or future service is required. -/
@[expose] public def Probe (state : State Entry) (reader : Journal.Reader ByteArray ByteArray ByteArray)
    (attempt : Attempt) (initial : World) : Prop :=
  ∀ page final, reader.readPage attempt 0 1 initial = .ok (.page page) final →
    ∃ snap, Served state attempt snap ∧ page.source = snap.source ∧
      page.reports.toList.map (·.report) = snap.rows.take 1 ∧ page.terminal = snap.terminal

/-- At a common cut, the resumed bytes and each subsequently accepted row
must be covered. Their witnessing snapshots may differ. -/
public structure ProtectedReplay (state : State Entry) (first : Cursor ByteArray ByteArray ByteArray)
    (rows : List (ReportAt ByteArray)) : Prop where
  resumed : ∃ snap, Covered state first.attempt snap ∧ snap.source = first.source ∧
    first.received.toList <+: snap.rows
  recorded : ∀ entry ∈ rows, ∃ snap, Covered state first.attempt snap ∧
    snap.rows[entry.ordinal]? = some entry.report

variable {first last : Cursor ByteArray ByteArray ByteArray} {initial final : World}
  {rows : List (ReportAt ByteArray)}

/-- A finite replay, including a retry after an interrupted poll, retains an
ordered prefix of every later served snapshot. No seal is necessary. -/
public theorem replay_prefix (calls : Poll.Calls first initial rows last final)
    (protectedRows : ProtectedReplay state first rows)
    (served : Served state first.attempt later) :
    later.source = first.source ∧ last.received.toList <+: later.rows := by
  obtain ⟨_, prior, source, retained⟩ := protectedRows.resumed
  have grows := monotone prior served
  refine ⟨grows.source.trans source, (calls.prefix_iff _).mpr ⟨retained.trans grows.rows, fun entry mem => ?_⟩⟩
  obtain ⟨_, protectedAt, stored⟩ := protectedRows.recorded entry mem
  obtain ⟨inside, equal⟩ := List.getElem?_eq_some_iff.mp stored
  exact (List.prefix_iff_getElem?.mp (monotone protectedAt served).rows _ inside).trans (congrArg some equal)

/-- Completion additionally requires protection of the marker seen by
the poller, which may come from a different call than the final row. -/
public theorem replay_complete {outcome : ByteArray}
    (calls : Poll.Calls first initial rows last final)
    (protectedRows : ProtectedReplay state first rows)
    (done : last.outcome = some outcome)
    (marker : ∃ snap, Covered state first.attempt snap ∧ snap.terminal = last.terminal)
    (served : Served state first.attempt later) :
    last.received.toList = later.rows ∧ later.outcome = some outcome := by
  obtain ⟨snap, protectedAt, exact⟩ := marker
  have preserved := (replay_prefix calls protectedRows served).2
  cases seen : last.terminal with
  | none => simp [Cursor.outcome, Cursor.completedMarker, seen] at done
  | some value =>
    rw [seen] at exact
    obtain ⟨result, yes, rfl⟩ := Option.map_eq_some_iff.mp exact
    have equal := (monotone protectedAt served).sealed (by simp [yes])
    subst later
    simp [Cursor.outcome, Cursor.completedMarker, seen] at done
    exact ⟨preserved.eq_of_length (by simpa [Cursor.next] using done.1.symm), yes.trans (congrArg some done.2)⟩

section JournalPrefix

local notation "BytesCursor" => Cursor ByteArray ByteArray ByteArray
local notation "BytesStore" => Store ByteArray ByteArray ByteArray

/-- A finite sequence of store observations from a fresh begin. Only
acknowledgements of the next ordinal count. An uncertain append can be
retried at that position by a store client. Capture itself stops on
an append error. Intervening work need not be observed. -/
public inductive Writes (state : State Entry) (store : BytesStore) (attempt : Attempt)
    (source : ByteArray) (initial : World) : List ByteArray → Option ByteArray → World → Prop where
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

variable {store : BytesStore} {source : ByteArray} {start stop : World} {written : List ByteArray}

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
    refine ⟨ih.1, ih.2.1, fun answer matchAnswer => ?_⟩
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
public inductive Reads (state : State Entry) (first : BytesCursor) (initial : World) :
    List (ReportAt ByteArray) → BytesCursor → World → Prop where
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

variable {first last : BytesCursor} {reports : List (ReportAt ByteArray)}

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
    rw [good.sameAttempt, show (Poll.position cursor).attempt = first.attempt from att] at covered
    have advance : p.cursor.attempt = cursor.attempt ∧ p.cursor.source = cursor.source ∧
        p.cursor.terminal = cursor.terminal.or raw.terminal :=
      ⟨congrArg EvaluationPages.Cursor.attempt advanced,
        congrArg EvaluationPages.Cursor.source advanced,
        congrArg EvaluationPages.Cursor.terminal advanced⟩
    refine ⟨.step calls active ok, advance.1.trans att, advance.2.1.trans src,
      ⟨previous.resumed, fun entry mem => ?_⟩, ?_⟩
    · rcases List.mem_append.mp mem with old | fresh
      · exact previous.recorded entry old
      rw [exactRows] at fresh
      obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp fresh
      have row := List.prefix_iff_getElem?.mp slice i (by simpa using inside)
      rw [List.getElem?_drop, List.getElem_map, good.sameStart] at row
      refine ⟨snap, covered, ?_⟩
      have pos : raw.reports.toList[i].ordinal = (Poll.position cursor).ordinal + i := by
        rw [Array.getElem_toList]; exact good.contiguous ⟨i, by simpa using inside⟩
      rwa [pos]
    · unfold CoveredMarker; rw [advance.2.2]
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
    induction reads
    · exact .start
    · exact .step ‹_› ‹_› ‹_›
    · exact .retry ‹_› ‹_›
    · exact .between ‹_› ‹_›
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
  obtain ⟨calls, _, _, recorded, marker⟩ := reads.replay writes.origin (by simp [CoveredMarker, Cursor.initial])
  obtain ⟨identity, produced, sealed⟩ := writes.prefix served
  have consumed := (replay_prefix calls recorded served).2
  refine ⟨identity, produced, consumed, List.prefix_or_prefix_of_prefix produced consumed, fun a b done finished => ?_⟩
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
public theorem consumer_ahead (s : World) :
    ∃ state, ∃ store : BytesStore, ∃ attempt source later last reports,
      store.append attempt 0 ByteArray.empty s = .error (IO.userError "reply lost") s ∧
      Writes state store attempt source s [] none s ∧
      Reads state (Cursor.initial attempt source) s reports last s ∧
      Served state attempt later ∧ last.next = 1 ∧ last.outcome = none := by
  let attempt : Attempt := ⟨1, 0⟩
  let source := ByteArray.empty
  let snap : Snapshot := ⟨source, [source], none⟩
  let state : State Entry := ⟨⟨1, log attempt snap⟩, log attempt snap, List.prefix_rfl⟩
  let raw : Page ByteArray ByteArray ByteArray := ⟨attempt, source, 0, #[⟨0, source⟩], none⟩
  let store : BytesStore := ⟨fun _ _ => pure .created,
    fun _ _ _ => throw (IO.userError "reply lost"), fun _ _ => pure .unknown,
    ⟨fun _ _ _ => pure (.page raw)⟩⟩
  let p : Progress ByteArray ByteArray ByteArray := ⟨⟨attempt, source, #[source], none⟩, raw.reports⟩
  have ok : poll store.reader (Cursor.initial attempt source) 1 s = .ok (.ok p) s := by
    apply Triple.ok_of; unfold poll pollFresh; vcgen <;> cbv at * <;> cases ‹Except.ok _ = _›
    simp [received, p, Cursor.initial, raw, source]
  have bound : Covered state attempt ⟨source, [], none⟩ := ⟨[.report source], rfl⟩
  refine ⟨state, store, attempt, source, snap, p.cursor, p.reports.toList,
    Triple.error_of (by vcgen),
    .lost (bytes := source) (cause := IO.userError "reply lost") (.begin (Triple.ok_of (by vcgen)) bound)
      (Triple.error_of (by vcgen)),
    .step .start rfl ok (fun page read => ?_),
    (served_iff (state := state) (attempt := attempt) (prior := snap) rfl).mpr
      ⟨rfl, List.prefix_rfl, fun _ => rfl⟩, rfl, rfl⟩
  have eq : ReadResult.page raw = .page page := Triple.of_ok read (by vcgen; assumption)
  cases eq
  exact ⟨snap, List.prefix_rfl, rfl, List.prefix_rfl, fun _ => rfl⟩

end

end JournalPrefix

section Inbox

open ReportDelivery (Event State)
open ReportStream (EndMarker)

variable {N J D : Type}

/-- A supplied attribution to a fresh poll of this attempt. Earlier calls
may include failures. Only the last poll supplies events, even if the
cursor already retains more reports. -/
@[expose] public def Receipt (cut : Hydra.AuthorityPromotion.State Entry) (attempt : Attempt)
    (interpret : ByteArray → (N × Except D J)) (event : Event N J D ByteArray) : Prop :=
  ∃ (first : Cursor ByteArray ByteArray ByteArray), ∃ initial rows cursor s t limit reader p,
    first.attempt = attempt ∧
    ProtectedReplay cut first [] ∧ CoveredMarker cut first.attempt first ∧
    Reads cut first initial rows cursor s ∧ cursor.outcome = none ∧
    poll reader cursor limit s = .ok (.ok p) t ∧
    (∀ raw, reader.readPage cursor.attempt cursor.next limit s = .ok (.page raw) t →
      CoveredPage cut raw) ∧ event ∈ p.delivery interpret

variable {cut : Hydra.AuthorityPromotion.State Entry} {attempt : Attempt}
  {interpret : ByteArray → (N × Except D J)} {later : Snapshot} {event : Event N J D ByteArray}

/-- Match a delivered report to its protected ordinal or a drained marker
to the served seal. The marker supplies no independent name coverage. -/
public theorem Receipt.observed (receipt : Receipt cut attempt interpret event)
    (served : Served cut attempt later) :
    match event with
    | .report i n a => later.rows[i]?.map interpret = some (n, a)
    | .ended m => later.outcome = some m.terminal ∧
        m.reportCount = later.rows.length ∧ m.certificate = none := by
  obtain ⟨first, initial, rows, cursor, s, t, limit, reader, p, rfl, prior, known,
    history, active, ok, storage, delivered⟩ := receipt
  obtain ⟨calls, _, _, covered, marker⟩ := (history.step active ok storage).replay prior known
  unfold Progress.delivery at delivered
  rcases List.mem_append.mp delivered with row | tail
  · obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp row
    simp [((calls.prefix_iff _).mp (replay_prefix calls covered served).2).2 entry (List.mem_append_right _ mem)]
  · obtain ⟨m, done, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp tail)
    have finished : p.cursor.outcome = some m.outcome := by simp [Cursor.outcome, done]
    have kept : p.cursor.terminal = some m := (Option.filter_eq_some_iff.mp done).1
    obtain ⟨allRows, answer⟩ := replay_complete calls covered finished (marker (by simp [kept])) served
    exact ⟨answer, (eq_of_beq (Option.filter_eq_some_iff.mp done).2).trans (by simp [← allRows, Cursor.next]), rfl⟩

private theorem indexed (values : List (N × Except D J)) :
    ∃ table : Std.HashMap Nat (N × Except D J), ∀ i : Nat, table[i]? = values[i]? := by
  induction values using List.reverseRecOn with
  | nil => exact ⟨∅, by simp⟩
  | append_singleton xs x ih =>
    obtain ⟨table, correct⟩ := ih
    refine ⟨table.insert xs.length x, fun i => ?_⟩
    rw [Std.HashMap.getElem?_insert, correct]
    grind [List.getElem?_append_left, List.getElem?_append_right]

/-- Construct a compatible inbox from one served journal. Name agreement
is independent of protection of the raw bytes at their ordinals. -/
public theorem Receipt.witnesses {events : List (Event N J D ByteArray)}
    (receipts : ∀ e ∈ events, Receipt cut attempt interpret e)
    (served : Served cut attempt later)
    (consistent : ∀ x ∈ later.rows, ∀ y ∈ later.rows,
      (interpret x).1 = (interpret y).1 → (interpret x).2 = (interpret y).2) :
    ∃ w, State.Witnesses w events := by
  obtain ⟨table, lookup⟩ := indexed (later.rows.map interpret)
  simp only [List.getElem?_map] at lookup
  have agrees : ∀ (i j : Nat) n a b,
      table[i]? = some (n, a) → table[j]? = some (n, b) → a = b := by
    intro i j n a b first second
    rw [lookup] at first second
    obtain ⟨x, left, hx⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨y, right, hy⟩ := Option.map_eq_some_iff.mp second
    simpa only [hx, hy] using consistent x (List.mem_of_getElem? left) y
      (List.mem_of_getElem? right) (by rw [hx, hy])
  refine ⟨⟨⟨table, agrees⟩, later.outcome.map fun o => ⟨later.rows.length, o, none⟩⟩, ?_, ?_⟩
  · intro e mem
    have seen := (receipts e mem).observed served
    cases e with
    | report i n a => exact (lookup i).trans seen
    | ended m => obtain ⟨done, count, cert⟩ := seen; simp [State.Retains, done, ← count, ← cert]
  · intro m i n a finished reported
    have count := ((receipts _ finished).observed served).2.1
    obtain ⟨_, pos, _⟩ := Option.map_eq_some_iff.mp ((receipts _ reported).observed served)
    rw [count]; exact (List.getElem?_eq_some_iff.mp pos).choose

/-- Starting empty, the inbox retains exactly the delivered events.
Reordering, replay and partial delivery are allowed. Readiness counts
distinct positions and requires delivery of the seal itself. -/
public theorem Receipt.accounted [DecidableEq N] [DecidableEq J] [DecidableEq D]
    {events : List (Event N J D ByteArray)}
    (receipts : ∀ e ∈ events, Receipt cut attempt interpret e)
    (served : Served cut attempt later)
    (consistent : ∀ x ∈ later.rows, ∀ y ∈ later.rows,
      (interpret x).1 = (interpret y).1 → (interpret x).2 = (interpret y).2) :
    (∀ e, State.Retains (State.initial.run events) e ↔ e ∈ events) ∧
    ∀ m, (State.initial.run events).ready = some m ↔
      .ended m ∈ events ∧ ∀ i < later.rows.length, ∃ n a, .report i n a ∈ events := by
  obtain ⟨w, compatible⟩ := Receipt.witnesses receipts served consistent
  refine ⟨State.retains_iff_mem compatible, fun m => ?_⟩
  rw [State.ready_iff_all_positions compatible]
  by_cases arrived : Event.ended m ∈ events
  · rw [((receipts _ arrived).observed served).2.1]
  · simp [arrived]

section
set_option experimental.vcgen true

/-- A resumed poll completes from an earlier seal and one markerless
row. Delivering its last report twice to an empty inbox still misses the
first position. Delivering both positions in reverse order succeeds. -/
public theorem duplicate_gap (s : World) :
    let b := ByteArray.empty
    let interpret : ByteArray → Unit × Except Unit Unit := fun _ => ((), .ok ())
    let row (i : Nat) := Event.report (Terminal := ByteArray) i () (interpret b).2
    let m : EndMarker Unit ByteArray := ⟨2, b, none⟩
    let full := [.ended m, row 1, row 0]
    let gap := [.ended m, row 1, row 1]
    ∃ cut attempt reader p q,
      Served cut attempt ⟨b, [b, b], some b⟩ ∧
      poll reader (Cursor.initial attempt b) 1 s = .ok (.ok p) s ∧
      p.cursor.outcome = none ∧ p.delivery interpret = [row 0] ∧
      poll reader p.cursor 1 s = .ok (.ok q) s ∧
      q.cursor.outcome = some b ∧ q.delivery interpret = [row 1, .ended m] ∧
      (∀ e ∈ full, Receipt cut attempt interpret e) ∧
      (∀ e ∈ gap, Receipt cut attempt interpret e) ∧
      (State.initial.run full).ready = some m ∧ (State.initial.run gap).ready ≠ some m := by
  intro b interpret row m full gap
  let attempt : Attempt := ⟨1, 0⟩
  let snap : Snapshot := ⟨b, [b, b], some b⟩
  let state : Hydra.AuthorityPromotion.State Entry := ⟨⟨1, log attempt snap⟩, log attempt snap, List.prefix_rfl⟩
  let page (n : Nat) : Journal.Page ByteArray ByteArray ByteArray :=
    ⟨attempt, b, n, #[⟨n, b⟩], if n = 0 then some ⟨2, b⟩ else none⟩
  let reader : Journal.Reader ByteArray ByteArray ByteArray := ⟨fun _ n _ => pure (.page (page n))⟩
  let start := Cursor.initial (Report := ByteArray) (Outcome := ByteArray) attempt b
  let p : Progress ByteArray ByteArray ByteArray := ⟨⟨attempt, b, #[b], some ⟨2, b⟩⟩, (page 0).reports⟩
  let q : Progress ByteArray ByteArray ByteArray := ⟨⟨attempt, b, #[b, b], some ⟨2, b⟩⟩, (page 1).reports⟩
  have ⟨first, next⟩ :
      poll reader start 1 s = .ok (.ok p) s ∧ poll reader p.cursor 1 s = .ok (.ok q) s := by
    constructor <;>
    · apply Triple.ok_of; unfold poll pollFresh; vcgen <;> cbv at * <;>
        first | cases ‹_ = Except.error _› | (cases ‹_ = Except.ok _›; simp +zetaDelta [Cursor.initial])
  have served : Served state attempt snap := (served_iff (prior := snap) rfl).mpr ⟨rfl, List.prefix_rfl, fun _ => rfl⟩
  have a : ProtectedReplay state start [] := ⟨⟨snap, List.prefix_rfl, rfl, List.nil_prefix⟩, by simp⟩
  have c : ProtectedReplay state p.cursor [] := ⟨⟨snap, List.prefix_rfl, rfl, ⟨[b], rfl⟩⟩, by simp⟩
  have zero : Receipt state attempt interpret (row 0) := by
    refine ⟨start, s, [], start, s, s, 1, reader, p, rfl, a, by simp [CoveredMarker, start, Cursor.initial],
      .start, rfl, first, fun raw read => ?_, .head _⟩
    cases (EIO.pure_ok read).1
    exact ⟨snap, List.prefix_rfl, rfl, ⟨[b], rfl⟩, fun _ => rfl⟩
  have tail : ∀ e ∈ [row 1, .ended m], Receipt state attempt interpret e := by
    intro e mem
    refine ⟨p.cursor, s, [], p.cursor, s, s, 1, reader, q, rfl, c,
      fun _ => ⟨snap, List.prefix_rfl, rfl⟩, .start, rfl, next, fun raw read => ?_, mem⟩
    cases (EIO.pure_ok read).1
    exact ⟨snap, List.prefix_rfl, rfl, List.prefix_rfl, by simp [page, p, Cursor.next]⟩
  have entire : ∀ e ∈ full, Receipt state attempt interpret e := by
    simp [full, zero, tail _ (.head _), tail _ (.tail _ (.head _))]
  have lost : ∀ e ∈ gap, Receipt state attempt interpret e := by
    simp [gap, tail _ (.head _), tail _ (.tail _ (.head _))]
  refine ⟨state, attempt, reader, p, q, served, first, rfl, rfl, next, rfl, rfl, entire, lost, ?_, ?_⟩
  · apply ((Receipt.accounted entire served (by intros; rfl)).2 m).mpr
    refine ⟨.head _, fun i inside => ⟨(), .ok (), ?_⟩⟩
    change i < 2 at inside
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [full, row, interpret]
  · intro ready
    obtain ⟨_, _, mem⟩ := (((Receipt.accounted lost served (by intros; rfl)).2 m).mp ready).2 0 (by decide)
    simp [gap, row] at mem

end

end Inbox

end Hydra.Evaluator.Remote.PageHistory
