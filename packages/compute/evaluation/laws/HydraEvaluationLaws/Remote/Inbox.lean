module

public import HydraEvaluationLaws.Remote.JournalPrefix
public import HydraEvaluationLaws.ReportReordering
import all HydraIngestion.Remote
import all HydraEvaluationApi.Remote
import all HydraEvaluationSession.Protocol.EvaluationPages
import HydraFoundationProof.WP

/-! Match an inbox observation to the delivery list of a successful poll.
A recovered checkpoint need not describe the receiving inbox. -/

namespace Hydra.Evaluator.Remote.PageHistory

open Journal (Attempt)
open ReportDelivery (Event State)
open ReportStream (EndMarker)
open Hydra.WP Std.WP

variable {N J D : Type}

/-- A supplied attribution to a fresh poll of this attempt. Earlier calls
may include failures. Only the last poll supplies events, even if the
cursor already retains more reports. -/
public def Receipt (cut : Hydra.AuthorityPromotion.State Entry) (attempt : Attempt)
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
    have seen := ((calls.prefix_iff _).mp (replay_prefix calls covered served).2).2
      entry (List.mem_append_right _ mem)
    simp [seen]
  · obtain ⟨m, done, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp tail)
    have finished : p.cursor.outcome = some m.outcome := by simp [Cursor.outcome, done]
    have kept : p.cursor.terminal = some m := (Option.filter_eq_some_iff.mp done).1
    obtain ⟨allRows, answer⟩ := replay_complete calls covered finished
      (marker (by simp [kept])) served
    have count := (Option.filter_eq_some_iff.mp done).2
    exact ⟨answer, (eq_of_beq count).trans (by simp [← allRows, Cursor.next]), rfl⟩

private theorem indexed (values : List (N × Except D J)) :
    ∃ table : Std.HashMap Nat (N × Except D J), ∀ i : Nat, table[i]? = values[i]? := by
  induction values using List.reverseRecOn with
  | nil => exact ⟨∅, by simp⟩
  | append_singleton xs x ih =>
    obtain ⟨table, correct⟩ := ih
    refine ⟨table.insert xs.length x, fun i => ?_⟩
    rw [Std.HashMap.getElem?_insert, correct]
    by_cases before : i < xs.length
    · simp [List.getElem?_append_left before, Nat.ne_of_gt before]
    rw [List.getElem?_append_right (by omega)]
    by_cases same : xs.length = i
    · simp [same]
    simp [same, List.getElem?_eq_none (show xs.length ≤ i by omega),
      List.getElem?_eq_none (show [x].length ≤ i - xs.length by simp; omega)]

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
    | ended m =>
      obtain ⟨done, count, cert⟩ := seen
      simp [State.Retains, done, ← count, ← cert]
  · intro m i n a finished reported
    have count := ((receipts _ finished).observed served).2.1
    obtain ⟨_, pos, _⟩ := Option.map_eq_some_iff.mp ((receipts _ reported).observed served)
    rw [count]
    exact (List.getElem?_eq_some_iff.mp pos).choose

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
public theorem duplicate_gap (s : ST.Internal.Void IO.RealWorld) :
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
  let state : Hydra.AuthorityPromotion.State Entry :=
    ⟨⟨1, log attempt snap⟩, log attempt snap, List.prefix_rfl⟩
  let page (n : Nat) : Journal.Page ByteArray ByteArray ByteArray :=
    ⟨attempt, b, n, #[⟨n, b⟩], if n = 0 then some ⟨2, b⟩ else none⟩
  let reader : Journal.Reader ByteArray ByteArray ByteArray :=
    ⟨fun _ n _ => pure (.page (page n))⟩
  let start := Cursor.initial (Report := ByteArray) (Outcome := ByteArray) attempt b
  let p : Progress ByteArray ByteArray ByteArray :=
    ⟨⟨attempt, b, #[b], some ⟨2, b⟩⟩, (page 0).reports⟩
  let q : Progress ByteArray ByteArray ByteArray :=
    ⟨⟨attempt, b, #[b, b], some ⟨2, b⟩⟩, (page 1).reports⟩
  have hr1 : reader.readPage attempt 0 1 s = .ok (.page (page 0)) s := by
    apply Triple.ok_of
    vcgen
  have hf1 : pollFresh reader attempt b 0 none 1 s = .ok (.ok (page 0)) s := by
    unfold pollFresh
    simp only [show ((1 == 0) = true) = False by decide, ↓reduceIte]
    rw [EIO.bind_of_ok _ hr1]
    apply Triple.ok_of
    vcgen
    cbv
  have first : poll reader start 1 s = .ok (.ok p) s := by
    unfold poll
    simp only [show ((1 == 0) = true) = False by decide, ↓reduceIte,
      show start.outcome.isSome = false by rfl, Bool.false_eq_true]
    change (pollFresh reader attempt b 0 none 1 >>= _) s = _
    rw [EIO.bind_of_ok _ hf1]
    apply Triple.ok_of
    vcgen
    cbv
  have hr2 : reader.readPage attempt 1 1 s = .ok (.page (page 1)) s := by
    apply Triple.ok_of
    vcgen
  have hf2 : pollFresh reader attempt b 1 (some ⟨2, b⟩) 1 s =
      .ok (.ok { page 1 with terminal := some ⟨2, b⟩ }) s := by
    unfold pollFresh
    simp only [show ((1 == 0) = true) = False by decide, ↓reduceIte]
    rw [EIO.bind_of_ok _ hr2]
    apply Triple.ok_of
    vcgen
    cbv
  have next : poll reader p.cursor 1 s = .ok (.ok q) s := by
    unfold poll
    simp only [show ((1 == 0) = true) = False by decide, ↓reduceIte,
      show p.cursor.outcome.isSome = false by rfl, Bool.false_eq_true]
    change (pollFresh reader attempt b 1 (some ⟨2, b⟩) 1 >>= _) s = _
    rw [EIO.bind_of_ok _ hf2]
    apply Triple.ok_of
    vcgen
    cbv
  have served : Served state attempt snap :=
    (served_iff (prior := snap) rfl).mpr ⟨rfl, List.prefix_rfl, fun _ => rfl⟩
  have a : ProtectedReplay state start [] :=
    ⟨⟨snap, List.prefix_rfl, rfl, List.nil_prefix⟩, by simp⟩
  have c : ProtectedReplay state p.cursor [] :=
    ⟨⟨snap, List.prefix_rfl, rfl, ⟨[b], rfl⟩⟩, by simp⟩
  have zero : Receipt state attempt interpret (row 0) := by
    refine ⟨start, s, [], start, s, s, 1, reader, p, rfl, a, ?_, .start, rfl, first, ?_, .head _⟩
    · simp [CoveredMarker, start, Cursor.initial]
    intro raw read
    have eq : Journal.ReadResult.page (page 0) = .page raw :=
      Triple.of_ok read (by vcgen; assumption)
    cases eq
    exact ⟨snap, List.prefix_rfl, rfl, ⟨[b], rfl⟩, fun _ => rfl⟩
  have tail : ∀ e ∈ [row 1, .ended m], Receipt state attempt interpret e := by
    intro e mem
    refine ⟨p.cursor, s, [], p.cursor, s, s, 1, reader, q, rfl, c,
      fun _ => ⟨snap, List.prefix_rfl, rfl⟩, .start, rfl, next, ?_, mem⟩
    intro raw read
    have eq : Journal.ReadResult.page (page 1) = .page raw :=
      Triple.of_ok read (by vcgen; assumption)
    cases eq
    exact ⟨snap, List.prefix_rfl, rfl, List.prefix_rfl, by simp [page]⟩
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
    obtain ⟨n, ans, mem⟩ := (((Receipt.accounted lost served (by intros; rfl)).2 m).mp ready).2 0
      (by decide)
    simp [gap, row] at mem

end

end Hydra.Evaluator.Remote.PageHistory
