module

public import HydraQueueSQLite.DurableQueue
public import HydraPlacementLaws.Visits
import all HydraQueueSQLite.DurableQueue
import all HydraPlanning.Planning
import Std.Data.HashSet.Lemmas
import HydraFoundationProof.WP

/-! Local registration pages before grant. The observed revisions must
belong to a single ledger and fixed source roster. Policy, budget and later
service at the authority are independent of cursor rotation. -/

namespace Hydra.Controller.DurableQueue.RegistrationService

open Hydra.Scheduler Visits
open Hydra.WP Std.WP

local notation "Entry" => LiveAdmission.Work UInt64 UInt64 String

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : World) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem discard_ok {α : Type} {x : IO α} {s t : World} :
    (discard x) s = .ok () t ↔ ∃ a, x s = .ok a t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, hx⟩
    apply Triple.ok_of
    vcgen <;> grind

end

/-- Call the SQLite scheduler's local page completion callback. -/
public def submit (cursor : WindowCursor) (opened : PagePosition) (row : Option Entry)
    (snapshot : Snapshot) : IO Unit :=
  advancePage ⟨cursor, opened, row.toArray⟩ snapshot false none

/-- Key recorded after local consideration of zero or one row. -/
public def last (row : Option Entry) : UInt64 :=
  (row.map (·.key.request)).getD 0

private theorem foldl_last (xs : Array Entry) :
    xs.foldl (fun _ row => row.key.request) 0 = (xs.back?.map (·.key.request)).getD 0 := by
  rw [← Array.foldl_toList, Array.back?, ← Array.length_toList]
  cases h : xs.toList using List.reverseRecOn with
  | nil => simp [← Array.getElem?_toList, h]
  | append_singleton ys y => simp [List.foldl_append, ← Array.getElem?_toList, h]

/-- Local consideration records the last fetched key even when the
snapshot contains no offers. An empty source records zero. -/
public theorem local_eq (p : RegistrationPage) (s : Snapshot) :
    advancePage p s false none = discard (p.cursor.advance
      (Lean.toJson (p.position.advance (last p.work.back?))).compress) := by
  simp [last, advancePage, ← Array.forIn_toList, foldl_last]

/-- One local page attempts exactly the comparison on this encoded marker.
The scheduler ignores the returned boolean. -/
public theorem submit_eq (cursor : WindowCursor) (opened : PagePosition) (row : Option Entry)
    (snapshot : Snapshot) :
    submit cursor opened row snapshot =
      discard (cursor.advance (Lean.toJson (opened.advance (last row))).compress) := by
  cases row <;> simp [submit, advancePage, last]

/-- A local callback projected to its decoded position and last source row. -/
public structure Frame where
  /-- Anchor, cuts and source decoded at this revision. -/
  position : PagePosition
  /-- The cursor associated with this read. -/
  cursor : WindowCursor
  /-- Last request returned by the active source when refreshing the cut. -/
  latest : UInt64
  /-- Last registration, absent on an empty page. -/
  row : Option Entry
  /-- Original first-fit input for this registration turn. -/
  snapshot : Snapshot

namespace Frame

/-- Missing cut arrays in legacy cursors mean zero at every source. -/
public def cuts (f : Frame) : Array UInt64 :=
  f.position.through.getD (Array.replicate f.position.after.size 0)

/-- Database read bounds, exclusive below and inclusive above. -/
public def bounds (f : Frame) : UInt64 × UInt64 :=
  registrationBounds f.position.after[f.position.nextSource]! f.cuts[f.position.nextSource]! f.latest

/-- Marker after opening this round and consuming the local page. -/
public def marker (f : Frame) : PagePosition :=
  (f.position.openAt f.cuts f.bounds.2).advance (last f.row)

/-- The callback attempts precisely the new marker, including rotation
on an empty page. -/
public theorem attempts (f : Frame) :
    submit f.cursor (f.position.openAt f.cuts f.bounds.2) f.row f.snapshot =
      discard (f.cursor.advance (Lean.toJson f.marker).compress) :=
  submit_eq _ _ _ _

end Frame

/-- Finite prefix of winning comparisons for a fixed roster. -/
public structure Wins (n limit : Nat) (frames : Nat → Frame) : Prop where
  /-- Time starts at a turn of the first source. -/
  initial : (frames 0).position.nextSource = 0
  /-- The width counts n evaluation scopes and one realization source. -/
  width : ∀ m ≤ limit, (frames m).position.after.size = n+1
  /-- Retained cuts have the configured size. -/
  sized : ∀ m ≤ limit, (frames m).cuts.size = n+1
  /-- Decode the position from this revision, including the fresh initial cursor. -/
  decoded : ∀ m ≤ limit, match (frames m).cursor.after with
    | none => (frames m).position = ⟨0, Array.replicate (n+1) 0, none⟩
    | some text => (Lean.Json.parse text >>= Lean.fromJson?) = .ok (frames m).position
  /-- The comparison returned true on this observed cursor and marker. -/
  won : ∀ m < limit, ∃ s t, (frames m).cursor.advance
    (Lean.toJson (frames m).marker).compress s = .ok true t
  /-- Reopening through the same ledger preserves the submitted state. -/
  restored : ∀ m < limit, (frames (m+1)).position = (frames m).marker

variable {n limit : Nat} {frames : Nat → Frame}

/-- Count winning revisions across all sources, including empty ones. -/
public theorem Wins.rotation (history : Wins n limit frames) (m : Nat) (hm : m ≤ limit) :
    (frames m).position.nextSource = m % (n+1) := by
  induction m with
  | zero => simpa using history.initial
  | succ m ih =>
    rw [history.restored m hm]
    simp only [Frame.marker, PagePosition.advance, PagePosition.openAt, history.width m (by omega),
      ih (by omega), Nat.mod_add_mod]

private theorem Wins.miss (history : Wins n limit frames) (i : Fin (n+1))
    (m : Nat) (hm : m < limit) (other : m % (n+1) ≠ i.val) :
    (frames (m+1)).position.after[i.val]! = (frames m).position.after[i.val]! ∧
    (frames (m+1)).cuts[i.val]! = (frames m).cuts[i.val]! := by
  have ne : (frames m).position.nextSource ≠ i.val := by rwa [history.rotation m hm.le]
  simp [Frame.cuts, history.restored m hm, Frame.marker, PagePosition.advance,
    PagePosition.openAt, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, ne]

private theorem Wins.hit (history : Wins n limit frames) (i : Fin (n+1))
    (m : Nat) (hm : m < limit) (active : m % (n+1) = i.val) :
    (frames (m+1)).position.after[i.val]! = last (frames m).row ∧
    (frames (m+1)).cuts[i.val]! = (frames m).bounds.2 := by
  have eq := (history.rotation m hm.le).trans active
  have ha : i.val < (frames m).position.after.size := by rw [history.width m hm.le]; exact i.isLt
  have hc : i.val < (frames m).cuts.size := by rw [history.sized m hm.le]; exact i.isLt
  conv => rhs; lhs; unfold Frame.cuts
  rw [history.restored m hm]
  change ((frames m).position.after.set! (frames m).position.nextSource (last (frames m).row))[i.val]! = _ ∧
    ((frames m).cuts.set! (frames m).position.nextSource (frames m).bounds.2)[i.val]! = _
  simp only [eq, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds_self_of_lt ha, Array.getElem?_setIfInBounds_self_of_lt hc,
    Option.getD_some, and_self]

private theorem slot_succ (i : Fin (n+1)) (t : Nat) : slot i (t+1) = slot i t + (n+1) := by
  simp [slot, Nat.add_mul, Nat.add_right_comm]

/-- Empty neighbors advance the rotation while leaving this source's
anchor and cut unchanged until its very next turn. -/
public theorem Wins.next (history : Wins n limit frames) (i : Fin (n+1)) (t : Nat)
    (span : slot i (t+1) ≤ limit) :
    (frames (slot i (t+1))).bounds =
      registrationBounds (last (frames (slot i t)).row) (frames (slot i t)).bounds.2
        (frames (slot i (t+1))).latest := by
  have active := (history.rotation _ span).trans (slot_mod i (t+1))
  rw [Frame.bounds, active]
  rw [slot_succ] at span ⊢
  suffices ∀ d ≤ n,
      (frames (slot i t + (d+1))).position.after[i.val]! = last (frames (slot i t)).row ∧
      (frames (slot i t + (d+1))).cuts[i.val]! = (frames (slot i t)).bounds.2 by
    rw [(this n le_rfl).1, (this n le_rfl).2]
  intro d le
  induction d with
  | zero => exact history.hit i _ (by omega) (slot_mod i t)
  | succ d ih =>
    have other : (slot i t + (d+1)) % (n+1) ≠ i.val := by
      rw [Nat.add_mod, slot_mod, Nat.mod_eq_of_lt (show d+1 < n+1 by omega)]
      by_cases h : i.val + (d+1) < n+1
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have pair := history.miss i _ (by omega) other
    exact ⟨pair.1.trans (ih (by omega)).1, pair.2.trans (ih (by omega)).2⟩

/-- Count registered keys through each sparse request identifier.
The exclusive anchor and the cut give the corresponding row ranks. -/
public def Frame.page (f : Frame) (rank : UInt64 → Nat) : Page :=
  ⟨rank f.bounds.1, rank (last f.row), rank f.bounds.2⟩

/-- On the watched source the indexed read returns its immediate
successor at or below the cut. When the cut rank is reached the
returned key is exactly the retained upper key. -/
public def Frame.indexed (f : Frame) (rank : UInt64 → Nat) : Prop :=
  (f.page rank).stop = (f.page rank).start + 1 ∧
  (f.page rank).stop ≤ (f.page rank).cut ∧
  ((f.page rank).stop = (f.page rank).cut → last f.row = f.bounds.2)

/-- Read a new upper key only on wrapping. A fresh read includes the
watched registration and cannot lose earlier registrations. -/
public def Extends (f g : Frame) (rank : UInt64 → Nat) (k : Nat) : Prop :=
  last f.row = f.bounds.2 → k < rank g.latest ∧ rank f.bounds.2 ≤ rank g.latest

/-- Projection of successive local turns to the fixed-cut page law.
Database observations determine the keys at the read boundaries. -/
private theorem Wins.prefixStep (history : Wins n limit frames) (i : Fin (n+1)) (t : Nat)
    (span : slot i (t+1) ≤ limit) {rank : UInt64 → Nat} (zero : rank 0 = 0)
    {k : Nat} (ordered : let f := frames (slot i t)
      (f.page rank).start < (f.page rank).stop ∧ (f.page rank).stop ≤ (f.page rank).cut ∧
      ((f.page rank).stop = (f.page rank).cut → last f.row = f.bounds.2))
    (appendOnly : Extends (frames (slot i t)) (frames (slot i (t+1))) rank k) :
    Step k ((frames (slot i t)).page rank) ((frames (slot i (t+1))).page rank) := by
  obtain ⟨progress, le, same⟩ := ordered
  refine ⟨progress, le, ?_⟩
  split
  · rename_i eq
    have endKey := same eq
    obtain ⟨covered, larger⟩ := appendOnly endKey
    simp [Frame.page, history.next i t span, registrationBounds, freshCut,
      endKey, zero, covered, larger]
  · rename_i ne
    have diff : last (frames (slot i t)).row ≠ (frames (slot i t)).bounds.2 :=
      fun eq => ne (congrArg rank eq)
    have nz : (frames (slot i t)).bounds.2 ≠ 0 := by
      intro bad
      have empty : ((frames (slot i t)).page rank).cut = 0 :=
        (congrArg rank bad).trans zero
      omega
    simp [Frame.page, history.next i t span, registrationBounds, freshCut, diff, nz]

/-- Projection of successive local turns to the fixed-cut page law.
Database observations determine the keys at the read boundaries. -/
public theorem Wins.step (history : Wins n limit frames) (i : Fin (n+1)) (t : Nat)
    (span : slot i (t+1) ≤ limit) {rank : UInt64 → Nat} (zero : rank 0 = 0)
    {k : Nat} (ordered : (frames (slot i t)).indexed rank)
    (appendOnly : Extends (frames (slot i t)) (frames (slot i (t+1))) rank k) :
    Step k ((frames (slot i t)).page rank) ((frames (slot i (t+1))).page rank) := by
  exact history.prefixStep i t span zero ⟨by have := ordered.1; omega, ordered.2⟩ appendOnly

/-- The successful comparison and the callback have the same world
transition. A normal callback return alone would allow a lost race. -/
public theorem Wins.callback (history : Wins n limit frames) (m : Nat) (hm : m < limit) :
    let f := frames m
    ∃ s t, f.cursor.advance (Lean.toJson f.marker).compress s = .ok true t ∧
      submit f.cursor (f.position.openAt f.cuts f.bounds.2) f.row f.snapshot s = .ok () t := by
  obtain ⟨s, t, won⟩ := history.won m hm
  refine ⟨s, t, won, ?_⟩
  rw [Frame.attempts]
  exact discard_ok.mpr ⟨true, won⟩

/-- A complete indexed prefix, described by the ranks returned by the
source before any offer filtering. Request identifiers can be sparse. -/
public structure Frame.Prefix (f : Frame) (rank : UInt64 → Nat) (rows : Array Entry) : Prop where
  /-- The frame projects the last fetched registration. -/
  tail : rows.back? = f.row
  /-- The watched source still has a suffix. -/
  nonempty : 0 < rows.size
  /-- No row beyond the retained cut is consumed. -/
  bounded : (f.page rank).stop ≤ (f.page rank).cut
  /-- At the final rank the saved key is exactly the cut. -/
  exactCut : (f.page rank).stop = (f.page rank).cut → last f.row = f.bounds.2
  /-- The indexed query has no omitted or invented ranks inside its reply. -/
  complete : rows.toList.map (fun row => rank row.key.request) =
    List.range' ((f.page rank).start + 1) ((f.page rank).stop - (f.page rank).start)

/-- On a finite window of successful local comparisons, the watched rank
occurs in an actual fetched page within the original delay, and that full
page's callback performs the winning comparison. No offer need survive. -/
public theorem Wins.batch_visit (history : Wins n limit frames) (i : Fin (n+1))
    (rank : UInt64 → Nat) (zero : rank 0 = 0) (k start : Nat) (rows : Nat → Array Entry)
    (span : slot i (start + ((frames (slot i start)).page rank).delay k + 1) ≤ limit)
    (pages : ∀ t, start ≤ t → t ≤ start + ((frames (slot i start)).page rank).delay k →
      (frames (slot i t)).Prefix rank (rows t) ∧
      Extends (frames (slot i t)) (frames (slot i (t+1))) rank k) :
    ∃ t, start ≤ t ∧ t ≤ start + ((frames (slot i start)).page rank).delay k ∧
      (∃ row ∈ rows t, rank row.key.request = k+1) ∧
      let f := frames (slot i t)
      ∃ s u, f.cursor.advance (Lean.toJson f.marker).compress s = .ok true u ∧
        advancePage ⟨f.cursor, f.position.openAt f.cuts f.bounds.2, rows t⟩
          f.snapshot false none s = .ok () u := by
  have within (t : Nat) (hi : t ≤ start + ((frames (slot i start)).page rank).delay k) :
      slot i (t+1) ≤ limit :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)) _) span
  obtain ⟨t, lo, hi, hit⟩ := Visits.bounded
    (pages := fun t => (frames (slot i t)).page rank) (k := k) start fun t lo hi => by
      obtain ⟨page, ext⟩ := pages t lo hi
      have length := congrArg List.length page.complete
      simp only [List.length_map, Array.length_toList, List.length_range'] at length
      have size := page.nonempty
      exact history.prefixStep i t (within t hi) zero ⟨by omega, page.bounded, page.exactCut⟩ ext
  have page := (pages t lo hi).1
  refine ⟨t, lo, hi, ?_, ?_⟩
  · have found : k+1 ∈ (rows t).toList.map (fun row => rank row.key.request) := by
      rw [page.complete, List.mem_range']
      unfold Page.visits at hit
      exact ⟨k - ((frames (slot i t)).page rank).start, by omega, by omega⟩
    simpa only [List.mem_map, Array.mem_toList_iff] using found
  · have inside := within t hi
    rw [slot_succ] at inside
    obtain ⟨s, u, won, callback⟩ := history.callback (slot i t) (by omega)
    refine ⟨s, u, won, ?_⟩
    rw [submit_eq] at callback
    simpa only [local_eq, page.tail] using callback

/-- Lift the rank bound to an actual registered row. A genuine source
reply must agree with the retained registration at each reported rank,
including generation, kind and placements. Consecutive ranks alone would
also permit a fabricated row with the same rank. -/
public theorem Wins.registered_visit (history : Wins n limit frames) (i : Fin (n+1))
    (rank : UInt64 → Nat) (zero : rank 0 = 0) (k start : Nat) (rows : Nat → Array Entry)
    (source : RegistrationSource) (registered : Array Entry) (target : Entry)
    (watch : registered[k]? = some target)
    (span : slot i (start + ((frames (slot i start)).page rank).delay k + 1) ≤ limit)
    (pages : ∀ t, start ≤ t → t ≤ start + ((frames (slot i start)).page rank).delay k →
      let f := frames (slot i t)
      f.Prefix rank (rows t) ∧ Extends f (frames (slot i (t+1))) rank k ∧
      (∃ u v, source.readPage f.bounds.1 f.bounds.2 u = .ok (rows t) v) ∧
      ∀ row ∈ rows t, registered[rank row.key.request - 1]? = some row) :
    ∃ t, start ≤ t ∧ t ≤ start + ((frames (slot i start)).page rank).delay k ∧
      target ∈ rows t ∧
      let f := frames (slot i t)
      (∃ u v, source.readPage f.bounds.1 f.bounds.2 u = .ok (rows t) v) ∧
      ∃ s u, f.cursor.advance (Lean.toJson f.marker).compress s = .ok true u ∧
        advancePage ⟨f.cursor, f.position.openAt f.cuts f.bounds.2, rows t⟩
          f.snapshot false none s = .ok () u := by
  obtain ⟨t, lo, hi, ⟨row, member, index⟩, won⟩ := history.batch_visit i rank zero k start rows span
    fun t lo hi => ⟨(pages t lo hi).1, (pages t lo hi).2.1⟩
  obtain ⟨_, _, read, genuine⟩ := pages t lo hi
  have same := genuine row member
  rw [index, Nat.add_sub_cancel, watch] at same
  exact ⟨t, lo, hi, (Option.some.inj same).symm ▸ member, read, won⟩

/-- A single registration submitted with currently eligible alternatives.
No predecessor allowance is needed on a one-row page. -/
public def Frame.funded (f : Frame) (row : Entry) (offers : Array Snapshot.Alternative) : Prop :=
  f.snapshot.validate ⟨f.snapshot.id, #[]⟩ = .ok () ∧
  f.snapshot.requests = #[⟨Planning.requestId row.key, row.kind, offers⟩] ∧
  Room f.snapshot offers (fun _ => 0)

private theorem Frame.selected {f : Frame} {row : Entry} {offers : Array Snapshot.Alternative}
    (ready : f.funded row offers) :
    Selected f.snapshot ⟨Planning.requestId row.key, row.kind, offers⟩ := by
  obtain ⟨checked, one, room⟩ := ready
  refine Visits.selected ⟨checked, [], [], ?_, ?_, ?_⟩ room
  · rw [one]; rfl
  · simp
  · simp

/-- The finite window of successful global revisions needed to apply the
page bound, including the next read after the final considered turn. -/
public structure Window (frames : Nat → Frame) (limit : Nat) (i : Fin (n+1))
    (rank : UInt64 → Nat) (k start : Nat) : Prop where
  /-- Use only the committed prefix of this fixed roster. -/
  history : Wins n limit frames
  /-- No registration uses the zero sentinel. -/
  zero : rank 0 = 0
  /-- Every considered turn and its next marker are available. -/
  span : slot i (start + ((frames (slot i start)).page rank).delay k + 1) ≤ limit
  /-- Each one-row read consumes the immediate registered successor. -/
  indexed : ∀ t, start ≤ t → t ≤ start + ((frames (slot i start)).page rank).delay k →
    (frames (slot i t)).indexed rank
  /-- Refreshing a completed round covers this rank and preserves its prefix. -/
  extended : ∀ t, start ≤ t → t ≤ start + ((frames (slot i start)).page rank).delay k →
    Extends (frames (slot i t)) (frames (slot i (t+1))) rank k

variable {i : Fin (n+1)} {rank : UInt64 → Nat} {k start : Nat}

/-- A retained registration reaches a local page within the initial delay.
The bound uses row ranks, so holes between request IDs cost no turns. -/
public theorem Window.visit (window : Window frames limit i rank k start) :
    ∃ t, start ≤ t ∧ t ≤ start + ((frames (slot i start)).page rank).delay k ∧
      slot i t < limit ∧ (frames (slot i t)).position.nextSource = i.val ∧
      ∃ row, (frames (slot i t)).row = some row ∧ rank row.key.request = k+1 := by
  have within (t : Nat) (hi : t ≤ start + ((frames (slot i start)).page rank).delay k) :
      slot i (t+1) ≤ limit :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)) _) window.span
  obtain ⟨t, lo, hi, hit⟩ := Visits.bounded
    (pages := fun t => (frames (slot i t)).page rank) (k := k) start fun t lo hi =>
      window.history.step i t (within t hi) window.zero (window.indexed t lo hi)
        (window.extended t lo hi)
  have inside := within t hi
  rw [slot_succ] at inside
  refine ⟨t, lo, hi, by omega,
    (window.history.rotation _ (by omega)).trans (slot_mod i t), ?_⟩
  have one := (window.indexed t lo hi).1
  unfold Page.visits at hit
  have seen : rank (last (frames (slot i t)).row) = k+1 := by
    change ((frames (slot i t)).page rank).stop = _
    omega
  cases row : (frames (slot i t)).row with
  | none => simp [row, last, window.zero] at seen
  | some work => exact ⟨work, rfl, by simpa [row, last] using seen⟩

/-- Fix one immutable registration at the watched rank. Whenever considered,
its eligible alternatives form the only request and at least one fits.
The local first-fit incumbent selects that exact generation and kind. -/
public theorem Window.selection (window : Window frames limit i rank k start) (target : Entry)
    (registered : rank target.key.request = k+1)
    (unique : ∀ t, start ≤ t → t ≤ start + ((frames (slot i start)).page rank).delay k →
      ∀ row, (frames (slot i t)).row = some row →
        rank row.key.request = rank target.key.request → row = target)
    (ready : ∀ t, start ≤ t → t ≤ start + ((frames (slot i start)).page rank).delay k →
      (frames (slot i t)).row = some target →
        ∃ offers, (frames (slot i t)).funded target offers) :
    ∃ t, start ≤ t ∧ t ≤ start + ((frames (slot i start)).page rank).delay k ∧
      slot i t < limit ∧ (frames (slot i t)).position.nextSource = i.val ∧
      (frames (slot i t)).row = some target ∧
      ∃ offers, (frames (slot i t)).funded target offers ∧
        Selected (frames (slot i t)).snapshot
          ⟨Planning.requestId target.key, target.kind, offers⟩ := by
  obtain ⟨t, lo, hi, inside, source, row, eq, atRank⟩ := window.visit
  have same := unique t lo hi row eq (atRank.trans registered.symm)
  subst row
  obtain ⟨offers, fits⟩ := ready t lo hi eq
  exact ⟨t, lo, hi, inside, source, eq, offers, fits, Frame.selected fits⟩

/-- A restarted reader that always discards the saved marker stays on
the first empty source even though every submitted marker names the second. -/
public theorem restart_reset :
    let current := fun _ : Nat => (⟨0, #[0, 0], none⟩ : PagePosition)
    (∀ m, ((current m).openAt #[0, 0] 0 |>.advance 0).nextSource = 1) ∧
    (∀ m, (current m).nextSource ≠ 1) := by
  exact ⟨fun _ => rfl, fun _ => by change (0 : Nat) ≠ 1; decide⟩

/-- Replacing a retained cut by a growing latest key every turn can skip
the first row indefinitely, even with one new row read on each turn. -/
public theorem moving_cut :
    let page := fun t : Nat => (⟨t+1, t+2, t+3⟩ : Page)
    ∀ t, (page t).stop = (page (t+1)).start ∧ (page t).stop < (page t).cut ∧
      (page t).cut < (page (t+1)).cut ∧ ¬ (page t).visits 0 ∧
      ¬ Step 0 (page t) (page (t+1)) := by
  intro page t
  simp [page, Page.visits, Step]

end Hydra.Controller.DurableQueue.RegistrationService
