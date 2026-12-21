module

public import HydraQueueSQLite.DurableQueue
public import HydraQueueSQLite.DurableQueue.Identity
public import HydraQueueSQLite.DurableQueue.Pins.Core
public import HydraPlacementLaws.Visits
public import HydraAdmissionLaws.AdmissionLoop
public import HydraAdmissionLaws.LiveAdmission
public import HydraAdmissionLaws.PreparedGrant
public import HydraQueueLaws.Registry.ReportMaterialization.Recovery
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraRegistryLaws.GrantRecoveryTrace
public import HydraRegistrySQLite.RealizationRegistration
public import HydraQueue.DurableQueue.Capacity.Placements
public import HydraFoundationProof.WP
import all HydraQueueSQLite.DurableQueue
import all HydraQueueSQLite.DurableQueue.Identity
import all HydraQueueSQLite.DurableQueue.Pins.Core
import all HydraQueue.DurableQueue.RealizationEnrollment
import all HydraPlanning.Planning
import all HydraAdmission.AdmissionLoop
import all HydraAdmission.LiveAdmission
import all HydraAdmission.PreparedGrant
import all HydraAdmission.ReservationGrantTrace
import all HydraPlanning.PhaseAdvice
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.ReservedGrant
import all HydraRegistryLaws.GrantRecoveryTrace
import all HydraQueueLaws.Registry.ReportMaterialization.Recovery
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraRegistryLaws.Execution.RealizationRegistration
import Std.Data.HashSet.Lemmas

/-! Local registration pages before grant, serviced retry turns, pin decoding,
and report grant receipts. The observed revisions must belong to a single
ledger and fixed source roster. -/

namespace Hydra.Controller.DurableQueue.RegistrationService

open Hydra.Scheduler Visits Hydra.WP Std.WP

local notation "Entry" => LiveAdmission.Work UInt64 UInt64 String

/-- Call the SQLite scheduler's local page completion callback. -/
public def submit (cursor : WindowCursor) (opened : PagePosition) (row : Option Entry) (snapshot : Snapshot) : IO Unit :=
  advancePage ⟨cursor, opened, row.toArray⟩ snapshot false none

/-- Key recorded after local consideration of zero or one row. -/
public def last (row : Option Entry) : UInt64 := (row.map (·.key.request)).getD 0

private theorem foldl_last (xs : Array Entry) :
    xs.foldl (fun _ row => row.key.request) 0 = (xs.back?.map (·.key.request)).getD 0 := by
  rw [← Array.foldl_toList, Array.back?, ← Array.length_toList]
  cases h : xs.toList using List.reverseRecOn <;> simp [← Array.getElem?_toList, h]

/-- Local consideration records the last fetched key even when the
snapshot contains no offers. An empty source records zero. -/
public theorem local_eq (p : RegistrationPage) (s : Snapshot) :
    advancePage p s false none = discard (p.cursor.advance (Lean.toJson (p.position.advance (last p.work.back?))).compress) := by
  simp [last, advancePage, ← Array.forIn_toList, foldl_last]

/-- One local page attempts exactly the comparison on this encoded marker.
The scheduler ignores the returned boolean. -/
public theorem submit_eq (cursor : WindowCursor) (opened : PagePosition) (row : Option Entry) (snapshot : Snapshot) :
    submit cursor opened row snapshot = discard (cursor.advance (Lean.toJson (opened.advance (last row))).compress) := by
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
public def cuts (f : Frame) : Array UInt64 := f.position.through.getD (Array.replicate f.position.after.size 0)

/-- Database read bounds, exclusive below and inclusive above. -/
public def bounds (f : Frame) : UInt64 × UInt64 :=
  registrationBounds f.position.after[f.position.nextSource]! f.cuts[f.position.nextSource]! f.latest

/-- Marker after opening this round and consuming the local page. -/
public def marker (f : Frame) : PagePosition := (f.position.openAt f.cuts f.bounds.2).advance (last f.row)

/-- The callback attempts precisely the new marker, including rotation
on an empty page. -/
public theorem attempts (f : Frame) :
    submit f.cursor (f.position.openAt f.cuts f.bounds.2) f.row f.snapshot =
      discard (f.cursor.advance (Lean.toJson f.marker).compress) := submit_eq _ _ _ _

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
  won : ∀ m < limit, ∃ s t, (frames m).cursor.advance (Lean.toJson (frames m).marker).compress s = .ok true t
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
    simp only [Frame.marker, PagePosition.advance, PagePosition.openAt, history.width m (by omega), ih (by omega), Nat.mod_add_mod]

private theorem Wins.miss (history : Wins n limit frames) (i : Fin (n+1)) (m : Nat) (hm : m < limit) (other : m % (n+1) ≠ i.val) :
    (frames (m+1)).position.after[i.val]! = (frames m).position.after[i.val]! ∧
    (frames (m+1)).cuts[i.val]! = (frames m).cuts[i.val]! := by
  have ne : (frames m).position.nextSource ≠ i.val := by rwa [history.rotation m hm.le]
  simp [Frame.cuts, history.restored m hm, Frame.marker, PagePosition.advance, PagePosition.openAt, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, ne]

private theorem Wins.hit (history : Wins n limit frames) (i : Fin (n+1)) (m : Nat) (hm : m < limit) (active : m % (n+1) = i.val) :
    (frames (m+1)).position.after[i.val]! = last (frames m).row ∧ (frames (m+1)).cuts[i.val]! = (frames m).bounds.2 := by
  have eq := (history.rotation m hm.le).trans active
  have ha : i.val < (frames m).position.after.size := by rw [history.width m hm.le]; exact i.isLt
  have hc : i.val < (frames m).cuts.size := by rw [history.sized m hm.le]; exact i.isLt
  conv => rhs; lhs; unfold Frame.cuts
  rw [history.restored m hm]; simp [Frame.marker, PagePosition.advance, PagePosition.openAt, eq, ha, hc]

private theorem slot_succ (i : Fin (n+1)) (t : Nat) : slot i (t+1) = slot i t + (n+1) := by
  simp [slot, Nat.add_mul, Nat.add_right_comm]

private theorem slot_within {i : Fin (n+1)} {d t limit : Nat} (hi : t ≤ d) (span : slot i (d + 1) ≤ limit) :
    slot i (t + 1) ≤ limit := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)) _) span

/-- Empty neighbors advance the rotation while leaving this source's
anchor and cut unchanged until its very next turn. -/
public theorem Wins.next (history : Wins n limit frames) (i : Fin (n+1)) (t : Nat) (span : slot i (t+1) ≤ limit) :
    (frames (slot i (t+1))).bounds =
      registrationBounds (last (frames (slot i t)).row) (frames (slot i t)).bounds.2 (frames (slot i (t+1))).latest := by
  have active := (history.rotation _ span).trans (slot_mod i (t+1))
  rw [Frame.bounds, active, slot_succ]; rw [slot_succ] at span
  suffices ∀ d ≤ n, (frames (slot i t + (d+1))).position.after[i.val]! = last (frames (slot i t)).row ∧
      (frames (slot i t + (d+1))).cuts[i.val]! = (frames (slot i t)).bounds.2 by rw [(this n le_rfl).1, (this n le_rfl).2]
  intro d le; induction d with
  | zero => exact history.hit i _ (by omega) (slot_mod i t)
  | succ d ih =>
    have other : (slot i t + (d+1)) % (n+1) ≠ i.val := by
      rw [Nat.add_mod, slot_mod, Nat.mod_eq_of_lt (show d+1 < n+1 by omega)]
      by_cases h : i.val + (d+1) < n+1 <;> [rw [Nat.mod_eq_of_lt h]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] <;> omega
    have pair := history.miss i _ (by omega) other; exact ⟨pair.1.trans (ih (by omega)).1, pair.2.trans (ih (by omega)).2⟩

/-- Count registered keys through each sparse request identifier.
The exclusive anchor and the cut give the corresponding row ranks. -/
public def Frame.page (f : Frame) (rank : UInt64 → Nat) : Page := ⟨rank f.bounds.1, rank (last f.row), rank f.bounds.2⟩

/-- On the watched source the indexed read returns its immediate
successor at or below the cut. When the cut rank is reached the
returned key is exactly the retained upper key. -/
public def Frame.indexed (f : Frame) (rank : UInt64 → Nat) : Prop :=
  (f.page rank).stop = (f.page rank).start + 1 ∧ (f.page rank).stop ≤ (f.page rank).cut ∧
  ((f.page rank).stop = (f.page rank).cut → last f.row = f.bounds.2)

/-- Read a new upper key only on wrapping. A fresh read includes the
watched registration and cannot lose earlier registrations. -/
public def Extends (f g : Frame) (rank : UInt64 → Nat) (k : Nat) : Prop :=
  last f.row = f.bounds.2 → k < rank g.latest ∧ rank f.bounds.2 ≤ rank g.latest

private theorem Wins.prefixStep (history : Wins n limit frames) (i : Fin (n+1)) (t : Nat)
    (span : slot i (t+1) ≤ limit) {rank : UInt64 → Nat} (zero : rank 0 = 0)
    {k : Nat} (ordered : let f := frames (slot i t)
      (f.page rank).start < (f.page rank).stop ∧ (f.page rank).stop ≤ (f.page rank).cut ∧
      ((f.page rank).stop = (f.page rank).cut → last f.row = f.bounds.2))
    (appendOnly : Extends (frames (slot i t)) (frames (slot i (t+1))) rank k) :
    Step k ((frames (slot i t)).page rank) ((frames (slot i (t+1))).page rank) := by
  refine ⟨ordered.1, ordered.2.1, ?_⟩; split
  · rename_i eq; obtain ⟨covered, larger⟩ := appendOnly (ordered.2.2 eq)
    simp [Frame.page, history.next i t span, registrationBounds, freshCut, ordered.2.2 eq, zero, covered, larger]
  · rename_i ne
    have diff : last (frames (slot i t)).row ≠ (frames (slot i t)).bounds.2 := fun eq => ne (congrArg rank eq)
    have nz : (frames (slot i t)).bounds.2 ≠ 0 := fun bad => by have : ((frames (slot i t)).page rank).cut = 0 := (congrArg rank bad).trans zero; omega
    simp [Frame.page, history.next i t span, registrationBounds, freshCut, diff, nz]

/-- Projection of successive local turns to the fixed-cut page law.
Database observations determine the keys at the read boundaries. -/
public theorem Wins.step (history : Wins n limit frames) (i : Fin (n+1)) (t : Nat)
    (span : slot i (t+1) ≤ limit) {rank : UInt64 → Nat} (zero : rank 0 = 0)
    {k : Nat} (ordered : (frames (slot i t)).indexed rank)
    (appendOnly : Extends (frames (slot i t)) (frames (slot i (t+1))) rank k) :
    Step k ((frames (slot i t)).page rank) ((frames (slot i (t+1))).page rank) :=
  history.prefixStep i t span zero ⟨by have := ordered.1; omega, ordered.2⟩ appendOnly

/-- The successful comparison and the callback have the same world
transition. A normal callback return alone would allow a lost race. -/
public theorem Wins.callback (history : Wins n limit frames) (m : Nat) (hm : m < limit) :
    let f := frames m
    ∃ s t, f.cursor.advance (Lean.toJson f.marker).compress s = .ok true t ∧
      submit f.cursor (f.position.openAt f.cuts f.bounds.2) f.row f.snapshot s = .ok () t :=
  let ⟨s, t, won⟩ := history.won m hm; ⟨s, t, won, Frame.attempts _ ▸ EIO.discard_ok_iff.mpr ⟨true, won⟩⟩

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
      (frames (slot i t)).Prefix rank (rows t) ∧ Extends (frames (slot i t)) (frames (slot i (t+1))) rank k) :
    ∃ t, start ≤ t ∧ t ≤ start + ((frames (slot i start)).page rank).delay k ∧
      (∃ row ∈ rows t, rank row.key.request = k+1) ∧
      let f := frames (slot i t)
      ∃ s u, f.cursor.advance (Lean.toJson f.marker).compress s = .ok true u ∧
        advancePage ⟨f.cursor, f.position.openAt f.cuts f.bounds.2, rows t⟩ f.snapshot false none s = .ok () u := by
  obtain ⟨t, lo, hi, hit⟩ := Visits.bounded (pages := fun t => (frames (slot i t)).page rank) (k := k) start fun t _ hi => by
    obtain ⟨page, ext⟩ := pages t ‹_› hi
    have := congrArg List.length page.complete; simp only [List.length_map, Array.length_toList, List.length_range'] at this
    exact history.prefixStep i t (slot_within hi span) zero ⟨by have := page.nonempty; omega, page.bounded, page.exactCut⟩ ext
  have page := (pages t lo hi).1; have inside := slot_within hi span; rw [slot_succ] at inside
  obtain ⟨s, u, won, callback⟩ := history.callback (slot i t) (by omega); rw [submit_eq] at callback
  refine ⟨t, lo, hi, ?_, s, u, won, by simpa only [local_eq, page.tail] using callback⟩
  have found : k+1 ∈ (rows t).toList.map (fun row => rank row.key.request) := by
    rw [page.complete, List.mem_range']; unfold Page.visits at hit; exact ⟨k - ((frames (slot i t)).page rank).start, by omega, by omega⟩
  simpa only [List.mem_map, Array.mem_toList_iff] using found

/-- Lift the rank bound to an actual registered row. A genuine source
reply must agree with the retained registration at each reported rank,
including generation, kind and placements. Consecutive ranks alone would
also permit a fabricated row with the same rank. -/
public theorem Wins.registered_visit (history : Wins n limit frames) (i : Fin (n+1))
    (rank : UInt64 → Nat) (zero : rank 0 = 0) (k start : Nat) (rows : Nat → Array Entry)
    (source : RegistrationSource) (registered : Array Entry) (target : Entry) (watch : registered[k]? = some target)
    (span : slot i (start + ((frames (slot i start)).page rank).delay k + 1) ≤ limit)
    (pages : ∀ t, start ≤ t → t ≤ start + ((frames (slot i start)).page rank).delay k →
      let f := frames (slot i t)
      f.Prefix rank (rows t) ∧ Extends f (frames (slot i (t+1))) rank k ∧
      (∃ u v, source.readPage f.bounds.1 f.bounds.2 u = .ok (rows t) v) ∧
      ∀ row ∈ rows t, registered[rank row.key.request - 1]? = some row) :
    ∃ t, start ≤ t ∧ t ≤ start + ((frames (slot i start)).page rank).delay k ∧ target ∈ rows t ∧
      let f := frames (slot i t)
      (∃ u v, source.readPage f.bounds.1 f.bounds.2 u = .ok (rows t) v) ∧
      ∃ s u, f.cursor.advance (Lean.toJson f.marker).compress s = .ok true u ∧
        advancePage ⟨f.cursor, f.position.openAt f.cuts f.bounds.2, rows t⟩ f.snapshot false none s = .ok () u := by
  obtain ⟨t, lo, hi, ⟨row, member, index⟩, won⟩ := history.batch_visit i rank zero k start rows span fun t lo hi => ⟨(pages t lo hi).1, (pages t lo hi).2.1⟩
  have same := (pages t lo hi).2.2.2 row member; rw [index, Nat.add_sub_cancel, watch] at same
  exact ⟨t, lo, hi, (Option.some.inj same).symm ▸ member, (pages t lo hi).2.2.1, won⟩

/-- A single registration submitted with currently eligible alternatives.
No predecessor allowance is needed on a one-row page. -/
public def Frame.funded (f : Frame) (row : Entry) (offers : Array Snapshot.Alternative) : Prop :=
  f.snapshot.validate ⟨f.snapshot.id, #[]⟩ = .ok () ∧
  f.snapshot.requests = #[⟨Planning.requestId row.key, row.kind, offers⟩] ∧
  Room f.snapshot offers (fun _ => 0)

private theorem Frame.selected {f : Frame} {row : Entry} {offers : Array Snapshot.Alternative} (ready : f.funded row offers) :
    Selected f.snapshot ⟨Planning.requestId row.key, row.kind, offers⟩ :=
  Visits.selected ⟨ready.1, [], [], by rw [ready.2.1]; rfl, by simp, by simp⟩ ready.2.2

/-- The finite window of successful global revisions needed to apply the
page bound, including the next read after the final considered turn. -/
public structure Window (frames : Nat → Frame) (limit : Nat) (i : Fin (n+1)) (rank : UInt64 → Nat) (k start : Nat) : Prop where
  /-- Use only the committed prefix of this fixed roster. -/
  history : Wins n limit frames
  /-- No registration uses the zero sentinel. -/
  zero : rank 0 = 0
  /-- Every considered turn and its next marker are available. -/
  span : slot i (start + ((frames (slot i start)).page rank).delay k + 1) ≤ limit
  /-- Each one-row read consumes the immediate registered successor. -/
  indexed : ∀ t, start ≤ t → t ≤ start + ((frames (slot i start)).page rank).delay k → (frames (slot i t)).indexed rank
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
  obtain ⟨t, lo, hi, hit⟩ := Visits.bounded (pages := fun t => (frames (slot i t)).page rank) (k := k) start
    fun t lo hi => window.history.step i t (slot_within hi window.span) window.zero (window.indexed t lo hi) (window.extended t lo hi)
  have inside := slot_within hi window.span; rw [slot_succ] at inside
  refine ⟨t, lo, hi, by omega, (window.history.rotation _ (by omega)).trans (slot_mod i t), ?_⟩
  have one := (window.indexed t lo hi).1; unfold Page.visits at hit
  have seen : rank (last (frames (slot i t)).row) = k+1 := by change ((frames (slot i t)).page rank).stop = _; omega
  cases row : (frames (slot i t)).row with
  | none => simp [row, last, window.zero] at seen
  | some work => exact ⟨work, rfl, by simpa [row, last] using seen⟩

/-- Fix one immutable registration at the watched rank. Whenever considered,
its eligible alternatives form the only request and at least one fits.
The local first-fit incumbent selects that exact generation and kind. -/
public theorem Window.selection (window : Window frames limit i rank k start) (target : Entry)
    (registered : rank target.key.request = k+1)
    (unique : ∀ t, start ≤ t → t ≤ start + ((frames (slot i start)).page rank).delay k →
      ∀ row, (frames (slot i t)).row = some row → rank row.key.request = rank target.key.request → row = target)
    (ready : ∀ t, start ≤ t → t ≤ start + ((frames (slot i start)).page rank).delay k →
      (frames (slot i t)).row = some target → ∃ offers, (frames (slot i t)).funded target offers) :
    ∃ t, start ≤ t ∧ t ≤ start + ((frames (slot i start)).page rank).delay k ∧
      slot i t < limit ∧ (frames (slot i t)).position.nextSource = i.val ∧ (frames (slot i t)).row = some target ∧
      ∃ offers, (frames (slot i t)).funded target offers ∧
        Selected (frames (slot i t)).snapshot ⟨Planning.requestId target.key, target.kind, offers⟩ := by
  obtain ⟨t, lo, hi, inside, source, row, eq, atRank⟩ := window.visit
  have := unique t lo hi row eq (atRank.trans registered.symm); subst row
  obtain ⟨offers, fits⟩ := ready t lo hi eq; exact ⟨t, lo, hi, inside, source, eq, offers, fits, Frame.selected fits⟩

/-- A restarted reader that always discards the saved marker stays on
the first empty source even though every submitted marker names the second. -/
public theorem restart_reset :
    let current := fun _ : Nat => (⟨0, #[0, 0], none⟩ : PagePosition)
    (∀ m, ((current m).openAt #[0, 0] 0 |>.advance 0).nextSource = 1) ∧ (∀ m, (current m).nextSource ≠ 1) :=
  ⟨fun _ => rfl, fun _ => by change (0 : Nat) ≠ 1; decide⟩

/-- Replacing a retained cut by a growing latest key every turn can skip
the first row indefinitely, even with one new row read on each turn. -/
public theorem moving_cut :
    let page := fun t : Nat => (⟨t+1, t+2, t+3⟩ : Page)
    ∀ t, (page t).stop = (page (t+1)).start ∧ (page t).stop < (page t).cut ∧
      (page t).cut < (page (t+1)).cut ∧ ¬ (page t).visits 0 ∧ ¬ Step 0 (page t) (page (t+1)) := fun t => by simp [Page.visits, Step]

/-! ### Retry across reported admission outages -/

namespace Retry

open Hydra.Completion AdmissionLoop

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Journal" => GrantProposalJournal.Journal UInt64 UInt64 String
variable {D R : Type}
local notation "Offers" => Planning.Offers UInt64 UInt64 String

private theorem recorded {α : Type} {x : IO α} {a : α} {s t : World} (ok : x s = .ok a t) : x.toBaseIO s = ⟨.ok a, t⟩ :=
  EIO.toBaseIO_eq_ok.mpr ok

/-- One eligible placement in the local planning snapshot, bound to the
original first proposal. Capacity at contact is a separate condition. -/
public structure Ready (o : Offers) (c : Call) where
  /-- The class of the fetched registration. -/
  kind : Snapshot.Kind
  /-- The unique offered placement and its charges. -/
  alt : Snapshot.Alternative
  /-- The snapshot accepts the empty plan. -/
  checked : o.snapshot.validate ⟨o.snapshot.id, #[]⟩ = .ok ()
  /-- Only this registration and alternative reach planning. -/
  one : o.snapshot.requests = #[⟨Planning.requestId c.key, kind, #[alt]⟩]
  /-- The reported remaining capacity fits the alternative. -/
  room : Room o.snapshot #[alt] (fun _ => 0)
  /-- The captured binding recovers the full original proposal. -/
  bound : o.callFor (Planning.requestId c.key) alt.id = some ⟨c, rfl⟩

variable {o : Offers} {c : Call}
local notation "Refine" => Planning.OfferedRefinement UInt64 UInt64 String
local notation "localPlan" => (fun s : Snapshot => pure s.plan : Snapshot → IO (Except String Snapshot.Plan))

private theorem invoke_prefix (h : Ready o c) (finish : Refine) (s : World) :
    ∃ p, o.snapshot.plan = .ok p ∧ o.snapshot.validate p = .ok () ∧ p.selected = #[⟨Planning.requestId c.key, h.kind, h.alt⟩] ∧
      Planning.invoke o localPlan (some finish) s =
        (ExceptT.lift (finish o p) >>= fun adv => pure adv.result : ExceptT (Planning.Error String) IO _).run s := by
  let target : Snapshot.Request := ⟨Planning.requestId c.key, h.kind, #[h.alt]⟩
  obtain ⟨p, first, a, ha, hit⟩ := Visits.selected (⟨h.checked, [], [], by simp [h.one, target], by simp, by simp⟩ : Listed o.snapshot target (fun _ => 0)) h.room
  simp [target] at ha; subst a; have ok := o.snapshot.plan_valid p first
  obtain ⟨_, unique, valid⟩ := o.snapshot.validate_selections p ok
  have sel : p.selected = #[⟨Planning.requestId c.key, h.kind, h.alt⟩] := by
    rw [← Array.toList_inj]; simp only [h.one, List.mem_singleton, exists_eq_left] at valid
    have mem := Array.mem_toList_iff.mpr hit
    rcases hxs : p.selected.toList with _ | ⟨x, xs⟩
    · simp [hxs] at mem
    · have same := valid x (by simp [hxs]); rcases xs with _ | ⟨y, ys⟩
      · simpa [hxs, target] using (List.mem_singleton.mp (hxs ▸ mem)).symm
      · have other := valid y (by simp [hxs]); simp [← same.1, ← other.1, hxs] at unique
  refine ⟨p, first, ok, sel, ?_⟩
  unfold Planning.invoke; rw [ExceptT.run_bind, EIO.bind_of_ok _ (ExceptT.lift_ok_iff.mpr (EIO.pure_eq o.snapshot.plan s))]
  dsimp only [ExceptT.bindCont]; rw [first, ExceptT.run_bind]
  erw [EIO.bind_of_ok _ (EIO.pure_eq (Except.ok p) s)]; dsimp only [ExceptT.bindCont]; rw [ok]; rfl

variable {j : Journal} {a : ReservedStore UInt64 UInt64 String D R}
  {planning : IO (PlanningPass UInt64 UInt64 String)} {auth : Authorize UInt64 UInt64 String}

/-- Calls through the first batch. Supply the database and offer capture
observations separately, including all cooperative cancellation checks. -/
public structure Turn (j : Journal) (planning : IO (PlanningPass UInt64 UInt64 String))
    (pass : PlanningPass UInt64 UInt64 String) (s f : World) : Prop where
  /-- The pass opens with an empty pending read and reaches its first batch without cancellation. -/
  entered : ∃ b c d e, IO.checkCanceled s = ⟨false, b⟩ ∧ j.pending b = .ok #[] c ∧
    IO.checkCanceled c = ⟨false, d⟩ ∧ planning d = .ok pass e ∧ IO.checkCanceled e = ⟨false, f⟩
  /-- One initial placement permits up to two planning batches. -/
  batches : pass.batches = 2

variable {pass : PlanningPass UInt64 UInt64 String} {s f t : World}

private theorem failed (start : Turn j planning pass s f) {err : IO.Error} (broken : pass.candidates 0 (fun _ => false) #[] f = .error err t) :
    reconcilePass j a planning auth s = ⟨#[.candidateReadFailed err], t⟩ := by
  obtain ⟨b, c, d, e, enter, empty, ready, plan, step⟩ := start.entered
  have miss : (pass.candidates 0 (fun _ => false) #[]).toBaseIO f = ⟨.error err, t⟩ := EIO.toBaseIO_eq_error.mpr broken
  simp only [reconcilePass, BaseIO.bind_eq, enter, Bool.false_eq_true, ↓reduceIte, recorded empty, BaseIO.pure_eq,
    Array.foldl_empty, recoverPending, ← Array.forIn_toList, List.forIn_nil, Array.toList_empty, ready, recorded plan,
    start.batches, Std.Legacy.Range.forIn_eq_forIn_range', show ([:2] : Std.Legacy.Range).size = 2 from rfl,
    List.range'_succ, List.forIn_cons, step, Std.HashSet.contains_empty, Bool.or_false, miss]; rfl

private theorem sent (start : Turn j planning pass s f) {g u : World}
    (offered : pass.candidates 0 (fun _ => false) #[] f = .ok #[c] t) (go : IO.checkCanceled t = ⟨false, g⟩)
    (allow : ∀ action, auth c action g = .ok (some (action u).val) (action u).state) :
    let attempt := PreparedGrant.run j a c u; reconcilePass j a planning auth s = ⟨#[.submission c attempt.val], attempt.state⟩ := by
  obtain ⟨b, _, d, e, enter, empty, ready, plan, step⟩ := start.entered
  have send := allow (PreparedGrant.run j a c)
  have emptyIns (key : UInt64 × UInt64) : (∅ : Std.HashSet (UInt64 × UInt64)).containsThenInsert key =
      (false, (∅ : Std.HashSet (UInt64 × UInt64)).insert key) :=
    Prod.ext (Std.HashSet.containsThenInsert_fst.trans Std.HashSet.contains_empty) Std.HashSet.containsThenInsert_snd
  simp only [reconcilePass, BaseIO.bind_eq, enter, Bool.false_eq_true, ↓reduceIte, recorded empty, BaseIO.pure_eq,
    Array.foldl_empty, recoverPending, ← Array.forIn_toList, List.forIn_nil, Array.toList_empty, ready, recorded plan,
    start.batches, Std.Legacy.Range.forIn_eq_forIn_range', show ([:2] : Std.Legacy.Range).size = 2 from rfl,
    List.range'_succ, List.forIn_cons, step, Std.HashSet.contains_empty, Bool.or_false, recorded offered, go, emptyIns,
    Array.contains_empty, AdmissionLoop.submit, recorded send]; rfl

/-- A single fresh page and captured offers on the indicated pass. The
adapter must project its first planning batch to the real planner and
the local completion callback, with no other changes to either result. -/
public structure Visit (c : Call) (j : Journal) (planning : IO (PlanningPass UInt64 UInt64 String)) (s : World) where
  /-- The planning pass opened for this visit. -/
  pass : PlanningPass UInt64 UInt64 String
  /-- World at the initial candidate call. -/
  first : World
  /-- Journal and planning observations before the first batch. -/
  entered : Turn j planning pass s first
  /-- Cursor, source bounds and rows used for this turn. -/
  page : RegistrationPage
  /-- The registered work item. -/
  row : LiveAdmission.Work UInt64 UInt64 String
  /-- This page contains just the watched row. -/
  fetched : page.work = #[row]
  /-- The registration reader for this turn. -/
  source : RegistrationSource
  /-- A successful bounded read supplies the page contents. -/
  read : ∃ after cut u v, source.readPage after cut u = .ok page.work v
  /-- The placement registered on this row. -/
  placement : LiveAdmission.Placement UInt64 UInt64 String
  /-- There is one placement before applying the route and eligibility checks. -/
  sole : row.placements = #[placement]
  /-- The original placement determines the full first proposal. -/
  same : placement.firstCall row.key = c
  /-- Captured planning observation with its grant bindings. -/
  offers : Offers
  /-- The eligible placement fits the observed budget. -/
  ready : Ready offers c
  /-- Offer capture preserves class, placement identifier and worker name. -/
  original : ready.kind = row.kind ∧ ready.alt.id = placement.id ∧ ready.alt.machine = placement.worker
  /-- Local completion callback supplied to the planner. -/
  finish : Refine
  /-- World after observing routes, capacity and captured offers. -/
  before : World
  /-- The first batch forwards the captured planning result or its service error. -/
  captured : ∀ reply t, Planning.candidates offers localPlan none (some finish) before = ⟨reply, t⟩ →
    match reply with
    | .ok calls => pass.candidates 0 (fun _ => false) #[] first = .ok calls t
    | .error (.plannerIO err) => pass.candidates 0 (fun _ => false) #[] first = .error err t
    | _ => True
  /-- World after reading the page reference in the completion callback. -/
  marker : World
  /-- Clear the reference after considering the page. -/
  reset : IO Unit
  /-- The callback uses this page, clears it on success and leaves the local plan unchanged. -/
  callback : ∀ p, finish offers p before =
    (do advancePage page offers.snapshot false none; reset; pure .disabled : IO (PhaseAdvice.Advice offers.snapshot p)) marker

namespace Visit

variable (v : Visit c j planning s)

/-- The exact cursor write for this registration. -/
public def compare : IO Bool := v.page.cursor.advance (Lean.toJson (v.page.position.advance c.key.request)).compress

private theorem callback_eq (p : Snapshot.Plan) :
    v.finish v.offers p v.before = (do discard v.compare; v.reset; pure .disabled : IO (PhaseAdvice.Advice v.offers.snapshot p)) v.marker := by
  rw [v.callback, local_eq]; simp [v.fetched, last, compare, show v.row.key = c.key from congrArg (fun x : Call => x.key) v.same]

private theorem interrupted {err : IO.Error} (down : v.compare v.marker = .error err t) :
    reconcilePass j a planning auth s = ⟨#[.candidateReadFailed err], t⟩ := by
  refine failed v.entered (v.captured (.error (.plannerIO err)) t ?_)
  obtain ⟨p, _, _, _, hinv⟩ := invoke_prefix v.ready v.finish v.before
  have reply : Planning.invoke v.offers localPlan (some v.finish) v.before = .error err t := by
    rw [hinv, ExceptT.run_bind]; refine EIO.bind_of_error _ ?_; change (Except.ok <$> v.finish v.offers p) v.before = .error err t
    rw [map_eq_pure_bind]; refine EIO.bind_of_error _ ?_; rw [v.callback_eq]; refine EIO.bind_of_error _ ?_
    rw [Functor.discard, LawfulFunctor.map_const]; exact EIO.map_of_error _ down
  simp only [Planning.candidates, BaseIO.bind_eq, BaseIO.pure_eq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, EIO.toBaseIO_eq_error.mpr reply]; rfl

private theorem dispatch {m g u : World} (won : v.compare v.marker = .ok true m)
    (reset : v.reset m = .ok () t) (go : IO.checkCanceled t = ⟨false, g⟩)
    (allow : ∀ action, auth c action g = .ok (some (action u).val) (action u).state) :
    let attempt := PreparedGrant.run j a c u; reconcilePass j a planning auth s = ⟨#[.submission c attempt.val], attempt.state⟩ := by
  refine sent v.entered (v.captured (.ok #[c]) t ?_) go allow
  obtain ⟨p, _, ok, selected, hinv⟩ := invoke_prefix v.ready v.finish v.before
  have reply : Planning.invoke v.offers localPlan (some v.finish) v.before = .ok (.ok (p, none)) t := by
    rw [hinv, ExceptT.run_bind]
    have hd : v.finish v.offers p v.before = .ok .disabled t := by
      rw [v.callback_eq, EIO.bind_of_ok _ (EIO.discard_ok_iff.mpr ⟨true, won⟩), EIO.bind_of_ok _ reset]; exact EIO.pure_eq _ t
    erw [EIO.bind_of_ok _ (ExceptT.lift_ok_iff.mpr hd)]; dsimp only [ExceptT.bindCont, PhaseAdvice.Advice.result]; split <;> exact EIO.pure_eq _ t
  simp only [Planning.candidates, BaseIO.bind_eq, BaseIO.pure_eq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, EIO.toBaseIO_eq_ok.mpr reply]
  simp only [Except.mapError, Except.bind, Bind.bind, id, ok, selected]
  simp [Array.mapM_eq_mapM_toList, List.mapM_cons, v.ready.bound, Except.map]

end Visit

/-- Model a fresh one-slot admission with one allocation per generation.
Authorization and eligibility are checked by the enclosing protected port. -/
public abbrev Pool := ReservedGrant.State Key Unit UInt64 UInt64 Unit String

/-- One unit of total pool capacity. -/
public abbrev one (_ : Unit) (_ : Unit) : Nat := 1
/-- Every dispatched generation costs one unit. -/
public abbrev charge (_ : Unit) (_ : Key) (_ : Unit) : Nat := 1
/-- The caller already holds independent policy authorization. -/
public abbrev accept (_ : Reservation.State Key Unit) (_ : Reservation.Proposal Key (Key × UInt64 × Unit)) := True

@[expose] public def proposal (c : Call) : GrantRecovery.Request UInt64 (ReservedGrant.Placement Key Unit String) :=
  ⟨c.request.claimant, c.request.expected, ⟨(), [c.key], c.request.descriptor⟩⟩

/-- Reference result at the actual protected comparison. -/
@[expose] public def answer (pool : Pool) (c : Call) : ReservedGrant.Result :=
  (pool.reserveGrant one charge accept accept c.key c.operation (proposal c)).1

/-- The live admission wrapper reserves the generation before the
protected grant. The store may recheck the caller at that boundary. -/
public def reserving (a : ReservedStore UInt64 UInt64 String D R) : ReservedStore UInt64 UInt64 String D R :=
  {a with grant := fun key op request => do a.reserve key; a.grant key op request}

local notation "Events" => Array (AdmissionLoop.Observation UInt64 UInt64 String)

/-- Project two admission turns across a reported outage. The intervening
service handles the diagnostic, waits and reopens the same history. An
unreturned service or a cancellation provides no retry guarantee. -/
public def retry (first : BaseIO Events) (resume : IO.Error → IO Unit) (next : BaseIO Events) : BaseIO (Except IO.Error Events) := do
  let log ← first
  let some err := log.findSome? AdmissionLoop.Observation.unavailable | return .ok log
  match ← (resume err).toBaseIO with
  | .error cause => return .error cause
  | .ok () => return .ok (← next)

/-- Two serviced turns in one protected history. A failing cursor write
interrupts the first before preparation. A fresh visit of the same call
with a winning comparison and available capacity settles assignment zero.
The retry driver and repository adapters must supply the intervening wake,
faithful projections and authority responses. -/
public theorem after_failure
    {j₀ : Journal} {a₀ : ReservedStore UInt64 UInt64 String D R}
    {plan₀ : IO (PlanningPass UInt64 UInt64 String)} {auth₀ : Authorize UInt64 UInt64 String}
    {s₀ t₀ m g u v w x y : World} {err : IO.Error}
    (prior : Visit c j₀ plan₀ s₀) (down : prior.compare prior.marker = .error err t₀)
    (resume : IO.Error → IO Unit) (wake : resume err t₀ = .ok () s)
    (later : Visit c j planning s) (won : later.compare later.marker = .ok true m)
    (reset : later.reset m = .ok () t) (go : IO.checkCanceled t = ⟨false, g⟩)
    (allow : ∀ action, auth c action g = .ok (some (action u).val) (action u).state)
    (prepared : j.prepare c u = .ok .pending v) (reserve : a.reserve c.key v = .ok () w)
    (pool : Pool) (free : pool.reservation.held = ∅) (fresh : pool.completion.records (c.key, c.operation) = none)
    (reserved : pool.completion.authority c.key = .pending none)
    (compare : a.grant c.key c.operation c.request w = .ok (answer pool c) x)
    (write : j.settle c (answer pool c) x = .ok .settled y) :
    reconcilePass j₀ (reserving a₀) plan₀ auth₀ s₀ = ⟨#[.candidateReadFailed err], t₀⟩ ∧
    ∃ trace : ReservationGrantTrace.Run c, trace.result = .ok (.grant (.recorded (.granted 0))) ∧
      retry (reconcilePass j₀ (reserving a₀) plan₀ auth₀) resume (reconcilePass j (reserving a) planning auth) s₀ =
        ⟨.ok #[.submission c (.submitted trace (some (.ok .settled)))], y⟩ := by
  have failedPass := prior.interrupted (a := reserving a₀) (auth := auth₀) down
  have first : c.request.expected = none := by rw [← later.same]; rfl
  have good : answer pool c = .grant (.recorded (.granted 0)) :=
    (pool.fresh_grant_iff one charge accept accept c.key c.operation (proposal c) 0 fresh).mpr
      ⟨by simp [Reservation.State.admissible, ReservedGrant.State.reservationProposal, proposal, free, Capacity.withinCapacity, Capacity.load, one, charge, accept],
       by simp [Authorized.State.assign, proposal, reserved, first]⟩
  rw [good] at compare write
  have reply : (reserving a).grant c.key c.operation c.request v = .ok (.grant (.recorded (.granted 0))) x := by simp only [reserving, EIO.bind_of_ok _ reserve, compare]
  let attempt := ReservationGrantTrace.run (reserving a) c v
  have hr : attempt.val.result = .ok (.grant (.recorded (.granted 0))) := by
    simp [attempt, ReservationGrantTrace.run, ReservationGrantTrace.submit, BaseIO.bind_eq, ReservationGrantTrace.Run.result, ReservationGrantTrace.data, recorded reply, BaseIO.pure_eq]
  have hs : attempt.state = x := by simp [attempt, ReservationGrantTrace.run, ReservationGrantTrace.submit, BaseIO.bind_eq, recorded reply, BaseIO.pure_eq]
  have recordedNow : PreparedGrant.run j (reserving a) c u = ⟨.submitted attempt.val (some (.ok .settled)), y⟩ := by
    unfold attempt at hr hs; simp only [PreparedGrant.run, BaseIO.bind_eq, recorded prepared, hr, hs, recorded write, BaseIO.pure_eq]; rfl
  have again := later.dispatch (a := reserving a) won reset go allow
  have bad : (#[AdmissionLoop.Observation.candidateReadFailed (OperationId := UInt64) (Claimant := UInt64) (Descriptor := String) err]).findSome? AdmissionLoop.Observation.unavailable = some err :=
    by simp [AdmissionLoop.Observation.unavailable]
  exact ⟨failedPass, attempt.val, hr, by simp only [retry, BaseIO.bind_eq, failedPass, bad, recorded wake, again, recordedNow, BaseIO.pure_eq]⟩

end Retry

end Hydra.Controller.DurableQueue.RegistrationService

/-! ### Pin observation decoding -/

namespace Hydra.Controller.DurableQueue.Pins

open Hydra.Agent.ReservationScope

/-- A successful observation preserves both wire identities from the
same ledger row. The registration binding must match and any supplied
source pin must name that scope. -/
public theorem decode_ok {registrations observation : String}
    {identity : Hydra.Agent.ReservationIdentity} (ok : decode registrations observation = some identity) :
    ∃ evaluation realization pin row,
      registrations.splitOn ":" = [evaluation, realization, pin] ∧
      observation.splitOn "\n" = [evaluation ++ ":" ++ realization, row] ∧
      row.splitOn ":" = [identity.history, identity.scope] ∧
      identity.domain = "hydra_resource_reserved" ∧ evaluation ≠ realization ∧
      valid evaluation = true ∧ valid realization = true ∧
      valid identity.history = true ∧ valid identity.scope = true ∧
      (pin = "-" ∨ pin = identity.scope) := by
  unfold decode at ok
  repeat (split at ok <;> try contradiction)
  simp [guard, and_assoc] at ok
  repeat (split at ok <;> try contradiction)
  obtain ⟨rfl, h₁, h₂, different⟩ := ‹_ ∧ _ ∧ _ ∧ _›; cases ok
  exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, rfl, different, h₁, h₂, by assumption⟩

end Hydra.Controller.DurableQueue.Pins

/-! ### Report grant receipts -/

namespace Hydra.Controller.DurableQueue.ReportGrant

open Hydra.Completion Hydra.Evaluator Hydra.Controller.ReportMaterialization Hydra.WP Std.WP
open Hydra.Controller.GrantRecoveryTrace (reserving)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Lean (Json)

set_option experimental.vcgen true

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Limits" => Array ResourceReservation.Limit
local notation "Store" => ReservedStore UInt64 UInt64 String
local notation "Routes" => IO (LiveAdmission.Routes UInt64 UInt64 String)
local notation "Log" => GrantProposalJournal.Journal UInt64 UInt64 String
local notation "State" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray

variable {sqlite registrations : System.FilePath} {scopes : Array String}
    {limits : Limits} {binding : RegistrationBinding} {policy : Option RealizationEligibility.Policy}
    {routes : Routes} {journal : Log} {authority : Store} {call : Call} {s t : World}

/-- The scheduler's opened guard reuses the registration path for the
source observation and the reservation path and lineage for authorization. -/
public theorem opened {ledger : System.FilePath} {vector : Bool} {lineage : LedgerLineage}
    (ok : SQLiteIdentity.openBinding sqlite registrations ledger vector lineage s = .ok binding t) :
    binding.observe = SQLiteIdentity.observe sqlite registrations ∧
    binding.authorize = SQLiteIdentity.authorize sqlite ledger lineage vector := by
  apply Triple.of_ok ok; unfold SQLiteIdentity.openBinding; vcgen <;> subst_vars <;> rfl

/-- A submission observation in the named, paged queue with no withdrawals.
The inner planner action uses live admission's reserve-then-grant store. -/
public def Submitted (sqlite registrations : System.FilePath) (scopes : Array String)
    (limits : Limits) (binding : RegistrationBinding) (policy : Option RealizationEligibility.Policy)
    (routes : Routes) (journal : Log) (authority : Store) (call : Call) (result : PreparedGrant.Result call)
    (s t : World) : Prop :=
  AdmissionLoop.submit journal (reserving authority)
    (LiveAdmission.Routes.guard routes (authorizeSubmission binding {} (boundByKey sqlite registrations scopes (.named limits)) policy)) call s =
      ⟨.submission call result, t⟩

open Hydra.Protocol.ReportMaterialization (recorded)

/-- The by-key read belongs to a valid registry extending the represented
history after the report registrations. This is a provider obligation. -/
public def Continued (sqlite registrations : System.FilePath) (view : World → State → Prop)
    (after : World) (routes : Routes) (call : Call) (s : World) : Prop :=
  ∀ final, view after final → ∀ ready a, routes s = .ok ready a → ready call = true →
    ∀ intent b, SQLiteRealizationRegistration.byKey sqlite registrations call.key a = .ok (some intent) b →
      ∃ state, state.Valid ∧ Runtime.Keeps final state ∧ recorded state intent call.key

/-- On a submitted grant, recover the particular parent receipt at the
call's key. Authorization, preparation, reservation and grant are consecutive
at the indicated states. A grant can replay an earlier assignment. -/
public theorem Submitted.receipt {trace : ReservationGrantTrace.Run call} {assignment : Nat}
    {settled} {registry : Writer} {start finish : World} {pairs : List (SelectedIntent × Key)}
    {intent : SelectedIntent} {view : World → State → Prop} {initial : State} {report : RealizationEnrollment.Citation}
    (sent : Submitted sqlite registrations scopes limits binding policy routes journal authority call (.submitted trace settled) s t)
    (won : trace.result = .ok (.grant (.recorded (.granted assignment)))) (realization : isEvaluationRequest call.key.request = false)
    (calls : Runtime.Rounds registry (fun _ _ => pure ()) start pairs finish) (member : (intent, call.key) ∈ pairs)
    (beginning : view start initial) (sound : Runtime.Reflects view registry (fun _ _ => pure ()))
    (history : Continued sqlite registrations view finish routes call s)
    (codec : ∀ text json, String.fromUTF8? intent.evidence = some text → Json.parse text = .ok json →
      RealizationEnrollment.citation json = .ok (some report)) :
    ∃ ready a b c source cut d e f g text json offers,
      routes s = .ok ready a ∧ ready call = true ∧
      SQLiteRealizationRegistration.byKey sqlite registrations call.key a = .ok (some intent) b ∧
      String.fromUTF8? intent.evidence = some text ∧ Json.parse text = .ok json ∧
      (Capacity.Mode.named limits).decodePlacements json = .ok offers ∧ RealizationEnrollment.citation json = .ok (some report) ∧
      hasExactOffer (RealizationEnrollment.filter intent (some report) offers) call = true ∧
      (match policy with | none => b = c | some check => check.allows firstRealization call b = .ok true c) ∧
      binding.observe c = .ok source cut ∧ binding.permitted source ∧ binding.authorize cut = .ok binding.expected d ∧
      journal.prepare call d = .ok .pending e ∧ authority.reserve call.key e = .ok () f ∧
      authority.grant call.key call.operation call.request f = .ok (.grant (.recorded (.granted assignment))) g := by
  have guarded : LiveAdmission.Routes.guard routes (authorizeSubmission binding {}
      (boundByKey sqlite registrations scopes (.named limits)) policy) call (PreparedGrant.run journal (reserving authority) call) s =
      .ok (some (.submitted trace settled)) t := by
    unfold Submitted AdmissionLoop.submit at sent; rw [BaseIO.bind_eq] at sent
    cases hact : LiveAdmission.Routes.guard routes (authorizeSubmission binding {} (boundByKey sqlite registrations scopes (.named limits)) policy) call
        (PreparedGrant.run journal (reserving authority) call) s with
    | error => rw [EIO.toBaseIO_eq_error.mpr hact] at sent; simp [BaseIO.pure_eq] at sent
    | ok opt => rw [EIO.toBaseIO_eq_ok.mpr hact] at sent; cases opt <;> simp [BaseIO.pure_eq] at sent; obtain ⟨rfl, rfl⟩ := sent; rfl
  obtain ⟨ready, a, route, available, ok⟩ := (LiveAdmission.Routes.guard_some_iff _ _ _ _ _ _ _).mp guarded
  have step1 : ∃ b c d other offers placed,
      SQLiteRealizationRegistration.byKey sqlite registrations call.key a = .ok (some other) b ∧
      realizationPlacements (.named limits) other b = .ok offers placed ∧ hasExactOffer offers call = true ∧
      (match policy with | none => placed = c | some check => check.allows firstRealization call placed = .ok true c) ∧
      binding.verify c = .ok () d ∧ PreparedGrant.run journal (reserving authority) call d = ⟨.submitted trace settled, t⟩ := by
    apply Triple.of_ok ok; unfold authorizeSubmission withdraws boundByKey; simp only [realization, Bool.false_eq_true, ↓reduceIte]
    vcgen <;> try (exfalso; grind)
    all_goals subst_vars; cases (by assumption : some _ = some _)
    · exact ⟨_, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
    · cases ‹Option RealizationEligibility.Policy› with
      | some p => exact (‹∀ q : RealizationEligibility.Policy, some p = some q → False› p rfl).elim
      | none => exact ⟨_, _, _, _, _, _, ‹_›, ‹_›, ‹_›, rfl, ‹_›, ‹_›⟩
  obtain ⟨b, c, d, other, offers, placed, read, placedOk, offered, eligible, pinned, submission⟩ := step1
  obtain ⟨source, cut, observed, matchesOrigin, ledger⟩ := RegistrationBinding.verified pinned
  obtain ⟨e, pending, hres⟩ : ∃ e, journal.prepare call d = .ok .pending e ∧ (ReservationGrantTrace.run (reserving authority) call e).val.result = trace.result := by
    apply Triple.of_BaseIO submission; unfold PreparedGrant.run; vcgen <;> grind
  have grant := (GrantRecoveryTrace.run_at (reserving authority) call e).1; rw [hres, won] at grant
  obtain ⟨f, g, reserved, issued⟩ : ∃ f g, authority.reserve call.key e = .ok () f ∧
      authority.grant call.key call.operation call.request f = .ok (.grant (.recorded (.granted assignment))) g := by
    cases h : (reserving authority).grant call.key call.operation call.request e with
    | error => rw [EIO.toBaseIO_eq_error.mpr h] at grant; cases grant
    | ok _ _ => rw [EIO.toBaseIO_eq_ok.mpr h] at grant; cases grant; apply Triple.of_ok h; unfold reserving; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  obtain ⟨text, json, offers, citation, raw, parsed, placement, decoded, rfl, rfl⟩ :=
    EnrollmentPlacements.placements_nonempty_realization (show offers ≠ #[] by rintro rfl; simp [hasExactOffer] at offered)
      (by simpa [realizationPlacements] using placedOk)
  obtain ⟨final, done, _, retained⟩ := calls.retained beginning sound
  obtain ⟨current, valid, kept, rec⟩ := history final done ready a route available other b read
  obtain ⟨origin, _, _⟩ := intent; obtain ⟨otherOrigin, _, _⟩ := other
  have same : origin = otherOrigin := valid.2 _ _ _ _ (kept _ _ (retained _ member)) rec rfl; subst otherOrigin
  obtain ⟨rfl, rfl, _⟩ := Hydra.Realization.Registration.Binding.mk.inj (Option.some.inj ((kept _ _ (retained _ member)).symm.trans rec))
  cases (Except.ok.inj (decoded.symm.trans (codec text json raw parsed)))
  exact ⟨ready, a, b, c, source, cut, d, e, f, g, text, json, offers, route, available, read, raw, parsed,
    placement, decoded, offered, eligible, observed, matchesOrigin, ledger, pending, reserved, issued⟩

end Hydra.Controller.DurableQueue.ReportGrant
