module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Find

/-! Ordered keyset scanning, cursor advancement, finite-cut coverage, and
held-grant revisit bounds. -/

namespace Hydra.Semantics.KeysetScan

section Scan

variable {Row Key : Type*} [LinearOrder Key]

/-- The retained rows strictly after a cursor. -/
@[expose] public def pending (key : Row → Key) (after : Key) (history : List Row) : List Row :=
  history.filter fun row => decide (after < key row)

private theorem pending_append (key : Row → Key) (after : Key) (left right : List Row) :
    pending key after (left ++ right) = pending key after left ++ pending key after right :=
  List.filter_append left right

/-- An exact keyset page from a single ordered snapshot. -/
@[expose] public def page (key : Row → Key) (after : Key) (limit : Nat) (visible : List Row) : List Row :=
  (pending key after visible).take limit

/-- Advance to the last confirmed key, or keep the cursor if no row was confirmed. -/
@[expose] public def advance (key : Row → Key) (after : Key) (confirmed : List Row) : Key :=
  (confirmed.getLast?.map key).getD after

/-- Restricting a page to a fixed cut recovers its exact page at that cut even
when a later snapshot contains additional rows above the cut. -/
public theorem page_at_cut (key : Row → Key) (after cut : Key) (limit : Nat)
    (retained newer : List Row) (below : ∀ row ∈ retained, key row ≤ cut)
    (above : ∀ row ∈ newer, cut < key row) :
    (page key after limit (retained ++ newer)).takeWhile (fun row => decide (key row ≤ cut)) =
      page key after limit retained := by
  unfold page pending
  rw [← List.take_takeWhile, List.filter_append,
    List.takeWhile_append_of_pos (fun r hr => decide_eq_true (below r (List.mem_filter.mp hr).1))]
  cases e : newer.filter (fun r => decide (after < key r)) with
  | nil => simp
  | cons r tail =>
    have hr : r ∈ newer := (List.mem_filter.mp (e.symm ▸ List.mem_cons_self)).1
    simp [not_le_of_gt (above r hr)]

/-- With a positive page limit, an empty page at the cut means that the
original inventory has no remaining rows after this cursor. -/
public theorem page_at_cut_empty_iff (key : Row → Key) (after cut : Key) (limit : Nat)
    (retained newer : List Row) (positive : 0 < limit)
    (below : ∀ row ∈ retained, key row ≤ cut) (above : ∀ row ∈ newer, cut < key row) :
    (page key after limit (retained ++ newer)).takeWhile (fun row => decide (key row ≤ cut)) = [] ↔
      pending key after retained = [] := by
  rw [page_at_cut key after cut limit retained newer below above]
  simp [page, List.take_eq_nil_iff, Nat.ne_of_gt positive]

/-- A confirmed prefix and the inventory seen at the advanced cursor
partition the original pending inventory, in order and with the original rows. -/
public theorem confirmed_prefix (key : Row → Key) (after : Key) (history confirmed : List Row)
    (ordered : history.Pairwise (fun left right => key left < key right))
    (initial : confirmed <+: pending key after history) :
    pending key after history = confirmed ++ pending key (advance key after confirmed) history := by
  cases last : confirmed.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp last
    simp [empty, advance]
  | some row =>
    let rest := (pending key after history).drop confirmed.length
    have split : confirmed ++ rest = pending key after history := List.prefix_iff_eq_append.mp initial
    have joined : (confirmed ++ rest).Pairwise (fun left right => key left < key right) := by
      rw [split]
      exact ordered.filter _
    obtain ⟨orderedConfirmed, _, cross⟩ := List.pairwise_append.mp joined
    obtain ⟨previous, confirmedEq⟩ := List.getLast?_eq_some_iff.mp last
    have inConfirmed : row ∈ confirmed := by simp [confirmedEq]
    have afterRow : after < key row := of_decide_eq_true ((List.mem_filter.mp (initial.mem inConfirmed)).2)
    have noAccepted : confirmed.filter (fun r => decide (key row < key r)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      rw [confirmedEq, List.mem_append, List.mem_singleton] at hr
      rcases hr with earlier | same
      · have sorted := confirmedEq ▸ orderedConfirmed
        have before := (List.pairwise_append.mp sorted).2.2 r earlier row (by simp)
        simp [not_lt_of_ge (le_of_lt before)]
      · simp [same]
    have keepRest : rest.filter (fun r => decide (key row < key r)) = rest :=
      List.filter_eq_self.mpr fun r hr => decide_eq_true (cross row inConfirmed r hr)
    have singleFilter : (pending key after history).filter (fun r => decide (key row < key r)) =
        pending key (key row) history := by
      simp only [pending, List.filter_filter]
      congr 1
      funext r
      by_cases newer : key row < key r
      · simp [newer, afterRow.trans newer]
      · simp [newer]
    have tail : pending key (key row) history = rest := by
      rw [← singleFilter, ← split, List.filter_append, noAccepted, keepRest, List.nil_append]
    simpa [advance, last, tail] using split.symm

/-- Advancing the cursor by any confirmed prefix produces the continuation page
from the dropped pending suffix. -/
public theorem page_continuation (key : Row → Key) (after : Key) (nextLimit : Nat)
    (history confirmed : List Row)
    (ordered : history.Pairwise (fun left right => key left < key right))
    (initial : confirmed <+: pending key after history) :
    page key (advance key after confirmed) nextLimit history =
      ((pending key after history).drop confirmed.length).take nextLimit := by
  have split := confirmed_prefix key after history confirmed ordered initial
  rw [split, List.drop_append]
  simp [page]

/-- Submitting just a confirmed prefix of the page at a fixed cut preserves
the unconfirmed remainder at that cut and the exact next bounded page. -/
public theorem resume_at_cut (key : Row → Key) (after cut : Key) (limit nextLimit : Nat)
    (retained firstNewer nextNewer confirmed : List Row)
    (ordered : retained.Pairwise (fun left right => key left < key right))
    (below : ∀ row ∈ retained, key row ≤ cut)
    (firstAbove : ∀ row ∈ firstNewer, cut < key row) (nextAbove : ∀ row ∈ nextNewer, cut < key row)
    (accepted : confirmed <+:
      (page key after limit (retained ++ firstNewer)).takeWhile (fun row => decide (key row ≤ cut))) :
    pending key after retained = confirmed ++ pending key (advance key after confirmed) retained ∧
      (page key (advance key after confirmed) nextLimit (retained ++ nextNewer)).takeWhile
        (fun row => decide (key row ≤ cut)) = ((pending key after retained).drop confirmed.length).take nextLimit := by
  rw [page_at_cut key after cut limit retained firstNewer below firstAbove] at accepted
  have initial := accepted.trans (List.take_prefix limit (pending key after retained))
  refine ⟨confirmed_prefix key after retained confirmed ordered initial, ?_⟩
  rw [page_at_cut key (advance key after confirmed) cut nextLimit retained nextNewer below nextAbove]
  exact page_continuation key after nextLimit retained confirmed ordered initial

/-- If every nonempty remainder eventually has some confirmed progress,
finitely many steps recover the entire original sequence of rows. -/
public theorem eventual_coverage {Row : Type*} (remaining confirmed : Nat → List Row)
    (step : ∀ n, remaining n = confirmed n ++ remaining (n + 1))
    (eventual : ∀ n, remaining n ≠ [] → ∃ later ≥ n, confirmed later ≠ []) :
    ∃ n, (List.range n).flatMap confirmed = remaining 0 := by
  classical
  have sizes (n : Nat) : (remaining n).length = (confirmed n).length + (remaining (n + 1)).length := by
    conv_lhs => rw [step n, List.length_append]
  have decreasing : Antitone (fun n => (remaining n).length) :=
    antitone_nat_of_succ_le fun n => by have h := sizes n; omega
  let occurs := fun size : Nat => ∃ n, (remaining n).length = size
  have existsSize : ∃ size, occurs size := ⟨(remaining 0).length, 0, rfl⟩
  obtain ⟨last, minLength⟩ := Nat.find_spec existsSize
  change (remaining last).length = Nat.find existsSize at minLength
  have drained : remaining last = [] := by
    by_contra notEmpty
    obtain ⟨later, time, accepted⟩ := eventual last notEmpty
    have progress := List.length_pos_iff.mpr accepted
    have laterLength : (remaining later).length ≤ (remaining last).length := decreasing time
    have stepLength := sizes later
    have minimum := Nat.find_min' existsSize (m := (remaining (later + 1)).length) ⟨later + 1, rfl⟩
    omega
  have history (n : Nat) : (List.range n).flatMap confirmed ++ remaining n = remaining 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.range_succ, List.flatMap_append, List.append_assoc, ← step n] using ih
  exact ⟨last, by simpa [drained] using history last⟩

/-- Original rows in global order of winning comparisons before slot `n`. -/
@[expose] public def winsBefore (win : Nat → Option Row) (n : Nat) : List Row :=
  (List.range n).flatMap fun i => (win i).toList

private theorem win_at_rank {Row : Type*} {win : Nat → Option Row} {n k : Nat} {row : Row}
    (atRank : (winsBefore win n)[k]? = some row) :
    ∃ i < n, (winsBefore win i).length = k ∧ win i = some row := by
  induction n with
  | zero => simp [winsBefore] at atRank
  | succ n ih =>
    have step : winsBefore win (n + 1) = winsBefore win n ++ (win n).toList := by
      simp [winsBefore, List.range_succ]
    rw [step] at atRank
    by_cases earlier : k < (winsBefore win n).length
    · rw [List.getElem?_append_left earlier] at atRank
      obtain ⟨i, lt, found⟩ := ih atRank
      exact ⟨i, by omega, found⟩
    rw [List.getElem?_append_right (by omega)] at atRank
    cases h : win n with
    | none => simp [h] at atRank
    | some x =>
      simp only [h, Option.toList_some, List.getElem?_singleton] at atRank
      split at atRank
      · exact ⟨n, by omega, by omega, h.trans atRank⟩
      · contradiction

/-- One traversal of an immutable cut. If each nonempty remainder eventually sees another
win, the winners recover the original suffix and match attempts by zero-based rank. -/
public theorem attempted_at_cut (key : Row → Key) (cut : Key) (retained : List Row)
    (newer : Nat → List Row) (cursor : Nat → Key) (win : Nat → Option Row)
    (attempted : Nat → Row → Prop)
    (ordered : retained.Pairwise (fun a b => key a < key b))
    (below : ∀ row ∈ retained, key row ≤ cut)
    (above : ∀ n, ∀ row ∈ newer n, cut < key row)
    (visit : ∀ n row, win n = some row → attempted n row ∧ key row ≤ cut ∧
      row ∈ page key (cursor n) 1 (retained ++ newer n))
    (step : ∀ n, cursor (n + 1) = advance key (cursor n) (win n).toList)
    (eventual : ∀ n, pending key (cursor n) retained ≠ [] → ∃ i ≥ n, win i ≠ none) :
    ∃ n, winsBefore win n = pending key (cursor 0) retained ∧
      ∀ k row, (pending key (cursor 0) retained)[k]? = some row →
        ∃ i < n, (winsBefore win i).length = k ∧ win i = some row ∧ attempted i row := by
  have prefixAt (n : Nat) : (win n).toList <+: pending key (cursor n) retained := by
    cases won : win n with
    | none => simp
    | some row =>
      obtain ⟨_, bound, member⟩ := visit n row won
      have exactPage : page key (cursor n) 1 (retained ++ newer n) = [row] := by
        unfold page at member ⊢
        rw [List.take_one] at member ⊢
        cases h : (pending key (cursor n) (retained ++ newer n)).head? <;>
          simp [h] at member ⊢
        exact member.symm
      have atCut := page_at_cut key (cursor n) cut 1 retained (newer n) below (above n)
      rw [exactPage] at atCut
      simp [bound] at atCut
      change [row] <+: pending key (cursor n) retained
      rw [atCut]
      exact List.take_prefix 1 (pending key (cursor n) retained)
  have splitAt (n : Nat) : pending key (cursor n) retained =
      (win n).toList ++ pending key (cursor (n + 1)) retained := by
    rw [step]
    exact confirmed_prefix key _ _ _ ordered (prefixAt n)
  obtain ⟨n, covered⟩ := eventual_coverage _ _ splitAt (by simpa using eventual)
  refine ⟨n, covered, ?_⟩
  intro k row listed
  rw [← covered] at listed
  obtain ⟨i, lt, rank, hit⟩ := win_at_rank (win := win) (n := n) listed
  exact ⟨i, lt, rank, hit, (visit i row hit).1⟩

/-- A retained row whose key matches an independent lower bound on
all eligible keys is the exact width-one page. -/
public theorem page_of_least (key : Row → Key) (after least : Key) (retained newer : List Row)
    (ordered : retained.Pairwise (fun a b => key a < key b))
    (row : Row) (member : row ∈ retained) (ahead : after < key row)
    (same : key row = least) (minimum : ∀ r ∈ retained, after < key r → least ≤ key r) :
    page key after 1 (retained ++ newer) = [row] := by
  have listed : row ∈ pending key after retained :=
    List.mem_filter.mpr ⟨member, decide_eq_true ahead⟩
  have sorted : (pending key after retained).Pairwise (fun a b => key a < key b) :=
    ordered.filter _
  unfold page
  rw [pending_append]
  cases seen : pending key after retained with
  | nil => simp [seen] at listed
  | cons first tail =>
    have eligible : first ∈ pending key after retained := by simp [seen]
    obtain ⟨found, later⟩ := List.mem_filter.mp eligible
    rw [seen] at listed sorted
    rcases List.mem_cons.mp listed with rfl | skipped
    · rfl
    have lt := (List.pairwise_cons.mp sorted).1 row skipped
    exact False.elim (not_lt_of_ge (same ▸ minimum first found (of_decide_eq_true later)) lt)

/-- Rank attempts using the selected row and a faithful minimum instead
of assuming a complete page. -/
public theorem attempted_of_least (key : Row → Key) (cut : Key) (retained : List Row)
    (newer : Nat → List Row) (cursor : Nat → Key) (win : Nat → Option Row)
    (attempted : Nat → Row → Prop)
    (ordered : retained.Pairwise (fun a b => key a < key b))
    (below : ∀ row ∈ retained, key row ≤ cut)
    (above : ∀ n, ∀ row ∈ newer n, cut < key row)
    (visit : ∀ n row, win n = some row → attempted n row ∧
      row ∈ retained ++ newer n ∧ cursor n < key row ∧ key row ≤ cut ∧
      ∀ r ∈ retained, cursor n < key r → key row ≤ key r)
    (step : ∀ n, cursor (n + 1) = advance key (cursor n) (win n).toList)
    (eventual : ∀ n, pending key (cursor n) retained ≠ [] → ∃ i ≥ n, win i ≠ none) :
    ∃ n, winsBefore win n = pending key (cursor 0) retained ∧
      ∀ k row, (pending key (cursor 0) retained)[k]? = some row →
        ∃ i < n, (winsBefore win i).length = k ∧ win i = some row ∧ attempted i row := by
  refine attempted_at_cut key cut retained newer cursor win attempted ordered below above ?_ step eventual
  intro n row won
  obtain ⟨tried, member, ahead, bound, least⟩ := visit n row won
  have kept := (List.mem_append.mp member).resolve_right fun late =>
    not_lt_of_ge bound (above n row late)
  exact ⟨tried, bound, by rw [page_of_least key _ _ _ _ ordered row kept ahead rfl least]; simp⟩

end Scan

section RelScan

/-- Pagination on any list ordered by an asymmetric decidable relation `lt`
concatenates the confirmed prefix with the next filtered page without skipping
or duplicating items. -/
public theorem take_add_filter_lt {α : Type*} (lt : α → α → Bool) (items : List α) (n m : Nat)
    {r : α} (irrefl : ∀ x, lt x x = false)
    (ordered : items.Pairwise fun a b => lt a b = true ∧ lt b a = false)
    (last : (items.take n).getLast? = some r) :
    items.take n ++ ((items.filter fun b => lt r b).take m) = items.take (n + m) := by
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
  have eq : pre ++ [r] ++ items.drop n = items := by
    rw [← split]
    exact List.take_append_drop n _
  have sorted := ordered
  rw [← eq] at sorted
  obtain ⟨front, _, cross⟩ := List.pairwise_append.mp sorted
  have earlier := (List.pairwise_append.mp front).2.2
  have suffix : (items.filter fun b => lt r b) = items.drop n := by
    conv => lhs; rw [← eq]
    rw [List.filter_append, List.filter_eq_nil_iff.mpr, List.nil_append, List.filter_eq_self.mpr]
    · exact fun b mem => (cross r (by simp) b mem).1
    · intro a mem
      rcases List.mem_append.mp mem with h | h
      · exact Bool.not_eq_true _ |>.mpr (by simpa using (earlier a h r (by simp)).2)
      · obtain rfl := List.mem_singleton.mp h
        simp [irrefl]
  rw [List.take_add, suffix]

end RelScan

section FiniteCut

variable {Key : Type*} [LinearOrder Key]

/-- Count successful cursor advances at a fixed cut when the visible inventory
changes within a finite set of possible keys. -/
public theorem coverage_at_finite_cut (keys : Finset Key) (visible : Nat → List Key)
    (cursor : Nat → Key) (limit : Nat → Nat)
    (bounded : ∀ n, ∀ k ∈ visible n, k ∈ keys)
    (ordered : ∀ n, (visible n).Pairwise (· < ·))
    (positive : ∀ n, 0 < limit n)
    (step : ∀ n, page id (cursor n) (limit n) (visible n) ≠ [] →
      cursor (n + 1) = advance id (cursor n) (page id (cursor n) (limit n) (visible n))) :
    let rows := fun n => page id (cursor n) (limit n) (visible n)
    ∃ n ≤ keys.card, rows n = [] ∧ (∀ m < n, rows m ≠ []) ∧
      ∀ k, cursor 0 < k → (∀ m ≤ n, k ∈ visible m) → ∃ m < n, k ∈ rows m := by
  classical
  intro rows
  let remaining := fun n => keys.filter (cursor n < ·)
  have decreases (n : Nat) (present : rows n ≠ []) :
      (remaining (n + 1)).card < (remaining n).card := by
    obtain ⟨k, last⟩ := Option.ne_none_iff_exists'.mp
      (mt List.getLast?_eq_none_iff.mp present)
    have mem : k ∈ rows n := List.mem_of_getLast? last
    have inSuffix := List.mem_filter.mp (List.mem_of_mem_take mem)
    have ahead : cursor n < k := of_decide_eq_true inSuffix.2
    have next : cursor (n + 1) = k := by
      rw [step n present]
      change advance id (cursor n) (rows n) = k
      simp [advance, last]
    apply Finset.card_lt_card
    refine ⟨fun j hj => ?_, fun sub => ?_⟩
    · obtain ⟨bound, later⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨bound, ahead.trans (next ▸ later)⟩
    · have h := (Finset.mem_filter.mp (sub (show k ∈ remaining n from
        Finset.mem_filter.mpr ⟨bounded n k inSuffix.1, ahead⟩))).2
      exact (lt_irrefl k) (next ▸ h)
  have small (n : Nat) (earlier : ∀ m < n, rows m ≠ []) :
      n + (remaining n).card ≤ keys.card := by
    induction n with
    | zero => simpa [remaining] using Finset.card_filter_le keys (cursor 0 < ·)
    | succ n ih =>
      have := decreases n (earlier n (Nat.lt_succ_self n))
      specialize ih (fun m lt => earlier m (Nat.lt_succ_of_lt lt))
      omega
  have ends : ∃ n, rows n = [] := by
    by_contra! all
    have := small (keys.card + 1) (fun m _ => all m)
    omega
  let n := Nat.find ends
  have empty : rows n = [] := Nat.find_spec ends
  have earlier : ∀ m < n, rows m ≠ [] := fun m h => Nat.find_min ends h
  refine ⟨n, by have := small n earlier; omega, empty, earlier, ?_⟩
  intro k ahead stays
  by_contra! missed
  have before (m : Nat) (le : m ≤ n) : cursor m < k := by
    induction m with
    | zero => exact ahead
    | succ m ih =>
      have seen : k ∈ pending id (cursor m) (visible m) :=
        List.mem_filter.mpr ⟨stays m (by omega), decide_eq_true (ih (by omega))⟩
      rw [confirmed_prefix id _ _ (rows m) (ordered m) (List.take_prefix ..),
        List.mem_append] at seen
      rw [step m (earlier m le)]
      exact of_decide_eq_true (List.mem_filter.mp (seen.resolve_left (missed m le))).2
  have suffix := (List.take_eq_nil_iff.mp empty).resolve_left (positive n).ne'
  have seen : k ∈ pending id (cursor n) (visible n) :=
    List.mem_filter.mpr ⟨stays n le_rfl, decide_eq_true (before n le_rfl)⟩
  simp [suffix] at seen

/-- A sweep round, possibly observed from the middle. -/
public structure Sweep (Key : Type*) [LinearOrder Key] where
  /-- Finite set containing all keys that can appear during this round. -/
  possible : Finset Key
  /-- Ordered snapshot at each read. -/
  visible : Nat → List Key
  /-- Exclusive lower bound at each read. -/
  cursor : Nat → Key
  /-- Maximum number of keys returned at each read. -/
  limit : Nat → Nat
  /-- Every snapshot lies within the fixed set of possible keys. -/
  bounded : ∀ n, ∀ k ∈ visible n, k ∈ possible
  /-- Keys in each snapshot increase strictly. -/
  ordered : ∀ n, (visible n).Pairwise (· < ·)
  /-- The page size is positive even when no keys remain. -/
  positive : ∀ n, 0 < limit n
  /-- A nonempty page advances the cursor to its last key. -/
  step : ∀ n, page id (cursor n) (limit n) (visible n) ≠ [] →
    cursor (n + 1) = advance id (cursor n) (page id (cursor n) (limit n) (visible n))

namespace Sweep

/-- Keys on the page queried from the retained cursor. -/
@[expose] public def rows (s : Sweep Key) (n : Nat) : List Key :=
  page id (s.cursor n) (s.limit n) (s.visible n)

private theorem rank (s : Sweep Key) (n : Nat) (prior : ∀ i < n, s.rows i ≠ []) :
    s.cursor 0 ≤ s.cursor n ∧
      n ≤ (s.possible.filter fun k => s.cursor 0 < k ∧ k ≤ s.cursor n).card := by
  induction n with
  | zero => exact ⟨le_rfl, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨start, size⟩ := ih (fun i lt => prior i (Nat.lt_succ_of_lt lt))
    have nonempty := prior n (Nat.lt_succ_self n)
    obtain ⟨k, last⟩ := Option.ne_none_iff_exists'.mp
      (mt List.getLast?_eq_none_iff.mp nonempty)
    have mem : k ∈ s.rows n := List.mem_of_getLast? last
    have hit := List.mem_filter.mp (List.mem_of_mem_take mem)
    have later : s.cursor n < k := of_decide_eq_true hit.2
    have next : s.cursor (n + 1) = k := by
      rw [s.step n nonempty]
      change advance id (s.cursor n) (s.rows n) = k
      simp [advance, last]
    rw [next]
    refine ⟨start.trans later.le, Nat.succ_le_of_lt (size.trans_lt (Finset.card_lt_card ?_))⟩
    refine ⟨fun j hj => ?_, fun sub => ?_⟩
    · obtain ⟨ok, lo, hi⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨ok, lo, hi.trans later.le⟩
    · exact later.not_ge (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr
        ⟨s.bounded n k hit.1, start.trans_lt later, le_rfl⟩))).2.2

/-- Count nonempty pages when the first empty suffix of the current round
immediately starts the next round. -/
public theorem held_revisit (old fresh : Sweep Key) (target : Key)
    (start : fresh.cursor 0 < target)
    (stays : ∀ i, fresh.cursor i < target → target ∈ fresh.visible i) :
    ∃ n m, old.rows n = [] ∧ (∀ i < n, old.rows i ≠ []) ∧
      (∀ i < m, fresh.rows i ≠ []) ∧ target ∈ fresh.rows m ∧
      n + m ≤ (old.possible.filter (old.cursor 0 < ·)).card +
        (fresh.possible.filter (· < target)).card := by
  obtain ⟨n, _, empty, prior, _⟩ := coverage_at_finite_cut old.possible old.visible old.cursor
    old.limit old.bounded old.ordered old.positive old.step
  let seen := fun i => if fresh.cursor i < target then fresh.visible i else [target]
  have after (i : Nat) (h : ¬ fresh.cursor i < target) :
      page id (fresh.cursor i) (fresh.limit i) (seen i) = [] := by
    simp [seen, h, page, pending]
  have bounded : ∀ i, ∀ k ∈ seen i, k ∈ fresh.possible := by
    intro i k mem
    by_cases h : fresh.cursor i < target
    · exact fresh.bounded i k (by simpa [seen, h] using mem)
    · have : k = target := by simpa [seen, h] using mem
      exact this.symm ▸ fresh.bounded 0 target (stays 0 start)
  obtain ⟨endAt, _, _, before, cover⟩ := coverage_at_finite_cut fresh.possible seen fresh.cursor
    fresh.limit bounded (by intro i; unfold seen; split; exact fresh.ordered i; simp)
    fresh.positive (by
      intro i present
      have h := of_not_not (mt (after i) present)
      simp only [seen, h, ↓reduceIte] at present ⊢
      exact fresh.step i present)
  obtain ⟨m, lt, hit⟩ := cover target start (by
    intro i _
    unfold seen
    split
    · exact stays i ‹_›
    · simp)
  have ahead : fresh.cursor m < target :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hit)).2
  have earlier : ∀ i < m, fresh.rows i ≠ [] := by
    intro i hi
    have present := before i (hi.trans lt)
    have h := of_not_not (mt (after i) present)
    simpa [seen, h, Sweep.rows] using present
  refine ⟨n, m, empty, prior, earlier, by simpa [seen, ahead, Sweep.rows] using hit,
    Nat.add_le_add ((old.rank n prior).2.trans (Finset.card_le_card ?_))
      ((fresh.rank m earlier).2.trans (Finset.card_le_card ?_))⟩
  · intro k hk
    obtain ⟨mem, lo, _⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨mem, lo⟩
  · intro k hk
    obtain ⟨mem, _, hi⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨mem, hi.trans_lt ahead⟩

end Sweep

end FiniteCut

section Counterexamples

/-- Both endpoints and the width can be valid while an earlier row is omitted. -/
public theorem skipped_least :
    let history := [7, 42]
    let observed := [42]
    observed.length = 1 ∧ (∀ k ∈ observed, k ∈ history ∧ 0 < k ∧ k ≤ 42) ∧
      observed ≠ page id 0 1 history ∧ pending id (advance id 0 observed) history = [] := by
  decide

/-- Advancing to the end of an offered page loses still-unconfirmed rows when the first
submission declines. -/
public theorem advance_after_refusal_skips :
    let history : List Nat := [2, 5]
    let offered := page id 0 2 history
    let confirmed := offered.takeWhile (fun _ => false)
    confirmed = [] ∧ page id (advance id 0 offered) 2 history = [] ∧
      page id (advance id 0 confirmed) 2 history = history := by decide

/-- An append-only history can grow by one after each successful page, so refreshing the cut
every time can miss the end forever. -/
public theorem moving_cut_can_prevent_wraparound (time : Nat) :
    page id (time + 1) 1 (List.range' 1 (time + 2)) = [time + 2] ∧
      advance id (time + 1) [time + 2] < time + 3 := by
  have earlier : pending id (time + 1) (List.range' 1 (time + 1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row listed accepted
    have bound := (List.mem_range'_1.mp listed).2
    have later : time + 1 < row := of_decide_eq_true accepted
    omega
  have appended : List.range' 1 (time + 2) = List.range' 1 (time + 1) ++ [time + 2] := by
    change List.range' 1 ((time + 1) + 1) = List.range' 1 (time + 1) ++ [(time + 1) + 1]
    rw [List.range'_concat, Nat.one_mul, Nat.add_comm 1 (time + 1)]
  have advances : time + 1 < time + 2 := by omega
  refine ⟨?_, by simp [advance]⟩
  have visible : pending id (time + 1) (List.range' 1 (time + 2)) = [time + 2] := by
    rw [appended, pending_append, earlier]
    simp [pending, advances]
  simp [page, visible]

/-- Even if it immediately reappears, a missing key can fall behind the very first fresh page. -/
public theorem absent_at_restart :
    page id 0 1 [(2 : Nat)] = [2] ∧
    let next := advance id 0 (page id 0 1 [(2 : Nat)])
    1 ∈ [1, 2] ∧ page id next 1 [1, 2] = [] := by decide

end Counterexamples

end Hydra.Semantics.KeysetScan
