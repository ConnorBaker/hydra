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

end Counterexamples

end Hydra.Semantics.KeysetScan
