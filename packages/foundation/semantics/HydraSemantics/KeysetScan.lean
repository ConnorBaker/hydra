module

public import HydraFoundation.KeysetScan
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Find

/-! Ordered keyset scanning, cursor advancement, finite-cut coverage, and
held-grant revisit bounds. -/

namespace Hydra.Semantics.KeysetScan

section Scan

variable {Row Key : Type*} [LinearOrder Key]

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

/-- A natural-valued budget need only decrease on misses, and only while
looking for the first hit. No assumptions about later reads are needed. -/
public theorem firstWithin (delay : Nat → Nat) (hit : Nat → Prop)
    (step : ∀ i ≤ delay 0, (∀ j < i, ¬hit j) → ¬hit i → delay (i+1) < delay i) :
    ∃ i ≤ delay 0, hit i ∧ ∀ j < i, ¬hit j := by
  classical
  have bound i (prior : ∀ j < i, ¬hit j) : i + delay i ≤ delay 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have before j (h : j < i) := prior j (Nat.lt_succ_of_lt h)
      specialize ih before
      have := step i (by omega) before (prior i (by omega)); omega
  have someHit : ∃ i, hit i := by
    by_contra! no; have := bound (delay 0 + 1) (fun i _ => no i); omega
  have prior := fun j h => Nat.find_min someHit (m := j) h
  exact ⟨_, (Nat.le_add_right _ _).trans (bound _ prior), Nat.find_spec someHit, prior⟩

section FiniteCut

variable {Key : Type*} [LinearOrder Key]

/-- One nonempty page spends at least one key from the remaining budget. -/
public theorem decreases {keys : Finset Key} {after next : Key}
    (ahead : after < next) (mem : next ∈ keys) :
    (keys.filter (next < ·)).card < (keys.filter (after < ·)).card := by
  refine Finset.card_lt_card ⟨fun j hj => ?_, fun sub => ?_⟩
  · obtain ⟨bound, later⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨bound, ahead.trans later⟩
  · exact (lt_irrefl next) (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨mem, ahead⟩))).2

public theorem moved {keys : Finset Key} {after next : Key} {limit : Nat} {visible : List Key}
    (bounded : ∀ k ∈ visible, k ∈ keys) (present : page id after limit visible ≠ [])
    (step : next = advance id after (page id after limit visible)) :
    after < next ∧ next ∈ keys := by
  obtain ⟨k, last⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp present)
  have hit := List.mem_filter.mp (List.mem_of_mem_take (List.mem_of_getLast? last))
  rw [step, advance, last]
  exact ⟨of_decide_eq_true hit.2, bounded k hit.1⟩

/-- A visible target not taken by this page is still strictly ahead. -/
public theorem miss {after target : Key} {limit : Nat} {visible : List Key}
    (ordered : visible.Pairwise (· < ·)) (positive : 0 < limit)
    (ahead : after < target) (seen : target ∈ visible) (absent : target ∉ page id after limit visible) :
    page id after limit visible ≠ [] ∧ advance id after (page id after limit visible) < target := by
  have pendingHit : target ∈ pending id after visible := List.mem_filter.mpr ⟨seen, decide_eq_true ahead⟩
  refine ⟨fun empty => ?_, ?_⟩
  · exact List.ne_nil_of_mem pendingHit ((List.take_eq_nil_iff.mp empty).resolve_left positive.ne')
  · rw [confirmed_prefix id _ _ (page id after limit visible) ordered (List.take_prefix ..),
      List.mem_append] at pendingHit
    exact of_decide_eq_true (List.mem_filter.mp (pendingHit.resolve_left absent)).2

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

/-- All calls before the first hit advance without skipping the target. -/
private theorem unseen (s : Sweep Key) (target : Key) (start : s.cursor 0 < target)
    (n : Nat) (stays : ∀ i < n, s.cursor i < target → target ∈ s.visible i)
    (absent : ∀ i < n, target ∉ s.rows i) : s.cursor n < target := by
  induction n with
  | zero => exact start
  | succ i ih =>
    specialize ih (fun j h => stays j (Nat.lt_succ_of_lt h)) (fun j h => absent j (Nat.lt_succ_of_lt h))
    have h := miss (s.ordered i) (s.positive i) ih (stays i (by omega) ih) (absent i (by omega))
    exact s.step i h.1 ▸ h.2

end Sweep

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
    ∃ n ≤ (keys.filter (cursor 0 < ·)).card, rows n = [] ∧ (∀ m < n, rows m ≠ []) ∧
      ∀ k, cursor 0 < k → (∀ m ≤ n, k ∈ visible m) → ∃ m < n, k ∈ rows m := by
  let s : Sweep Key := ⟨keys, visible, cursor, limit, bounded, ordered, positive, step⟩
  intro rows
  obtain ⟨n, le, empty, prior⟩ := firstWithin (fun i => (keys.filter (cursor i < ·)).card)
    (fun i => rows i = []) fun i _ _ ne => (moved (bounded i) ne (step i ne)).elim decreases
  refine ⟨n, le, empty, prior, fun k ahead stays => ?_⟩
  by_contra! absent
  have before := s.unseen k ahead n (fun i h _ => stays i h.le) absent
  exact (miss (ordered n) (positive n) before (stays n le_rfl) (by change k ∉ rows n; simp [empty])).1 empty

namespace Sweep

/-- Count nonempty pages when the first empty suffix of the current round
immediately starts the next round. -/
public theorem held_revisit (old fresh : Sweep Key) (target : Key)
    (start : fresh.cursor 0 < target)
    (stays : ∀ i, fresh.cursor i < target → target ∈ fresh.visible i) :
    ∃ n m, old.rows n = [] ∧ (∀ i < n, old.rows i ≠ []) ∧
      (∀ i < m, fresh.rows i ≠ []) ∧ target ∈ fresh.rows m ∧
      n + m ≤ (old.possible.filter (old.cursor 0 < ·)).card +
        (fresh.possible.filter (· < target)).card := by
  obtain ⟨n, le, empty, prior, _⟩ := coverage_at_finite_cut old.possible old.visible old.cursor
    old.limit old.bounded old.ordered old.positive old.step
  let earlier := fresh.possible.filter (· < target)
  have progress i (before : ∀ j < i, target ∉ fresh.rows j) (absent : target ∉ fresh.rows i) :=
    let ahead := fresh.unseen target start i (fun j _ => stays j) before
    miss (fresh.ordered i) (fresh.positive i) ahead (stays i ahead) absent
  obtain ⟨m, bound, seen, before⟩ := firstWithin (fun i => (earlier.filter (fresh.cursor i < ·)).card)
      (fun i => target ∈ fresh.rows i) fun i _ before absent => by
    obtain ⟨nonempty, lt⟩ := progress i before absent
    have step := fresh.step i nonempty
    obtain ⟨ahead, mem⟩ := moved (fresh.bounded i) nonempty step
    exact decreases ahead (Finset.mem_filter.mpr ⟨mem, step ▸ lt⟩)
  exact ⟨n, m, empty, prior, fun i h => (progress i (fun j hj => before j (hj.trans h)) (before i h)).1,
    seen, Nat.add_le_add le (bound.trans (earlier.card_filter_le _))⟩

end Sweep

end FiniteCut

end Hydra.Semantics.KeysetScan
