module

public import HydraRegistryLaws.JobsetRunRegistry.Revisits
import all HydraRegistryLaws.JobsetRunRegistry.Recovery

/-! Returning to an eligible key behind an arbitrary held-grant cursor. -/

namespace Hydra.Controller.JobsetRunRegistry.Recovery

/-- A round, possibly observed from the middle. Only reads through the first
empty suffix matter. Extend a finished round with empty snapshots. -/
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

variable {Key : Type*} [LinearOrder Key]

/-- Keys on the page queried from the retained cursor. -/
public def Sweep.rows (s : Sweep Key) (n : Nat) : List Key :=
  page id (s.cursor n) (s.limit n) (s.visible n)

private theorem Sweep.rank (s : Sweep Key) (n : Nat) (prior : ∀ i < n, s.rows i ≠ []) :
    s.cursor 0 ≤ s.cursor n ∧
      n ≤ (s.possible.filter fun k => s.cursor 0 < k ∧ k ≤ s.cursor n).card := by
  induction n with
  | zero => exact ⟨le_rfl, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨start, size⟩ := ih (fun i lt => prior i (Nat.lt_succ_of_lt lt))
    have nonempty := prior n (Nat.lt_succ_self n)
    obtain ⟨k, last⟩ := Option.ne_none_iff_exists'.mp
      (mt List.getLast?_eq_none_iff.mp nonempty)
    have mem : k ∈ s.rows n := by
      obtain ⟨_, eq⟩ := List.getLast?_eq_some_iff.mp last
      simp [eq]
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
immediately starts the next round. The target need only remain visible to
fresh reads while ahead of their cursor. Other keys can come and go. -/
public theorem held_revisit (old fresh : Sweep Key) (target : Key)
    (start : fresh.cursor 0 < target)
    (stays : ∀ i, fresh.cursor i < target → target ∈ fresh.visible i) :
    ∃ n m, old.rows n = [] ∧ (∀ i < n, old.rows i ≠ []) ∧
      (∀ i < m, fresh.rows i ≠ []) ∧ target ∈ fresh.rows m ∧
      n + m ≤ (old.possible.filter (old.cursor 0 < ·)).card +
        (fresh.possible.filter (· < target)).card := by
  obtain ⟨n, _, empty, prior, _⟩ := coverage_at_finite_cut old.possible old.visible old.cursor
    old.limit old.bounded old.ordered old.positive old.step
  -- Stop at the target. Past it a singleton snapshot has empty suffix.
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

/-- Even if it immediately reappears, a missing key can fall behind the
very first fresh page. -/
public theorem absent_at_restart :
    page id 0 1 [(2 : Nat)] = [2] ∧
    let next := advance id 0 (page id 0 1 [(2 : Nat)])
    1 ∈ [1, 2] ∧ page id next 1 [1, 2] = [] := by decide

end Hydra.Controller.JobsetRunRegistry.Recovery
