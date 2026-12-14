module

public import HydraRegistryLaws.JobsetRunRegistry.Recovery
public import Mathlib.Data.Finset.Card
import all HydraRegistryLaws.JobsetRunRegistry.Recovery
import Mathlib.Data.Nat.Find

/-! Coverage of one traversal when the visible keys can change between pages. -/

namespace Hydra.Controller.JobsetRunRegistry.Recovery

variable {Key : Type*} [LinearOrder Key]

/-- Count successful cursor advances at a fixed cut. The visible inventory may
change within a finite set of possible keys. Assume each nonempty page
advances the cursor to its last key. A key initially
ahead and visible through the empty read must occur in a returned page. -/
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
    have mem : k ∈ rows n := by
      obtain ⟨_, eq⟩ := List.getLast?_eq_some_iff.mp last
      simp [eq]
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

end Hydra.Controller.JobsetRunRegistry.Recovery
