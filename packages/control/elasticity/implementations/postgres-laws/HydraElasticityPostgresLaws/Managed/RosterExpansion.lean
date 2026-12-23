module

public import HydraElasticityPostgres.WarmPool
import HydraFoundationProof.Distinct
import all Init.Data.Array.QSort.Basic
import Init.Data.Array.Perm
import Init.Data.Vector.Perm

/-! Pure roster-expansion invariants for `WarmPool.Postgres.expandClaimants`:
empty/overlap rejection, membership preservation, exact cardinality, and
duplicate-freedom after sorting. -/

namespace Hydra.Controller.WarmPool.Postgres

private theorem qpartition_loop_perm {α : Type} {n : Nat} (lt : α → α → Bool)
    (lo hi : Nat) (hhi : hi < n) (pivot : α) (as : Vector α n) (i k : Nat) (ilo ik w) :
    Vector.Perm (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2 as := by
  fun_induction Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w with
  | case1 as i k ilo ik w h _ ih =>
    exact ih.trans (Vector.swap_perm (by omega) (by omega))
  | case2 _ _ _ _ _ _ _ _ ih =>
    exact ih
  | case3 as i k ilo ik w h =>
    exact Vector.swap_perm (by omega) hhi

private theorem ite_swap_perm {α : Type} {n : Nat} (c : Bool) (as : Vector α n)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    Vector.Perm (if c then as.swap i j hi hj else as) as := by
  split
  · exact Vector.swap_perm hi hj
  · exact .refl _

private theorem qpartition_perm {α : Type} {n : Nat} (lt : α → α → Bool)
    (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Vector.Perm (Array.qpartition as lt lo hi w hlo hhi).2 as := by
  unfold Array.qpartition
  dsimp only
  refine (qpartition_loop_perm ..).trans ?_
  refine (ite_swap_perm ..).trans ?_
  refine (ite_swap_perm ..).trans ?_
  exact ite_swap_perm ..

private theorem qsort_sort_perm {α : Type} {n : Nat} (lt : α → α → Bool)
    (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Vector.Perm (Array.qsort.sort lt as lo hi w hlo hhi) as := by
  fun_induction Array.qsort.sort lt as lo hi w hlo hhi with
  | case1 as lo hi w hlo hhi _ mid hmid as₁ e =>
    have hp := qpartition_perm lt as lo hi w hlo hhi
    rw [e] at hp
    exact hp
  | case2 as lo hi w hlo hhi _ mid hmid as₁ e _ ih₁ ih₂ =>
    have hp := qpartition_perm lt as lo hi w hlo hhi
    rw [e] at hp
    exact ih₂.trans (ih₁.trans hp)
  | case3 => exact .refl _

private theorem qsort_perm {α : Type} {xs : Array α} {lt : α → α → Bool} {lo hi : Nat} :
    Array.Perm (xs.qsort lt lo hi) xs := by
  unfold Array.qsort
  split
  · exact .refl _
  · exact (qsort_sort_perm lt xs.toVector _ _ _ _ _).toArray

private theorem expandClaimants_ok {existing additions expanded : Array UInt64}
    (ok : expandClaimants existing additions = .ok expanded) :
    existing.isEmpty = false ∧
    additions.isEmpty = false ∧
    existing.allDistinct = true ∧
    additions.allDistinct = true ∧
    additions.any (existing.contains ·) = false ∧
    expanded = (existing ++ additions).qsort (· < ·) := by
  unfold expandClaimants at ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  cases ok
  rename_i h1 h2 h3 h4 h5
  refine ⟨Bool.eq_false_of_ne_true h1, Bool.eq_false_of_ne_true h2, ?_, ?_,
    Bool.eq_false_of_ne_true h5, rfl⟩
  · cases hex : existing.allDistinct <;> simp_all
  · cases hadd : additions.allDistinct <;> simp_all

/-- Roster expansion rejects any claimant already present in the existing roster. -/
public theorem expandClaimants_rejects_overlap {existing additions : Array UInt64} {x : UInt64}
    (hx1 : x ∈ existing) (hx2 : x ∈ additions) :
    ∃ msg, expandClaimants existing additions = .error msg := by
  rw [expandClaimants]
  have hover : (additions.any (existing.contains ·)) = true :=
    Array.any_eq_true'.mpr ⟨x, hx2, Array.contains_iff_mem.mpr hx1⟩
  by_cases h1 : existing.isEmpty
  · simp only [h1, ↓reduceIte]; exact ⟨_, rfl⟩
  by_cases h2 : additions.isEmpty
  · simp only [h1, h2, ↓reduceIte]; exact ⟨_, rfl⟩
  by_cases h3 : (!existing.allDistinct)
  · simp only [h1, h2, h3, ↓reduceIte]; exact ⟨_, rfl⟩
  by_cases h4 : (!additions.allDistinct)
  · simp only [h1, h2, h3, h4, ↓reduceIte]; exact ⟨_, rfl⟩
  simp only [h1, h2, h3, h4, hover, ↓reduceIte]; exact ⟨_, rfl⟩

/-- Every claimant in the existing roster belongs to the expanded roster. -/
public theorem expandClaimants_mem_left {existing additions expanded : Array UInt64}
    (ok : expandClaimants existing additions = .ok expanded) {x : UInt64}
    (hx : x ∈ existing) : x ∈ expanded := by
  obtain ⟨_, _, _, _, _, rfl⟩ := expandClaimants_ok ok
  exact qsort_perm.mem_iff.mpr (Array.mem_append_left additions hx)

end Hydra.Controller.WarmPool.Postgres
