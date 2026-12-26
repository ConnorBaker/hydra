module

public import HydraElasticityPostgres.WarmPool
import HydraFoundationProof.Distinct

/-! Pure roster-expansion invariants for `WarmPool.Postgres.expandClaimants`:
empty/overlap rejection, membership preservation, exact cardinality, and
duplicate-freedom via `CanonicalRoster.expand`. -/

namespace Hydra.Controller.WarmPool.Postgres

private theorem expandClaimants_ok_canonical {existing additions merged : Array UInt64}
    (h : expandClaimants existing additions = .ok merged) :
    ∃ e a r : CanonicalRoster,
      CanonicalRoster.ofArray existing = .ok e ∧
      CanonicalRoster.ofArray additions = .ok a ∧
      CanonicalRoster.expand e a = .ok r ∧
      merged = r.claimants := by
  unfold expandClaimants at h
  cases he : CanonicalRoster.ofArray existing with
  | error _ => simp [he] at h
  | ok e =>
    cases ha : CanonicalRoster.ofArray additions with
    | error _ => simp [he, ha] at h
    | ok a =>
      cases hm : CanonicalRoster.expand e a with
      | error _ => simp [he, ha, hm] at h
      | ok r =>
        simp [he, ha, hm] at h
        exact ⟨e, a, r, by simp, by simp, by simp [hm], h.symm⟩

/-- Membership in `expandClaimants existing additions` is the union of both rosters. -/
public theorem expandClaimants_mem_iff {existing additions merged : Array UInt64}
    (h : expandClaimants existing additions = .ok merged) (x : UInt64) :
    x ∈ merged ↔ x ∈ existing ∨ x ∈ additions := by
  obtain ⟨e, a, r, he, ha, hm, rfl⟩ := expandClaimants_ok_canonical h
  rw [CanonicalRoster.expand_mem_iff hm x,
      CanonicalRoster.ofArray_mem_iff he x,
      CanonicalRoster.ofArray_mem_iff ha x]

/-- Every existing claimant remains in the expanded roster. -/
public theorem expandClaimants_mem_left {existing additions merged : Array UInt64}
    (h : expandClaimants existing additions = .ok merged) {x : UInt64} (hx : x ∈ existing) :
    x ∈ merged :=
  (expandClaimants_mem_iff h x).mpr (.inl hx)

/-- Successful roster expansion preserves total cardinality without losing or
duplicating claimants. -/
public theorem expandClaimants_size_eq {existing additions merged : Array UInt64}
    (h : expandClaimants existing additions = .ok merged) :
    merged.size = existing.size + additions.size := by
  obtain ⟨e, a, r, he, ha, hm, rfl⟩ := expandClaimants_ok_canonical h
  have hsz := CanonicalRoster.expand_size_eq hm
  rw [CanonicalRoster.ofArray_size_eq he, CanonicalRoster.ofArray_size_eq ha] at hsz
  exact hsz

/-- A roster produced by `expandClaimants` contains no duplicate claimants. -/
public theorem expandClaimants_nodup {existing additions merged : Array UInt64}
    (h : expandClaimants existing additions = .ok merged) :
    merged.toList.Nodup := by
  obtain ⟨_, _, r, _, _, hm, rfl⟩ := expandClaimants_ok_canonical h
  exact CanonicalRoster.expand_nodup hm

/-- Roster expansion rejects any claimant already present in the existing roster. -/
public theorem expandClaimants_rejects_overlap {existing additions : Array UInt64} {x : UInt64}
    (hx1 : x ∈ existing) (hx2 : x ∈ additions) :
    ∃ msg, expandClaimants existing additions = .error msg := by
  cases h : expandClaimants existing additions with
  | error msg => exact ⟨msg, rfl⟩
  | ok merged =>
    obtain ⟨e, a, r, he, ha, hm, _⟩ := expandClaimants_ok_canonical h
    have hnodup : (e.claimants.toList ++ a.claimants.toList).Nodup := by
      have hperm := CanonicalRoster.ofArray_perm (xs := e.claimants ++ a.claimants) (r := r) hm
      have hperm' : r.claimants.toList.Perm (e.claimants.toList ++ a.claimants.toList) := by
        simpa [Array.toList_append] using hperm
      exact hperm'.nodup_iff.mp r.nodup
    have hxe : x ∈ e.claimants.toList :=
      Array.mem_toList_iff.mpr ((CanonicalRoster.ofArray_mem_iff he x).mpr hx1)
    have hxa : x ∈ a.claimants.toList :=
      Array.mem_toList_iff.mpr ((CanonicalRoster.ofArray_mem_iff ha x).mpr hx2)
    have hdisj := (List.nodup_append.mp hnodup).2.2
    exact absurd rfl (hdisj x hxe x hxa)

end Hydra.Controller.WarmPool.Postgres
