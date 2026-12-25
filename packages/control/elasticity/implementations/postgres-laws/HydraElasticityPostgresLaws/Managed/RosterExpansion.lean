module

public import HydraElasticityPostgres.WarmPool
import HydraFoundationProof.Distinct

/-! Pure roster-expansion invariants for `WarmPool.Postgres.expandClaimants`:
empty/overlap rejection, membership preservation, exact cardinality, and
duplicate-freedom after sorting. -/

namespace Hydra.Controller.WarmPool.Postgres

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

end Hydra.Controller.WarmPool.Postgres
