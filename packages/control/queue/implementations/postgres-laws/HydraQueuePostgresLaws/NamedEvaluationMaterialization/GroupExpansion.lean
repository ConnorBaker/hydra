module

public import HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion

/-! Pure conservation and lookup laws for online resource-dimension expansion
(`H9` / Section 3.5). -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion

/-- Reindexing always produces a vector aligned with `newNames`. -/
public theorem reindexChargeVector_size (oldNames newNames : Array String)
    (charges : Array (Option Nat)) :
    (reindexChargeVector oldNames newNames charges).size = newNames.size := by
  simp [reindexChargeVector]

private theorem lookupOldCharge_not_mem : ∀ (entries : List (String × Option Nat)) (name : String),
    (∀ p ∈ entries, p.1 ≠ name) → lookupOldCharge entries name = none
  | [], _, _ => rfl
  | (k, v) :: rest, name, h => by
    have hk : k ≠ name := h (k, v) (by simp)
    have hne : (k == name) = false := beq_false_of_ne hk
    simp only [lookupOldCharge, hne, Bool.false_eq_true, ↓reduceIte]
    exact lookupOldCharge_not_mem rest name fun p hp => h p (by simp [hp])

private theorem lookupOldCharge_mem_nodup : ∀ (entries : List (String × Option Nat))
    (name : String) (v : Option Nat),
    (entries.map Prod.fst).Nodup → (name, v) ∈ entries → lookupOldCharge entries name = v
  | [], _, _, _, hmem => by cases hmem
  | (k, w) :: rest, name, v, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      simp [lookupOldCharge]
    · have hk : k ≠ name := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(name, v), htail, rfl⟩)
      have hne : (k == name) = false := beq_false_of_ne hk
      simp only [lookupOldCharge, hne, Bool.false_eq_true, ↓reduceIte]
      exact lookupOldCharge_mem_nodup rest name v hnd.2 htail

/-- Every newly added resource dimension receives `none` (`NULL::bigint`). -/
public theorem reindexChargeVector_new_is_none {oldNames newNames : Array String}
    {charges : Array (Option Nat)} {j : Nat} (hj : j < newNames.size)
    (hnew : newNames[j] ∉ oldNames) :
    (reindexChargeVector oldNames newNames charges)[j]'(by simpa [reindexChargeVector] using hj) = none := by
  simp only [reindexChargeVector, Array.getElem_map]
  apply lookupOldCharge_not_mem
  intro p hp heq
  apply hnew
  have hmem : p.1 ∈ oldNames.toList := (List.of_mem_zip hp).1
  rw [heq] at hmem
  simpa using hmem

/-- Every existing resource dimension preserves its exact charge value when
`oldNames` has distinct entries and `charges.size = oldNames.size`. -/
public theorem reindexChargeVector_preserves_old {oldNames newNames : Array String}
    {charges : Array (Option Nat)} {i j : Nat}
    (hi : i < oldNames.size) (hj : j < newNames.size)
    (hsize : charges.size = oldNames.size)
    (hnodup : oldNames.toList.Nodup)
    (hsame : newNames[j] = oldNames[i]) :
    (reindexChargeVector oldNames newNames charges)[j]'(by simpa [reindexChargeVector] using hj) =
      charges[i]'(hsize.symm ▸ hi) := by
  simp only [reindexChargeVector, Array.getElem_map, hsame]
  have hlen : oldNames.toList.length = charges.toList.length := by
    simp [hsize]
  have hfst : (oldNames.toList.zip charges.toList).map Prod.fst = oldNames.toList :=
    List.map_fst_zip (Nat.le_of_eq hlen)
  have hmem : (oldNames[i], charges[i]'(hsize.symm ▸ hi)) ∈ oldNames.toList.zip charges.toList := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hsize, hi], by simp⟩
  exact lookupOldCharge_mem_nodup (oldNames.toList.zip charges.toList)
    oldNames[i] (charges[i]'(hsize.symm ▸ hi)) (by rw [hfst]; exact hnodup) hmem

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion
