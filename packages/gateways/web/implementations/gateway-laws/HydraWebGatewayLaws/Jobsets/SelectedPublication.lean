module

public import HydraWeb.Jobsets.SelectedPublication
import all HydraWeb.Jobsets.SelectedPublication

namespace Hydra.Web.Jobsets.Publication

/-- A successful projection neither drops nor reorders roots. Every row
keeps its original decision and selection and displays exactly its own
receiving path and destination. Equal paths do not collapse two rows. -/
public theorem display_supported {destination requests history receipt builds}
    (shown : display destination requests history receipt = some builds) :
    receipt.scope.destination = destination ∧
    builds.size = history.size ∧ builds.size = receipt.roots.size ∧
      ∀ (i : Nat) (h : i < builds.size) (j : i < history.size) (k : i < receipt.roots.size),
        builds[i] = { history[i] with
          outputPath := some receipt.roots[i].path
          publication := some ⟨destination, true, none⟩ } := by
  dsimp only [display] at shown
  split at shown
  · rename_i checked
    cases shown
    obtain ⟨roots, rows, same, _⟩ := checked
    refine ⟨same, by simp [rows, roots], by simp [rows, roots], ?_⟩
    intro i h j k
    rw [Array.getElem_zipWith]
  · contradiction

/-- Two observations in a compatible family agree wherever both give
a path. Agreement alone cannot establish one physical realization. -/
public theorem compatiblePaths_agree {paths : Array ((List String × String) × String)}
    (compatible : compatiblePaths paths = true) {name first second}
    (left : (name, first) ∈ paths) (right : (name, second) ∈ paths) :
    first = second := by
  unfold compatiblePaths at compatible
  rw [← Array.all_toList, List.all_eq_true] at compatible
  have a := eq_of_beq (compatible (name, first) (by simpa using left))
  have b := eq_of_beq (compatible (name, second) (by simpa using right))
  exact Option.some.inj (a.symm.trans b)

end Hydra.Web.Jobsets.Publication
