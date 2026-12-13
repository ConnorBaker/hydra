module

public import Hydra.Jobset.Service
import Mathlib.Data.List.Lex
import Mathlib.Data.String.Basic

namespace Hydra.Web.Jobsets
open Hydra.Jobset

deriving instance DecidableEq for Selection

private def order (s : Selection) := s.output :: s.name
private def before (a b : Selection) := decide (order a ≤ order b)

/-- Compare the original output selections with the displayed builds. The
comparison ignores arrival order and keeps segment boundaries and multiplicity. -/
public def exactSelections (selections : Array Selection) (builds : Array Build) : Bool :=
  decide ((builds.toList.map Build.selection).mergeSort before = selections.toList.mergeSort before)

/-- Reordering is the only allowed difference between the two inventories. -/
public theorem exactSelections_iff (selections : Array Selection) (builds : Array Build) :
    exactSelections selections builds = true ↔ (builds.toList.map Build.selection).Perm selections.toList := by
  rw [exactSelections, decide_eq_true_eq]
  have sorted (l : List Selection) := List.pairwise_mergeSort (le := before)
    (fun _ _ _ a b => decide_eq_true (le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
    (fun a b => by simp [before, le_total]) l
  have left := List.mergeSort_perm (builds.toList.map Build.selection) before
  have right := List.mergeSort_perm selections.toList before
  constructor
  · intro eq
    exact left.symm.trans (eq ▸ right)
  · intro aligned
    apply List.Perm.eq_of_pairwise _ (sorted _) (sorted _) (left.trans (aligned.trans right.symm))
    intro a b _ _ ab ba
    have same : order a = order b := le_antisymm (of_decide_eq_true ab) (of_decide_eq_true ba)
    cases a
    cases b
    simp only [order, List.cons.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    rfl

end Hydra.Web.Jobsets
