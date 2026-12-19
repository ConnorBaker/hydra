module

public import HydraWeb.Jobsets.Verdict
public import HydraWebLocalLaws.Jobsets.Inventory
import all HydraWeb.Jobsets.Verdict

namespace Hydra.Web.Jobsets

open Hydra.Jobset
open DurableEvaluator (Accounting)

/-- Only order may differ between the successful displayed builds and the
registered selection. This does not require a currently retained output. -/
public theorem displayRun_succeeded_iff (receipt : DurableReceipt) (evaluation : EvaluationStatus)
    (builds : Array Build) (accounting : Accounting) (message : Option String) :
    (displayRun receipt evaluation builds accounting message).val.status = .succeeded ↔
      accounting = .accounted ∧ evaluation.status = .succeeded ∧
      (∀ b ∈ builds, b.status = .succeeded) ∧
      (builds.toList.map Build.selection).Perm receipt.binding.selections.toList := by
  change (verdict _ _ _ _).1 = .succeeded ↔ _
  cases accounting with
  | pending => simp [verdict]
  | rejected => simp [verdict]; split <;> simp
  | accounted =>
    simp only [verdict, true_and]
    split <;> rename_i h <;>
      simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, beq_iff_eq,
        exactSelections_iff, and_assoc] at h
    · exact iff_of_true rfl h
    · rw [iff_false_intro h]
      split_ifs <;> simp

end Hydra.Web.Jobsets
