module

public import HydraWebLocal.Jobsets.Inventory
public import HydraWeb.Jobsets.DurableEvaluator
public import HydraWeb.Jobsets.ReadDetail

namespace Hydra.Web.Jobsets

open Hydra.Jobset
open DurableEvaluator (Accounting)

/-- Historical status for the original selections. A contradictory inventory
cannot establish success. A missing admission after accounting for a sealed
journal is conclusive. Publication and live availability are separate reads. -/
public def verdict (selections : Array Selection) (evaluation : EvaluationStatus)
    (builds : Array Build) (accounting : Accounting) : Status × Option String :=
  let unfinished := builds.any fun build => build.status == .pending || build.status == .running
  match accounting with
  | .pending diagnostic _ => (.pending, diagnostic)
  | .rejected diagnostic => (if unfinished then .pending else .failed, some diagnostic)
  | .accounted =>
    if evaluation.status == .succeeded && builds.all (·.status == .succeeded) &&
        exactSelections selections builds then (.succeeded, none)
    else if evaluation.status == .succeeded && builds.any (·.status == .cancelled) &&
        builds.all (fun b => b.status == .succeeded || b.status == .cancelled) &&
        exactSelections selections builds then (.cancelled, none)
    else
      let missing := builds.size < selections.size
      let failed := evaluation.status == .failed || builds.any (·.status == .failed)
      let status := if unfinished then Status.pending else if failed || missing then .failed else .pending
      let diagnostic := if missing then some "Some selected outputs have no accepted admission"
        else if !failed && !unfinished then some "Cannot confirm the registered selections and their outcomes"
        else none
      (status, diagnostic)

/-- Attach the verdict to the registered invocation and its original source. -/
public def displayRun (receipt : DurableReceipt) (evaluation : EvaluationStatus)
    (builds : Array Build) (accounting : Accounting) (message : Option String) :
    DurableService.Displayed receipt :=
  let (status, diagnostic) := verdict receipt.binding.selections evaluation builds accounting
  ⟨{ id := receipt.attempt.invocation.toNat, source := receipt.binding.source,
      status, evaluation, builds, message := diagnostic.or message }, rfl, rfl⟩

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
