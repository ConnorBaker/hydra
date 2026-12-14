module

public import HydraNixReportApi.Report
public import HydraWebLocal.Jobsets.OutputPath

/-! Compare displayed job paths with a single named output mapping.
Neither the comparison nor its specification selects an evidence provider. -/

namespace Hydra.Web.Jobsets.PublicationReads

open Hydra.Jobset Hydra.Evaluator

/-- Check each displayed realization path for this job against the same
terminal bundle. A missing path or a reported path alone cannot pass. -/
public def matchesBundle (name : List String) (job : Iets.Job)
    (terminal : String → Option String) (builds : Array Build) : Bool :=
  (builds.toList.filter (·.selection.name == name)).all fun b =>
    b.derivationPath == job.drvPath &&
    b.outputPath == terminal b.selection.output &&
    b.outputPath.any (OutputPath.agrees job.outputs b.selection.output)

/-- Each row uses the cited derivation and a single declaration of its
output. A known literal path must agree with the realized path. -/
public theorem matchesBundle_iff (name : List String) (job : Iets.Job)
    (terminal : String → Option String) (builds : Array Build) :
    matchesBundle name job terminal builds = true ↔
      ∀ b ∈ builds.toList.filter (·.selection.name == name),
        b.derivationPath = job.drvPath ∧ b.outputPath = terminal b.selection.output ∧
        ∃ path expected, b.outputPath = some path ∧
          (job.outputs.filter (·.1 == b.selection.output)).toList.map Prod.snd = [expected] ∧
          ∀ literal ∈ expected, literal = path := by
  rw [matchesBundle, List.all_eq_true]
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  cases b.outputPath <;> simp [OutputPath.agrees_iff, and_assoc]

end Hydra.Web.Jobsets.PublicationReads
