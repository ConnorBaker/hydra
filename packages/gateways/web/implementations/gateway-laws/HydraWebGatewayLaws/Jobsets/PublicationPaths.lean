module

public import HydraWeb.Jobsets.PublicationPaths
public import HydraWebLocalLaws.Jobsets.OutputPath
import all HydraWeb.Jobsets.PublicationPaths

namespace Hydra.Web.Jobsets.PublicationReads

open Hydra.Jobset Hydra.Evaluator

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
