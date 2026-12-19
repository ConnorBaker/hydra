module

public import HydraNixApi.Report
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

end Hydra.Web.Jobsets.PublicationReads
