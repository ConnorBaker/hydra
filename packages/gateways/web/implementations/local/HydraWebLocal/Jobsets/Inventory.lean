module

public import HydraJobsetApi.Service

namespace Hydra.Web.Jobsets
open Hydra.Jobset

private def order (s : Selection) := s.output :: s.name
private def before (a b : Selection) := decide (order a ≤ order b)

/-- Compare the original output selections with the displayed builds. The
comparison ignores arrival order and keeps segment boundaries and multiplicity. -/
public def exactSelections (selections : Array Selection) (builds : Array Build) : Bool :=
  decide ((builds.toList.map Build.selection).mergeSort before = selections.toList.mergeSort before)

end Hydra.Web.Jobsets
