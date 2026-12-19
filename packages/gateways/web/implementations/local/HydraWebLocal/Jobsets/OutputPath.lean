module

public import HydraJobsetApi.Service
public import HydraNixApi.Outputs

/-! Compare a realized path with the registered output declaration.
A floating output may have no literal path. -/

namespace Hydra.Web.Jobsets.OutputPath

open Hydra.Jobset

/-- One declaration of the requested output, with agreement on any literal path. -/
public def agrees (outputs : Array (String × Option String)) (name path : String) : Bool :=
  Hydra.Evaluator.Outputs.agrees outputs name path

/-- Only expose a currently retained root consistent with the registered
selection and any surviving local realization of the same work. Neither
the report nor the local result can replace a missing current observation. -/
public def checkRetained (outputs : Array (String × Option String)) (name : String)
    (realized : Option String) (observed : Publication × Option String) :
    Publication × Option String :=
  if !observed.1.retained then (observed.1, none)
  else if observed.2.any (fun path => agrees outputs name path && realized.all (· == path)) then
    observed
  else
    ({ observed.1 with
        retained := false
        message := some "Cannot match the retained root to the selected output" }, none)

end Hydra.Web.Jobsets.OutputPath
