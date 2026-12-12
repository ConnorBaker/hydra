module

public import Hydra.Web.Jobsets.Gateway

namespace Hydra.Web.Jobsets.DurableService

/-- Progress can evolve while the invocation and registered source stay fixed. -/
public abbrev Displayed (receipt : DurableReceipt) :=
  {run : Hydra.Jobset.Run // run.id = receipt.attempt.invocation.toNat ∧
    run.source = receipt.binding.source}

/-- Show the current jobset settings alongside the last registered run.
Its source can differ from the source in the current configuration. -/
public def readDetail (service : DurableService) (jobsets : Array Jobset)
    (readRun : (receipt : DurableReceipt) → IO (Displayed receipt))
    (project name : String) : IO (Option Hydra.Jobset.Detail) := do
  let some jobset := jobsets.find? (fun jobset => (jobset.project, jobset.name) == (project, name))
    | return none
  let latest ← service.latest (project, name)
  let shown ← latest.mapM fun receipt => return (← readRun receipt).val
  return some ⟨project, name, jobset.enabled, jobset.source, jobset.selections, shown⟩

end Hydra.Web.Jobsets.DurableService
