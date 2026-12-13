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
  return some ⟨project, name, jobset.enabled, jobset.source, jobset.selections, shown,
    latest.bind (·.binding.producer.historyEpoch)⟩

/-- List registrations at one registry observation, without contacting the
workers or assuming the inventory is ordered. Older rows can lack links. -/
public def history (service : DurableService) (jobsets : Array Jobset)
    (project name : String) : IO (Option Hydra.Jobset.History) := do
  unless jobsets.any (fun job => (job.project, job.name) == (project, name)) do return none
  let rows ← service.inventory (project, name)
  let handles := rows.map fun r =>
    (⟨r.binding.producer.historyEpoch, r.attempt.invocation.toNat⟩ : Hydra.Jobset.RunHandle)
  return some ⟨project, name, handles.qsort (·.id < ·.id)⟩

/-- Seek the requested invocation at its strict predecessor. A gap, a stale
link or a registration with no public epoch must never select the next row.
Observe only the matching receipt, using its original selection. -/
public def readHistory (service : DurableService) (jobsets : Array Jobset)
    (readRun : (receipt : DurableReceipt) → IO (Displayed receipt))
    (project name epoch : String) (id : Nat) : IO (Option Hydra.Jobset.RunDetail) := do
  unless jobsets.any (fun job => (job.project, job.name) == (project, name)) do return none
  unless 0 < id && id < UInt64.size do return none
  let rows ← service.inventoryPage (project, name) (id - 1).toUInt64 1
  let some receipt := rows[0]? | return none
  unless receipt.attempt.invocation.toNat == id && receipt.binding.producer.historyEpoch == some epoch do
    return none
  let shown ← readRun receipt
  return some ⟨project, name, epoch, receipt.binding.selections, shown.val⟩

end Hydra.Web.Jobsets.DurableService
