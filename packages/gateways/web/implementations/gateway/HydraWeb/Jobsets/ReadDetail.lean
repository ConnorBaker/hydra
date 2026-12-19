module

public import HydraWeb.Jobsets.Gateway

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

/-- Only the registered request identifies a restart parent. No adjacent
history row or current jobset configuration can supply this link. -/
public def restartParent (receipt : DurableReceipt) : Option Hydra.Jobset.RunHandle :=
  receipt.restart.map fun request => ⟨some request.epoch, request.runId⟩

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
  return some ⟨project, name, epoch, receipt.binding.selections, shown.val, restartParent receipt⟩

open Hydra.Jobset

/-- The public identity recovered from a committed registration. -/
public def handle (r : DurableReceipt) : RunHandle :=
  ⟨r.binding.producer.historyEpoch, r.attempt.invocation.toNat⟩

/-- Pin the initial latest registration. On continuation, seek to that
same registration and check the complete handle before reading a new
page. The registry must preserve earlier rows between these observations. -/
private def readPage (service : DurableService) (project name : String)
    (cursor : Option HistoryCursor) (limit : Nat) : IO (HistoryResult × Array DurableReceipt) := do
  let scope := (project, name)
  let through ← match cursor with
    | none => do pure ((← service.latest scope).map handle)
    | some c => do
      unless 0 < c.after && c.after < c.through.id && c.through.id < UInt64.size do return (.expired, #[])
      let rows ← service.inventoryPage scope (c.through.id - 1).toUInt64 1
      pure ((rows[0]?.map handle).filter (· == c.through))
  let some bound := through
    | return (if cursor.isSome then .expired else .page ⟨project, name, #[], 0, none, none⟩, #[])
  let after := cursor.elim 0 (·.after)
  let rows ← service.inventoryPage scope after.toUInt64 limit
  let retained := (rows.toList.takeWhile fun r => r.attempt.invocation.toNat ≤ bound.id)
  return (← historySlice project name cursor limit bound (retained.map handle).toArray, retained.toArray)

/-- Return just the public handles selected by the registry page. -/
public def historyPage (service : DurableService) (jobsets : Array Jobset)
    (project name : String) (cursor : Option HistoryCursor) (limit : Nat) : IO HistoryResult := do
  unless 0 < limit && limit ≤ maxHistoryPageSize do throw (IO.userError "invalid history page width")
  unless jobsets.any (fun job => (job.project, job.name) == (project, name)) do return .unknown
  return (← service.readPage project name cursor limit).1

/-- Project the selections from the very receipts used for paging. Registration
alone provides no run or build status. Follow a run link to observe progress. -/
public def jobPage (service : DurableService) (jobsets : Array Jobset)
    (project name : String) (job : List String) (cursor : Option HistoryCursor)
    (limit : Nat) : IO JobResult := do
  unless validJob job do throw (IO.userError "invalid job name")
  unless 0 < limit && limit ≤ maxHistoryPageSize do throw (IO.userError "invalid history page width")
  let some target := jobsets.find? (fun j => (j.project, j.name) == (project, name))
    | return .unknown
  let (result, retained) ← service.readPage project name cursor limit
  match result with
  | .unknown => return .unknown
  | .expired => return .expired
  | .page page =>
    let rows : Array JobRun := retained.map fun r =>
      ⟨handle r, outputsFor r.binding.selections job, none⟩
    return .page ⟨job, outputsFor target.selections job, page, rows⟩

end Hydra.Web.Jobsets.DurableService
