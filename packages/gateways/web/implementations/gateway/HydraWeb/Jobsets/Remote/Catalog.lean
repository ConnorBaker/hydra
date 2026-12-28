module

public import HydraJobsetApi.Service
public import HydraWeb.Jobsets.Remote.Parity
import HydraFoundation.Distinct
import HydraFoundationIo.Async
import HydraJobsetApi.Protocol.JobsetGateway.Core
import Std.Sync.Mutex

/-! Compose scoped jobset portfolios with independent registry routing. -/


namespace Hydra.Web.Jobsets.Scoped

open Hydra.Jobset

/-- One exact jobset and the service holding its original authorities. -/
public structure Lane where
  /-- Project path component. -/
  project : String
  /-- Jobset path component. -/
  jobset : String
  /-- Open only this jobset’s scheduled service, with its original bindings. -/
  acquire : IO Service

/-- Keep the ordered roster for aggregate reads and an exact-pair index for
scoped reads. Invocation numbers and jobset names can repeat across projects. -/
public structure Portfolio where
  private mk ::
  private lanes : Array Lane
  private byScope : Std.HashMap (String × String) Lane

private def cache (lane : Lane) : IO Lane := do
  let acquire ← Hydra.Async.lazyOnce lane.acquire
  return { lane with acquire }

/-- Validate routing before any acquisition. A failed open leaves only
its own cache empty. A later call can retry the same opener. -/
public def compose (lanes : Array Lane) : IO Portfolio := do
  if lanes.isEmpty then throw (IO.userError "empty scheduled jobset portfolio")
  unless lanes.all (fun lane => validScopeSegment lane.project && validScopeSegment lane.jobset) &&
      lanes.allDistinctBy (fun lane => (lane.project, lane.jobset)) do
    throw (IO.userError "invalid or repeated scheduled jobset scope")
  let cached ← lanes.mapM cache
  return ⟨cached, cached.firstByKey fun lane => (lane.project, lane.jobset)⟩

private def single (lane : Lane) (keys : α → String × String) (rows : Array α) : IO α := do
  let #[row] := rows | throw (IO.userError "expected one scheduled jobset row")
  unless keys row == (lane.project, lane.jobset) do
    throw (IO.userError "received a jobset row from the wrong scope")
  return row

private def Lane.summary (lane : Lane) : IO Summary := do
  single lane (fun row => (row.project, row.name)) (← (← lane.acquire).list)

private def Lane.operations (lane : Lane) : IO Operations := do
  let status ← (← lane.acquire).operations
  discard <| single lane (fun row => (row.project, row.name)) status.jobsets
  unless status.mode == .scheduled &&
      status.topology.all (· == ⟨.scheduled, .scheduled, .scheduled⟩) &&
      status.realizationRoutes.all (·.allDistinct) &&
      status.realizationLoads.all (fun rows => some (rows.map (·.claimant)) == status.realizationRoutes) &&
      status.realizationHolds.all (fun rows => some (rows.map (·.claimant)) == status.realizationRoutes) &&
      status.realizationChecks.all (fun rows => some (rows.map (·.claimant)) == status.realizationRoutes) do
    throw (IO.userError "inconsistent scheduled jobset observation")
  return status

/-- Resolve before opening. Unknown scopes have no action. An unavailable
registration history fails its own read, even for a jobset with no runs. -/
public def Portfolio.registration (portfolio : Portfolio) (project name : String) : Option (IO Summary) :=
  portfolio.byScope[(project, name)]?.map Lane.summary

/-- Keep route checks, holds and resource units with their own jobset.
Unavailability and a successful observation of zero remain distinct. -/
public def Portfolio.operations (portfolio : Portfolio) (project name : String) : Option (IO Operations) :=
  portfolio.byScope[(project, name)]?.map Lane.operations

/-- The installed single-jobset service for each exact key, including
that service's log and restart capabilities. Use only after matching both
names. Its list and Operations reads enforce the same scope as aggregates. -/
public def Portfolio.members (portfolio : Portfolio) : Array (String × String × IO Service) :=
  portfolio.lanes.map fun lane => (lane.project, lane.jobset, do
    let service ← lane.acquire
    return {service with list := do return #[← lane.summary], operations := lane.operations })

private def aggregate (lanes : Array Lane) : IO Operations := do
  let mut machines := #[]
  let mut summaries := #[]
  let scheduled : Topology := ⟨.scheduled, .scheduled, .scheduled⟩
  let mut topology := some scheduled
  for lane in lanes do
    let seen ← lane.operations
    summaries := summaries ++ seen.jobsets
    machines := machines ++ seen.machines.map (fun machine =>
      { machine with name := s!"{lane.project}/{lane.jobset} · {machine.name}" })
    if seen.topology != some scheduled then topology := none
  return { mode := .scheduled, machines, jobsets := summaries, topology }

open Hydra.Protocol.JobsetGateway in
private def call (portfolio : Portfolio) (p n : String) (cmd : Command) (unknown : (operation cmd).Raw) :
    IO (operation cmd).Raw := do
  let some lane := portfolio.byScope[(p, n)]? | return unknown
  let service ← lane.acquire
  let answer ← try
    (operation cmd).invoke service
  catch cause =>
    throw (IO.userError s!"[{(operation cmd).describe true}] kind=service_exception: {cause}")
  let .observed _ := checkReply (detailCapabilities service) cmd answer
    | throw (IO.userError s!"[{(operation cmd).describe true}] kind=correlation_rejected reason={(operation cmd).rejection answer}")
  return answer

-- Join every dedicated task before propagating the first error in input order.
private def mapParallel (items : Array α) (f : α → IO β) : IO (Array β) := do
  if items.size <= 1 then
    return ← items.mapM f
  let tasks ← items.mapM fun item => IO.asTask (prio := .dedicated) (f item)
  let results ← tasks.mapM fun task => pure task.get
  results.mapM IO.ofExcept

/-- Combine scheduled jobsets. A scoped request invokes only the selected
service, once, outside the opener lock. Aggregates require every row.
The common view has no shared catalog, restart or log capability. -/
public def Portfolio.service (portfolio : Portfolio) : Service :=
  let base : Service := {
    list := mapParallel portfolio.lanes Lane.summary
    steps := mapParallel portfolio.lanes fun lane => do
      single lane (fun row => (row.project, row.name)) (← (← lane.acquire).steps)
    operations := aggregate portfolio.lanes
    read := fun p n => call portfolio p n (.read p n) none
    trigger := fun p n force token => call portfolio p n (.trigger p n force token) .unknown
    lookupTrigger := fun p n token force => call portfolio p n (.lookupTrigger p n token force) (some .unknown)
    history := fun p n => call portfolio p n (.history p n) none
    historyPage := fun p n cursor limit => call portfolio p n (.historyPage p n cursor limit) .unknown
    jobPage := fun p n job cursor limit => call portfolio p n (.jobPage p n job cursor limit) .unknown
    run := fun p n epoch id => call portfolio p n (.run p n epoch id) none
  }
  { base with parityQuery := Remote.readParity base }

end Hydra.Web.Jobsets.Scoped
