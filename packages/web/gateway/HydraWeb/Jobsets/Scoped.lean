module

public import HydraJobsetApi.Service
import HydraJobsetApi.Protocol.JobsetGateway.Core
import Std.Sync.Mutex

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

private def Lane.matches (lane : Lane) (project jobset : String) : Bool :=
  lane.project == project && lane.jobset == jobset

/-- Resolve by exact pair. Identical invocation numbers, tokens and jobset
names can belong to independent histories. -/
public def resolve (lanes : Array Lane) (project jobset : String) : Option Lane :=
  lanes.find? (·.matches project jobset)

/-- A selected lane belongs to the roster and agrees with both keys. -/
public theorem resolve_matches {lanes : Array Lane} {project jobset : String} {lane : Lane}
    (resolved : resolve lanes project jobset = some lane) :
    lane ∈ lanes ∧ lane.project = project ∧ lane.jobset = jobset := by
  obtain ⟨keys, i, _, eq, _⟩ := Array.find?_eq_some_iff_getElem.mp resolved
  simp only [Lane.matches, Bool.and_eq_true, beq_iff_eq] at keys
  exact ⟨eq ▸ Array.getElem_mem _, keys⟩

/-- A nonempty roster with one independent service opener per exact scope. -/
public structure Portfolio where
  private mk ::
  private lanes : Array Lane

private def component (s : String) : Bool :=
  !s.trimAscii.isEmpty && s != "." && s != ".." && !s.contains '/'

private def cache (lane : Lane) : IO Lane := do
  let opened ← Std.Mutex.new (none : Option Service)
  return { lane with acquire := opened.atomically do
    if let some service ← get then return service
    let service ← lane.acquire
    set (some service)
    return service }

/-- Validate routing before any acquisition. A failed open leaves only
its own cache empty. A later call can retry the same opener. -/
public def compose (lanes : Array Lane) : IO Portfolio := do
  if lanes.isEmpty then throw (IO.userError "empty scheduled jobset portfolio")
  let mut scopes : Std.HashSet (String × String) := {}
  for lane in lanes do
    let scope := (lane.project, lane.jobset)
    unless component lane.project && component lane.jobset && !scopes.contains scope do
      throw (IO.userError "invalid or repeated scheduled jobset scope")
    scopes := scopes.insert scope
  return ⟨← lanes.mapM cache⟩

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
      status.realizationRoutes.all (fun ids => (Std.HashSet.ofArray ids).size == ids.size) &&
      status.realizationLoads.all (fun rows => some (rows.map (·.claimant)) == status.realizationRoutes) &&
      status.realizationHolds.all (fun rows => some (rows.map (·.claimant)) == status.realizationRoutes) &&
      status.realizationChecks.all (fun rows => some (rows.map (·.claimant)) == status.realizationRoutes) do
    throw (IO.userError "inconsistent scheduled jobset observation")
  return status

/-- Resolve before opening. Unknown scopes have no action. An unavailable
registration history fails its own read, even for a jobset with no runs. -/
public def Portfolio.registration (portfolio : Portfolio) (project name : String) : Option (IO Summary) :=
  (resolve portfolio.lanes project name).map Lane.summary

/-- Keep route checks, holds and resource units with their own jobset.
Unavailability and a successful observation of zero remain distinct. -/
public def Portfolio.operations (portfolio : Portfolio) (project name : String) : Option (IO Operations) :=
  (resolve portfolio.lanes project name).map Lane.operations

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
private def call (portfolio : Portfolio) (p n : String) (cmd : Command) (unknown : ServiceReply cmd) :
    IO (ServiceReply cmd) := do
  let some lane := resolve portfolio.lanes p n | return unknown
  let service ← lane.acquire
  let answer ← invoke service cmd
  let .observed _ := checkReply (detailCapabilities service) cmd answer
    | throw (IO.userError "invalid scheduled jobset reply")
  return answer

/-- Combine scheduled jobsets. A scoped request invokes only the selected
service, once, outside the opener lock. Aggregates require every row.
The common view has no shared catalog, restart or log capability. -/
public def Portfolio.service (portfolio : Portfolio) : Service where
  list := portfolio.lanes.mapM Lane.summary
  steps := portfolio.lanes.mapM fun lane => do
    single lane (fun row => (row.project, row.name)) (← (← lane.acquire).steps)
  operations := aggregate portfolio.lanes
  read p n := call portfolio p n (.read p n) none
  trigger p n force token := call portfolio p n (.trigger p n force token) .unknown
  history p n := call portfolio p n (.history p n) none
  historyPage p n cursor limit := call portfolio p n (.historyPage p n cursor limit) .unknown
  jobPage p n job cursor limit := call portfolio p n (.jobPage p n job cursor limit) .unknown
  run p n epoch id := call portfolio p n (.run p n epoch id) none

end Hydra.Web.Jobsets.Scoped
