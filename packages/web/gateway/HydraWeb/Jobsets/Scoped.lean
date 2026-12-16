module

public import HydraJobsetApi.Service

namespace Hydra.Web.Jobsets.Scoped

open Hydra.Jobset

/-- One exact jobset and the service holding its original authorities. -/
public structure Lane where
  project : String
  jobset : String
  service : Service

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

private def collect (lanes : Array Lane) (read : Lane → IO (Array α)) : IO (Array α) := do
  let mut result := #[]
  for lane in lanes do result := result ++ (← read lane)
  return result

private def checkRows (lane : Lane) (keys : α → String × String) (rows : Array α) : IO (Array α) := do
  unless rows.all (fun row => lane.matches (keys row).1 (keys row).2) do
    throw (IO.userError "received a jobset row from the wrong scope")
  return rows

/-- Combine scheduled services without forming a shared ledger, cursor or
capacity observation. Route every scoped command to that lane alone. -/
public def compose (lanes : Array Lane) : IO Service := do
  let mut scopes : Std.HashSet (String × String) := {}
  for lane in lanes do
    let scope := (lane.project, lane.jobset)
    if scopes.contains scope then throw (IO.userError "duplicate managed jobset scope")
    scopes := scopes.insert scope
  if lanes.isEmpty then throw (IO.userError "empty managed jobset portfolio")
  let route := resolve lanes
  return {
    list := collect lanes fun lane => do
      checkRows lane (fun row => (row.project, row.name)) (← lane.service.list)
    read := fun p n => (route p n).elim (pure none) (·.service.read p n)
    trigger := fun p n force token => (route p n).elim (pure .unknown) (·.service.trigger p n force token)
    history := fun p n => (route p n).elim (pure none) (·.service.history p n)
    historyPage := fun p n cursor limit =>
      (route p n).elim (pure .unknown) (·.service.historyPage p n cursor limit)
    jobPage := fun p n job cursor limit =>
      (route p n).elim (pure .unknown) (·.service.jobPage p n job cursor limit)
    run := fun p n epoch id => (route p n).elim (pure none) (·.service.run p n epoch id)
    steps := collect lanes fun lane => do
      checkRows lane (fun row => (row.project, row.name)) (← lane.service.steps)
    operations := do
      let mut machines := #[]
      let mut summaries := #[]
      for lane in lanes do
        let seen ← lane.service.operations
        summaries := summaries ++ (← checkRows lane (fun row => (row.project, row.name)) seen.jobsets)
        machines := machines ++ seen.machines.map (fun machine =>
          { machine with name := s!"{lane.project}/{lane.jobset} · {machine.name}" })
      return {
        mode := .scheduled, machines, jobsets := summaries
        topology := some ⟨.scheduled, .scheduled, .scheduled⟩ }
    logReader := if lanes.any (·.service.logsEnabled) then
      some fun key => (route key.project key.name).elim (pure none) (·.service.log key)
      else none
    restart := if lanes.any (·.service.restart.isSome) then
      some fun p n token request => do
        let some lane := route p n | return .unknown
        let some restart := lane.service.restart | throw (IO.userError "scheduled restart unavailable for this jobset")
        restart p n token request
      else none }

end Hydra.Web.Jobsets.Scoped
