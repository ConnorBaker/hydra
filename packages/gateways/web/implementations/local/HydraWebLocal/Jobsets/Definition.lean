module

public import HydraJobsetApi.Service
public import HydraNixApi.Outputs
public import HydraStoreApi.Evaluation
import Std.Data.HashSet.Basic

/-! Configured jobset targets, output selections, pagination, and output-path
helpers shared between the local jobset service and durable web gateways. -/

namespace Hydra.Web.Jobsets

open Lean Hydra.Evaluator Hydra.Jobset

/-- A trusted operator's resolved target, evaluator options, and output selections. -/
public structure Jobset where
  project : String
  name : String
  enabled : Bool := true
  source : String
  evaluationArgs : Array String := #[]
  selections : Array Selection

public instance : FromJson Jobset where
  fromJson? json := do
    let fields ← json.getObj?
    let enabled ← (fields.get? "enabled").mapM fromJson?
    let evaluationArgs ← (fields.get? "evaluationArgs").mapM fromJson?
    return {
      project := ← json.getObjValAs? String "project"
      name := ← json.getObjValAs? String "name"
      enabled := enabled.getD true
      source := ← json.getObjValAs? String "source"
      evaluationArgs := evaluationArgs.getD #[]
      selections := ← json.getObjValAs? (Array Selection) "selections" }

/-- The configured evaluator options followed by the resolved input target. -/
public def Jobset.arguments (jobset : Jobset) : Array String :=
  jobset.evaluationArgs.push jobset.source

private def routeName (name : String) : Bool :=
  !name.trimAscii.isEmpty && name != "." && name != ".." && !name.contains '/'

/-- Check the configured jobset identities, targets, and selected named outputs. -/
public def validateJobsets (jobsets : Array Jobset) : IO Unit := do
  let mut identities : Std.HashSet (String × String) := {}
  for jobset in jobsets do
    let identity := (jobset.project, jobset.name)
    unless routeName jobset.project && routeName jobset.name do
      throw (IO.userError "each project and jobset name must be a nonempty path component")
    if identities.contains identity then
      throw (IO.userError s!"duplicate jobset {jobset.project}/{jobset.name}")
    identities := identities.insert identity
    unless !jobset.source.trimAscii.isEmpty && !jobset.source.startsWith "-" && !jobset.selections.isEmpty do
      throw (IO.userError s!"jobset {jobset.project}/{jobset.name} requires a source and selected outputs")
    let mut selections : Std.HashSet (List String × String) := {}
    for selection in jobset.selections do
      unless validJob selection.name && validOutput selection.output do
        throw (IO.userError s!"invalid output selection in {jobset.project}/{jobset.name}")
      let pair := (selection.name, selection.output)
      if selections.contains pair then
        throw (IO.userError s!"duplicate output selection in {jobset.project}/{jobset.name}")
      selections := selections.insert pair

/-- The run identity, configured source, and actual evaluator arguments. -/
public abbrev Invocation := Evaluation.InputObservation Nat String (Array String)

/-- Public link identity, independent of producer tokens. The leading digit
separates process lifetimes from durable registrations. Uniqueness across
independent openings or registrations relies on fresh random bytes. -/
public def freshEpoch (durable : Bool) : IO String := do
  let number := (← IO.getRandomBytes 16).foldl (init := 0) fun n byte => n * 256 + byte.toNat
  return (if durable then "2" else "1") ++ toString number

/-- Set the continuation from the last displayed invocation. The reader
must have observed a nonempty slice ending at the cut or filling the page. -/
public def historySlice (project name : String) (cursor : Option HistoryCursor)
    (limit : Nat) (through : RunHandle) (runs : Array RunHandle) : IO HistoryResult := do
  let more := runs.back?.bind fun last =>
    if last.id < through.id then some (⟨last.id, through⟩ : HistoryCursor) else none
  let page : HistoryPage := ⟨project, name, runs, cursor.elim 0 (·.after), some through, more⟩
  unless page.valid cursor limit do throw (IO.userError "inconsistent history page")
  return .page page

private def order (s : Selection) := s.output :: s.name
private def before (a b : Selection) := decide (order a ≤ order b)

/-- Compare the original output selections with the displayed builds. The
comparison ignores arrival order and keeps segment boundaries and multiplicity. -/
public def exactSelections (selections : Array Selection) (builds : Array Build) : Bool :=
  decide ((builds.toList.map Build.selection).mergeSort before = selections.toList.mergeSort before)

namespace OutputPath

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

end OutputPath

end Hydra.Web.Jobsets
