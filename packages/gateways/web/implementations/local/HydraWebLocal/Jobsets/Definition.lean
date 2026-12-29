module

public import HydraFoundation.Config.Derive
public import HydraJobsetApi.Service
public import HydraNixApi.Outputs
public import HydraStoreApi.Evaluation
import HydraFoundation.Hex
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
  deriving Hydra.Config.ConfigFromJson

/-- The configured evaluator options followed by the resolved input target. -/
public def Jobset.arguments (jobset : Jobset) : Array String :=
  jobset.evaluationArgs.push jobset.source

/-- Check the configured jobset identities, targets, and selected named outputs. -/
public def validateJobsets (jobsets : Array Jobset) : IO Unit := do
  let mut identities : Std.HashSet (String × String) := {}
  for jobset in jobsets do
    let identity := (jobset.project, jobset.name)
    unless validScopeSegment jobset.project && validScopeSegment jobset.name do
      throw (IO.userError "each project and jobset name must be a nonempty path component")
    let (duplicate, next) := identities.containsThenInsert identity
    if duplicate then
      throw (IO.userError s!"duplicate jobset {jobset.project}/{jobset.name}")
    identities := next
    unless !jobset.source.trimAscii.isEmpty && !jobset.source.startsWith "-" && !jobset.selections.isEmpty do
      throw (IO.userError s!"jobset {jobset.project}/{jobset.name} requires a source and selected outputs")
    let mut selections : Std.HashSet Selection := {}
    for selection in jobset.selections do
      unless validJob selection.name && validOutput selection.output do
        throw (IO.userError s!"invalid output selection in {jobset.project}/{jobset.name}")
      let (duplicate, updated) := selections.containsThenInsert selection
      if duplicate then
        throw (IO.userError s!"duplicate output selection in {jobset.project}/{jobset.name}")
      selections := updated

/-- Group once per evaluator, not once per report or page. A group retains
all requested outputs in registration order, including repeated selections. -/
@[expose] public def byJob (selections : Array Selection) :=
  Thunk.mk fun _ => selections.toList.groupByKey Selection.name

/-- A first positive report justifies exactly the configured outputs it offers. -/
@[expose] public def selectedOutputs (groups : Thunk (Std.HashMap (List String) (List Selection)))
    (name : List String) (outputs : Array String) : Array String :=
  ((groups.get[name]?.getD []).map Selection.output).toArray.filterMembership outputs true

public theorem selectedOutputs_eq (selections : Array Selection) (name : List String) (outputs : Array String) :
    selectedOutputs (byJob selections) name outputs =
      (selections.filter fun s => s.name == name && outputs.contains s.output).map Selection.output := by
  simp only [selectedOutputs, byJob, Thunk.get, List.getElem?_groupByKey, Array.filterMembership_eq]
  apply Array.toList_inj.mp
  simp [List.filter_map, List.filter_filter, Function.comp_def, Bool.and_comm]

/-- The run identity, configured source, and actual evaluator arguments. -/
public abbrev Invocation := Evaluation.InputObservation Nat String (Array String)

/-- Public link identity, independent of producer tokens. The leading digit
separates process lifetimes from durable registrations. Uniqueness across
independent openings or registrations relies on fresh random bytes. -/
public def freshEpoch (durable : Bool) : IO String := do
  let number := Hydra.Hex.bytesToNat (← IO.getRandomBytes 16)
  return (if durable then "2" else "1") ++ toString number

/-- Set the continuation from the last displayed invocation. The reader
must have observed a nonempty slice ending at the cut or filling the page. -/
public def historySlice (project name : String) (cursor : Option HistoryCursor)
    (limit : Nat) (through : RunHandle) (runs : Array RunHandle) : IO (PageResult HistoryPage) := do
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
