module

public import HydraJobsetApi.Service
import all HydraJobsetApi.Service.Types.Core
import all HydraJobsetApi.Service.Types.Activity
import HydraNixActivityApi.Activity.Types

/-! Attribute a displayed step to one selected build in one retained invocation. -/

namespace Hydra.Jobset

open Hydra.Store.Realization

/-- A step address. The ordinal counts starts within this build, including
repeated work on the same subject. -/
public structure ActivityKey where
  project : String
  name : String
  handle : RunHandle
  selection : Selection
  ordinal : Nat

/-- Match both the ordered path segments and the output name. -/
@[expose] public def ActivityKey.matches (key : ActivityKey) (build : Build) : Bool :=
  build.selection.name == key.selection.name && build.selection.output == key.selection.output

/-- Check the exact link against the original selection. A missing history
scope, a stale link or ambiguous build cannot supply a step. -/
public def RunDetail.activity? (detail : RunDetail) (key : ActivityKey) : Option Activity :=
  if !detail.epoch.trimAscii.isEmpty && detail.project == key.project &&
    detail.name == key.name && some detail.epoch == key.handle.epoch &&
    detail.run.id == key.handle.id && detail.selections.contains key.selection then
    match detail.run.builds.toList.filter key.matches with
    | [build] => build.activities.bind (·[key.ordinal]?)
    | _ => none
  else none

/-- Exact attribution requires a single matching admission in the addressed
history, its own trace and a valid position. This concerns one snapshot.
Cross-read stability depends on the history provider. -/
public theorem RunDetail.activity_iff (detail : RunDetail) (key : ActivityKey) (activity : Activity) :
    detail.activity? key = some activity ↔
      detail.epoch.trimAscii.isEmpty = false ∧ detail.project = key.project ∧
      detail.name = key.name ∧ some detail.epoch = key.handle.epoch ∧ detail.run.id = key.handle.id ∧
      detail.selections.contains key.selection = true ∧
      ∃ build events, detail.run.builds.toList.filter key.matches = [build] ∧
        build.activities = some events ∧ events[key.ordinal]? = some activity := by
  unfold activity?
  cases h : detail.run.builds.toList.filter key.matches with
  | nil => simp
  | cons b bs =>
    cases bs <;> simp [and_assoc, Option.bind_eq_some_iff]

/-- Resolving a step to a path requires a unique configured selection
and a unique admitted build. It reads exactly that trace position and
checks the expected subject without relying on a verdict. -/
public theorem LogKey.resolve_step_iff (key : LogKey) (detail : RunDetail) (step : LogStep)
    (atStep : key.step = some step) (path : String) :
    key.resolve detail = some path ↔
      detail.epoch.trimAscii.isEmpty = false ∧ detail.project = key.project ∧
      detail.name = key.name ∧ detail.epoch = key.epoch ∧ detail.run.id = key.id ∧
      detail.selections.toList.filter (· == key.selection) = [key.selection] ∧
      ∃ build events activity,
        detail.run.builds.toList.filter (·.selection == key.selection) = [build] ∧
        build.activities = some events ∧ events[step.ordinal]? = some activity ∧
        activity.kind = .build ∧ activity.subject.isEmpty = false ∧
        activity.subject = step.subject ∧ activity.subject = path := by
  have kind (k : ActivityKind) : (k == .build) = true ↔ k = .build := by
    cases k <;> constructor <;> intro h <;> first | rfl | contradiction
  unfold LogKey.resolve
  cases h : detail.run.builds.toList.filter (·.selection == key.selection) with
  | nil => simp [guard]
  | cons b bs =>
    cases bs <;> simp [guard, atStep, kind, Option.bind_eq_some_iff, and_assoc]

/-- A build-level lookup uses only the unique admission in the selected
invocation. A result path, publication or status cannot supply a log key. -/
public theorem LogKey.resolve_build_iff (key : LogKey) (detail : RunDetail)
    (atBuild : key.step = none) (path : String) :
    key.resolve detail = some path ↔
      detail.epoch.trimAscii.isEmpty = false ∧ detail.project = key.project ∧
      detail.name = key.name ∧ detail.epoch = key.epoch ∧ detail.run.id = key.id ∧
      detail.selections.toList.filter (· == key.selection) = [key.selection] ∧
      ∃ build, detail.run.builds.toList.filter (·.selection == key.selection) = [build] ∧
        build.derivationPath.isEmpty = false ∧ build.derivationPath = path := by
  unfold LogKey.resolve
  cases h : detail.run.builds.toList.filter (·.selection == key.selection) with
  | nil => simp [guard]
  | cons b bs =>
    cases bs <;> simp [guard, atBuild, Option.bind_eq_some_iff, and_assoc]

/-- The scheduled decision alone carries no activity trace. -/
public theorem Build.scheduled_no_activities (selection status drv outputs message) :
    (scheduled selection status drv outputs message).activities = none := by
  simp [scheduled]

end Hydra.Jobset
