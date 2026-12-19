module

public import HydraWebLocal.Jobsets
public import HydraStore.RealizationObservations
public import HydraStoreNixLaws.RealizationObservations
public import HydraJobsetApi.AttemptLogs
public import HydraNix.Direct
public import HydraDirect.Controller
public import HydraDirect.JobsetDispatch
public import HydraWebLocal.Jobsets.Definition
public import HydraWebLocal.Jobsets.Inventory
public import HydraWebLocal.Jobsets.LocalHistory
public import HydraWebLocal.Jobsets.OutputPath
public import HydraWebLocalLaws.Jobsets.OutputPath
public import HydraPlacementRpc.RemotePlanner
public import HydraNix.Nix.Log
public import HydraWebLocal.Jobsets.Timing
public import Std.Sync.Mutex
import HydraFoundationProof.WP
import all HydraWebLocal.Jobsets

namespace Hydra.Web.Jobsets

open Lean

open Hydra.Evaluator

open Hydra.Jobset

open Hydra.Controller.JobsetDispatch (Failure Planner Pool Worker)
open Hydra.WP Std.WP

/-- Successful projection preserves every source and requested output in
this document, at the exact admitted derivation and invocation. -/
public theorem ObservedRealization.inputs_exact {a : Admission} (r : ObservedRealization a)
    {project name epoch : String} {inputs : DeclaredInputs}
    (found : r.inputs project name epoch = some inputs) :
    inputs.key = ⟨project, name, epoch, a.source.id, ⟨a.selection.name, a.selection.output⟩⟩ ∧
    inputs.derivationPath = a.job.drvPath ∧ r.bundle.output? a.selection.output = some inputs.outputPath ∧
    r.bundle.declaration.inputDerivations.all (fun row => row.2.dynamicOutputs.isEmpty) ∧
    inputs.sources = r.bundle.declaration.inputSources.map
      (fun (base : String) => (r.bundle.storeDir / base).toString) ∧
    inputs.derivations = r.bundle.declaration.inputDerivations.map (fun (base, requirements) =>
      ⟨(r.bundle.storeDir / base).toString, requirements.outputs⟩) := by
  unfold ObservedRealization.inputs at found
  dsimp only at found
  split at found
  · rename_i flat
    cases found
    exact ⟨rfl, r.derivation, r.selected, flat, rfl, rfl⟩
  · cases found

/-- In particular the original first-match lookup agrees with the path. -/
public theorem ObservedRealization.reported {admission : Admission} (r : ObservedRealization admission) :
    ((admission.job.outputs.find? (·.1 == admission.selection.output)).bind Prod.snd).all
      (· == r.result.path) = true := by
  obtain ⟨expected, unique, valid⟩ := (OutputPath.agrees_iff ..).mp r.declared
  have first := congrArg List.head? unique
  rw [List.head?_map, Array.toList_filter, List.head?_filter, Array.find?_toList] at first
  cases found : admission.job.outputs.find? (·.1 == admission.selection.output) <;>
    simp [found] at first
  subst expected
  simpa [Option.all_eq_true] using valid

section
set_option experimental.vcgen true

/-- A successful direct observation comes from a successful call for this
admission. Its selected path has one matching evaluator entry and belongs
to that call's partial interpretation. The origin selects the dispatcher. -/
public theorem Runtime.observeBundleFrom_sound {runtime : Runtime} {store : Option String}
    {observer : Option Store.Realization.Observer} {admission : Admission} {r : ObservedRealization admission}
    {s t : ST.Internal.Void IO.RealWorld}
    (seen : runtime.observeBundleFrom store admission observer s = ⟨.ok r, t⟩) :
    (match store with
    | none => runtime.dispatch observer admission s = .ok (.ok r.bundle) t
    | some origin => ∃ dispatch, runtime.dispatchFrom = some dispatch ∧
        dispatch origin observer admission s = .ok (.ok r.bundle) t) ∧
    r.result.worker = runtime.workerName r.bundle ∧
    r.bundle.interpretation.output admission.job.drvPath admission.selection.output = some r.result.path ∧
    OutputPath.agrees admission.job.outputs admission.selection.output r.result.path = true := by
  have check_ok (bundle : Except Failure Hydra.Store.Realization.Bundle)
      (hcheck : (bundle >>= runtime.checkRealization admission) = .ok r) :
      bundle = .ok r.bundle ∧ r.result.worker = runtime.workerName r.bundle := by
    cases bundle with
    | error => cases hcheck
    | ok b =>
      change runtime.checkRealization admission b = .ok r at hcheck
      unfold Runtime.checkRealization at hcheck
      split at hcheck
      · dsimp only at hcheck
        split at hcheck
        · cases hcheck
        · split at hcheck <;> cases hcheck
          exact ⟨rfl, rfl⟩
      · cases hcheck
  have path := (r.bundle.interpretation_output_iff ..).mpr ⟨r.derivation.symm, r.selected⟩
  cases store with
  | none =>
    have hcall : runtime.dispatch observer admission s = .ok (.ok r.bundle) t ∧
        r.result.worker = runtime.workerName r.bundle := by
      apply Triple.of_BaseIO seen
      unfold observeBundleFrom
      vcgen <;> grind
    exact ⟨hcall.1, hcall.2, path, r.declared⟩
  | some origin =>
    cases h : runtime.dispatchFrom with
    | none =>
      exfalso
      apply Triple.of_BaseIO seen
      unfold observeBundleFrom
      rw [h]
      vcgen; grind
    | some dispatch =>
      have hcall : dispatch origin observer admission s = .ok (.ok r.bundle) t ∧
          r.result.worker = runtime.workerName r.bundle := by
        apply Triple.of_BaseIO seen
        unfold observeBundleFrom
        rw [h]
        vcgen <;> grind
      exact ⟨⟨dispatch, rfl, hcall.1⟩, hcall.2, path, r.declared⟩

end

/-- After a non-final page, appending any number of registrations preserves
the remaining interval and the owner of each ID in it. Statuses may change. -/
public theorem catalog_continue (owners later : Array Nat) (before : Option Nat) (limit : Nat)
    (positive : 0 < limit) (more : limit < catalogUpper owners before) :
    let high := catalogUpper owners before
    0 < high - limit ∧ high - limit < high ∧
    catalogUpper (owners ++ later) (some (high - limit + 1)) = high - limit ∧
      ∀ id, 0 < id → id ≤ high - limit → (owners ++ later)[id - 1]? = owners[id - 1]? := by
  have bounded : catalogUpper owners before ≤ owners.size := by
    cases before <;> simp [catalogUpper]
    omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · change min _ (_ + 1 - 1) = _
    rw [Nat.add_sub_cancel, Array.size_append, Nat.min_eq_right (by omega)]
  · intro id pos mem
    apply Array.getElem?_append_left
    omega

/-- Even identical diagnostics preserve the distinction between a rejection
or terminal failure and a missing outcome. -/
public theorem localBuild_unconfirmed_iff (selection derivationPath observation) :
    (localBuild selection derivationPath observation).status = .unconfirmed ↔
      ∃ message, observation = .error (.unconfirmed message) := by
  cases observation with
  | ok => simp [localBuild]
  | error failure => cases failure <;> simp [localBuild]

/-- At every position the update preserves the build, except for the
activities of the addressed running selection in the running invocation. -/
public theorem stepSnapshot_at (id selection drv rows run) (i : Nat) :
    (stepSnapshot id selection drv rows run).builds[i]? = run.builds[i]?.map fun b =>
      if run.id == id && run.status == .running && b.status == .running &&
          b.selection == selection && b.derivationPath == drv then
        { b with activities := rows }
      else b := by
  simp only [stepSnapshot, Array.getElem?_map]

/-- An uncertain build leaves a run unconfirmed unless an independent
failure already rules out success. -/
public theorem localStatus_of_unconfirmed (discoveryFailed : Bool) (builds : Array Build)
    (uncertain : ∃ build ∈ builds, build.status = .unconfirmed) :
    localStatus discoveryFailed builds =
      if discoveryFailed || builds.any (·.status == .failed) then .failed else .unconfirmed := by
  obtain ⟨build, member, status⟩ := uncertain
  have h : ¬ builds.all (·.status == .succeeded) := by
    intro all
    obtain ⟨i, bound, rfl⟩ := Array.getElem_of_mem member
    have success := Array.all_eq_true.mp all i bound
    simp [status] at success
  simp [localStatus, h]

end Hydra.Web.Jobsets
