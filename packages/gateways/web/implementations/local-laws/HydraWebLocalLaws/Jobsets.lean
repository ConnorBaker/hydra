module

public import HydraWebLocal.Jobsets
public import HydraStore.RealizationObservations
public import HydraStoreNixLaws.RealizationRefinement
public import HydraJobsetApi.AttemptLogs
public import HydraNix.Direct
public import HydraDirect.Controller
public import HydraDirect.JobsetDispatch
public import HydraWebLocal.Jobsets.Definition
public import HydraWebLocal.Jobsets.Inventory
public import HydraWebLocal.Jobsets.LocalHistory
public import HydraWebLocal.Jobsets.OutputPath
public import HydraWebLocal.Jobsets.Timing
public import HydraPlacementRpc.RemotePlanner
public import HydraNix.Nix.Log
public import Std.Sync.Mutex
public import HydraFoundationProof.WP
import all HydraWebLocal.Jobsets
import all HydraWebLocal.Jobsets.Inventory
import all HydraWebLocal.Jobsets.LocalHistory
import all HydraWebLocal.Jobsets.OutputPath
import all HydraWebLocal.Jobsets.Timing
import all HydraJobsetApi.Service.Types

namespace Hydra.Web.Jobsets.OutputPath

open Hydra.Jobset

/-- Exactly one declaration matches the name, and any literal path matches the realization. -/
public theorem agrees_iff (outputs : Array (String × Option String)) (name path : String) :
    agrees outputs name path = true ↔
      ∃ expected, (outputs.filter (·.1 == name)).toList.map Prod.snd = [expected] ∧
        ∀ literal ∈ expected, literal = path :=
  Hydra.Evaluator.Outputs.agrees_iff outputs name path

/-- The retained flag records whether a path is shown. Rejection preserves the
destination. An already unconfirmed observation retains its diagnostic. -/
public theorem checkRetained_spec (outputs : Array (String × Option String)) (name : String)
    (realized : Option String) (observed : Publication × Option String) :
    let result := checkRetained outputs name realized observed
    result.1.destination = observed.1.destination ∧
      result.1.retained = result.2.isSome ∧
      (observed.1.retained = false → result.1.message = observed.1.message) ∧
      ∀ path, result.2 = some path ↔
        observed.1.retained = true ∧ observed.2 = some path ∧
        agrees outputs name path = true ∧ ∀ localPath ∈ realized, localPath = path := by
  obtain ⟨p, root⟩ := observed
  cases retained : p.retained <;> cases root <;> simp [checkRetained, retained]
  split <;> cases realized <;> simp_all

/-- Another output, even one naming the same path, cannot supply or
invalidate this output's declaration. -/
public theorem checkRetained_other (outputs : Array (String × Option String))
    (name other : String) (distinct : other ≠ name) (extra realized : Option String)
    (observed : Publication × Option String) :
    checkRetained (outputs.push (other, extra)) name realized observed =
      checkRetained outputs name realized observed := by
  simp [checkRetained, agrees, Hydra.Evaluator.Outputs.agrees, Hydra.Evaluator.Outputs.named, distinct]

/-- After a restart a floating declaration alone cannot disambiguate a
retained path. A surviving realization can exclude a conflicting path. -/
public theorem floating_path (name path other : String) (distinct : other ≠ path) :
    let outputs := #[(name, none)]
    let observed : Publication × Option String := (⟨"prod", true, none⟩, some path)
    (checkRetained outputs name none observed).2 = some path ∧
      (checkRetained outputs name (some other) observed).2 = none := by
  simp [checkRetained, agrees, Hydra.Evaluator.Outputs.agrees, Hydra.Evaluator.Outputs.named, distinct]

end Hydra.Web.Jobsets.OutputPath

namespace Hydra.Web.Jobsets

open Lean Hydra.Evaluator Hydra.Jobset
open Hydra.Controller.JobsetDispatch (Failure Planner Pool Worker)
open Hydra.WP Std.WP

/-- Reordering is the only allowed difference between the two inventories. -/
public theorem exactSelections_iff (selections : Array Selection) (builds : Array Build) :
    exactSelections selections builds = true ↔ (builds.toList.map Build.selection).Perm selections.toList := by
  rw [exactSelections, decide_eq_true_eq]
  have sorted (l : List Selection) := List.pairwise_mergeSort (le := before)
    (fun _ _ _ a b => decide_eq_true (List.le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
    (fun a b => by simp [before, List.le_total]) l
  have left := List.mergeSort_perm (builds.toList.map Build.selection) before
  have right := List.mergeSort_perm selections.toList before
  constructor
  · intro eq; exact left.symm.trans (eq ▸ right)
  · intro aligned
    apply List.Perm.eq_of_pairwise _ (sorted _) (sorted _) (left.trans (aligned.trans right.symm))
    intro a b _ _ ab ba
    have same := List.le_antisymm (of_decide_eq_true ab) (of_decide_eq_true ba)
    cases a; cases b; simp only [order, List.cons.injEq] at same; obtain ⟨rfl, rfl⟩ := same; rfl

/-- A reported duration accounts exactly for the two monotonic samples.
This holds even when the wall clock moves backwards. -/
public theorem Stamp.elapsed_iff (s e : Stamp) (a b : Int) (ms : Nat) :
    s.finish e = some (.finished a b (some ms)) ↔
      s.wall = some a ∧ e.wall = some b ∧ s.tick + ms = e.tick := by
  cases hs : s.wall <;> cases he : e.wall <;> simp [finish, start, hs, he]
  omega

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
  unfold ObservedRealization.inputs at found; dsimp only at found; split at found
  · cases found; exact ⟨rfl, r.derivation, r.selected, ‹_›, rfl, rfl⟩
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
  subst expected; simpa [Option.all_eq_true] using valid

section
set_option experimental.vcgen true

/-- A successful direct observation comes from a successful call for this
admission. Its selected path has one matching evaluator entry and belongs
to that call's partial interpretation. The origin selects the dispatcher. -/
public theorem Runtime.observeBundleFrom_sound {runtime : Runtime} {store : Option String}
    {observer : Option Store.Realization.Observer} {admission : Admission} {r : ObservedRealization admission}
    {s t : World}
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
        · split at hcheck <;> cases hcheck; exact ⟨rfl, rfl⟩
      · cases hcheck
  have path := (r.bundle.interpretation_output_iff ..).mpr ⟨r.derivation.symm, r.selected⟩
  cases store with
  | none =>
    have hcall : runtime.dispatch observer admission s = .ok (.ok r.bundle) t ∧
        r.result.worker = runtime.workerName r.bundle := by
      apply Triple.of_BaseIO seen; unfold observeBundleFrom; vcgen <;> grind
    exact ⟨hcall.1, hcall.2, path, r.declared⟩
  | some origin =>
    cases h : runtime.dispatchFrom with
    | none => exfalso; apply Triple.of_BaseIO seen; unfold observeBundleFrom; rw [h]; vcgen; grind
    | some dispatch =>
      have hcall : dispatch origin observer admission s = .ok (.ok r.bundle) t ∧
          r.result.worker = runtime.workerName r.bundle := by
        apply Triple.of_BaseIO seen; unfold observeBundleFrom; rw [h]; vcgen <;> grind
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
  have bounded : catalogUpper owners before ≤ owners.size := by cases before <;> simp [catalogUpper]
  refine ⟨by omega, by omega, ?_, fun id pos mem => Array.getElem?_append_left (by omega)⟩
  change min _ (_ + 1 - 1) = _
  rw [Nat.add_sub_cancel, Array.size_append, Nat.min_eq_right (by omega)]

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
    simpa [status] using Array.all_eq_true.mp all i bound
  simp [localStatus, h]

end Hydra.Web.Jobsets

namespace Hydra.Web.Jobsets.LocalHistory
open Hydra.Jobset

/-- The service allocates from a common counter. Every indexed observation
precedes the latest invocation of this jobset and has left aggregate running
status. A build or worker need not have stopped. -/
public def Ordered (h : LocalHistory) (next : Nat) : Prop :=
  (∀ last ∈ h.latest, last.id < next) ∧
    ∀ id run, h.previous[id]? = some run →
      run.id = id ∧ run.status ≠ .running ∧ ∃ last ∈ h.latest, id < last.id

variable {h : LocalHistory} {next id : Nat} {run : Run}

/-- Initial service state. -/
public theorem initial : Ordered {} 1 := by simp [Ordered]

/-- A launch for another jobset advances the shared counter. -/
public theorem Ordered.advance (ok : h.Ordered next) : h.Ordered (next + 1) :=
  ⟨fun _ member => Nat.lt_succ_of_lt (ok.1 _ member), ok.2⟩

/-- Progress and completion leave all earlier records and the bounds intact. -/
public theorem Ordered.update (ok : h.Ordered next) (f : Run → Run) :
    (h.update f).Ordered next ∧ (h.update f).previous = h.previous := by
  refine ⟨⟨fun last member => ?_, fun k old found => ?_⟩, rfl⟩
  · obtain ⟨old, found, rfl⟩ := Option.map_eq_some_iff.mp member; exact ok.1 old found
  · obtain ⟨eq, closed, last, atLast, lt⟩ := ok.2 k old found
    exact ⟨eq, closed, _, Option.map_eq_some_iff.mpr ⟨last, atLast, rfl⟩, lt⟩

/-- Rolling over retains precisely the former lookup, even for the latest run. -/
public theorem archive (h : LocalHistory) (fresh : Run) (id : Nat) :
    (h.start fresh).previous[id]? = h.lookup id := by
  cases last : h.latest with
  | none => simp [start, lookup, last]
  | some old =>
    by_cases same : old.id = id <;>
      simp [start, lookup, last, Std.TreeMap.getElem?_insert, same, Option.filter]

private theorem Ordered.found (ok : h.Ordered next) (atId : h.lookup id = some run) :
    run.id = id ∧ id < next ∧ (run.status = .running → h.latest = some run) := by
  cases hit : h.latest.filter (·.id == id) with
  | none =>
    obtain ⟨eq, closed, last, member, lt⟩ := ok.2 id run (by simpa [lookup, hit] using atId)
    exact ⟨eq, Nat.lt_trans lt (ok.1 last member), fun active => (closed active).elim⟩
  | some r =>
    have eq : r = run := by simpa [lookup, hit] using atId
    subst r
    obtain ⟨last, same⟩ := Option.filter_eq_some_iff.mp hit
    have key := eq_of_beq same
    exact ⟨key, key ▸ ok.1 run last, fun _ => last⟩

/-- A running invocation in a retained lookup is exactly the running
invocation visible in the local listing, with its full progress summary. -/
public theorem Ordered.visible (ok : h.Ordered next) (epoch : String) (id : Nat) (progress : RunSummary) :
    (∃ run, h.lookup id = some run ∧ run.status = .running ∧ run.summary = progress) ↔
      h.summary epoch = some (.observed id epoch progress) ∧ progress.status = .running := by
  constructor
  · rintro ⟨run, atId, active, rfl⟩
    obtain ⟨key, _, latest⟩ := ok.found atId
    exact ⟨by simp [summary, latest active, key], active⟩
  · rintro ⟨seen, active⟩
    obtain ⟨run, latest, observed⟩ := Option.map_eq_some_iff.mp seen
    cases observed
    exact ⟨run, by simp [lookup, latest, Option.filter], active, rfl⟩

/-- An allowed trigger reuses precisely the running invocation, including
when force bypasses the disabled flag. -/
public theorem Ordered.reuse (ok : h.Ordered next) (enabled force : Bool) (id : Nat) :
    h.reply enabled force = some (.accepted id true) ↔
      (enabled || force) = true ∧ ∃ run, h.lookup id = some run ∧ run.status = .running := by
  unfold reply; split
  · rename_i allowed
    refine ⟨fun seen => ?_, fun ⟨_, run, atId, active⟩ => ?_⟩
    · obtain ⟨run, last, answer⟩ := Option.bind_eq_some_iff.mp seen
      split at answer
      · rename_i active; cases answer
        exact ⟨allowed, run, by simp [lookup, last, Option.filter], eq_of_beq active⟩
      · cases answer
    · obtain ⟨key, _, latest⟩ := ok.found atId; simp [latest active, active, key]
  · rename_i disabled; simp [disabled]

/-- Launch is permitted precisely when the policy allows a trigger and
no retained aggregate is still running. -/
public theorem Ordered.launch (ok : h.Ordered next) (enabled force : Bool) :
    h.reply enabled force = none ↔
      (enabled || force) = true ∧ ∀ id run, h.lookup id = some run → run.status ≠ .running := by
  constructor
  · intro launch
    have allow : (enabled || force) = true := by
      unfold reply at launch; split at launch
      · assumption
      · cases launch
    refine ⟨allow, fun k old atId active => ?_⟩
    simpa [launch] using (ok.reuse enabled force k).mpr ⟨allow, old, atId, active⟩
  · rintro ⟨allow, quiet⟩
    cases last : h.latest with
    | none => simp [reply, allow, last]
    | some r => simp [reply, allow, last, quiet r.id r (by simp [lookup, last, Option.filter])]

/-- A fresh launch adds exactly one lookup, preserving all prior observations
and advancing the common bound. -/
public theorem Ordered.start (ok : h.Ordered next) {enabled force : Bool}
    (launch : h.reply enabled force = none) (source : String) (timing : Option Timing := none) :
    let fresh : Run := { id := next, source, timing }
    (h.start fresh).Ordered (next + 1) ∧
      h.lookup next = none ∧
        ∀ id, (h.start fresh).lookup id = if id = next then some fresh else h.lookup id := by
  intro fresh
  refine ⟨⟨fun last member => (Option.some.inj member) ▸ Nat.lt_succ_self _, fun k old atId => ?_⟩, ?_, fun k => ?_⟩
  · rw [archive] at atId; obtain ⟨key, lt, _⟩ := ok.found atId
    exact ⟨key, ((ok.launch enabled force).mp launch).2 k old atId, fresh, rfl, lt⟩
  · cases hit : h.lookup next with
    | none => rfl
    | some => exact (Nat.lt_irrefl _ (ok.found hit).2.1).elim
  · unfold lookup; rw [archive]
    by_cases same : next = k
    · subst k; simp [LocalHistory.start, fresh, Option.filter]
    · simp [LocalHistory.start, fresh, Option.filter, same, Ne.symm same, lookup]

/-- Omitting the reuse check would hide a running invocation behind
another one, even with strictly increasing identifiers. -/
public theorem unchecked_start :
    let first : Run := { id := 1, source := "local" }
    let second : Run := { id := 2, source := "local" }
    let h := (({} : LocalHistory).start first).start second
    h.lookup 1 = some first ∧ h.summary "epoch" = some (.observed 2 "epoch" second.summary) :=
  ⟨rfl, rfl⟩

end Hydra.Web.Jobsets.LocalHistory
