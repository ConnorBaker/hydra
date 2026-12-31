module

public import HydraWebLocal.Jobsets
public import HydraStore.RealizationObservations
public import HydraStoreNixLaws.RealizationRefinement
public import HydraJobsetApi.AttemptLogs
public import HydraNix.Direct
public import HydraDirect.Controller
public import HydraDirect.JobsetDispatch
public import HydraPlacementRpc.RemotePlanner
public import HydraNix.Nix.Log
public import Std.Sync.Mutex
public import HydraFoundationProof.WP
import all HydraDirect.Scheduler
import all HydraWebLocal.Jobsets
import all HydraWebLocal.Jobsets.Definition
import all HydraJobsetApi.Service.Types.Core

namespace Hydra.Web.Jobsets.OutputPath

open Hydra.Jobset

/-- Exactly one declaration matches the name, and any literal path matches the realization. -/
public theorem agrees_iff (outputs : Array (String × Option String)) (name path : String) :
    agrees outputs name path = true ↔
      ∃ expected, (outputs.filter (·.1 == name)).toList.map Prod.snd = [expected] ∧
        ∀ literal ∈ expected, literal = path :=
  Hydra.Evaluator.Outputs.agrees_iff outputs name path

end Hydra.Web.Jobsets.OutputPath

namespace Hydra.Web.Jobsets

open Lean Hydra.Evaluator Hydra.Jobset
open Hydra.Controller.JobsetDispatch (Failure Planner Pool Worker)
open Hydra.WP Std.WP

/-- Priority, task, attempt and subscriber lookups cannot cross build keys. -/
public instance compareBuild_lawful : Std.LawfulEqCmp compareBuild where
  eq_of_compare {a b} h := by
    obtain ⟨p, n, e, i, ⟨j, o⟩⟩ := a
    obtain ⟨p', n', e', i', ⟨j', o'⟩⟩ := b
    simp [compareBuild, compareOn] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl

/-- A fresh positive binding yields precisely the singleton controller's
admissions, with the same invocation, complete job, order and multiplicity. -/
public theorem selectedOutputs_admissions (src : Invocation) (name : List String)
    (job : Iets.Job) (sels : Array Selection) :
    let t := Ingestion.ReportTable.initial (Terminal := Unit) (Diagnostic := Iets.Diagnostic) src
    (selectedOutputs (byJob sels) name (job.outputs.map Prod.fst)).map
        (fun out => (⟨src, ⟨name, out⟩, job⟩ : Admission)) =
      sels.filterMap fun s => Scheduler.admit s (t.offer name (.ok job)).2 := by
  intro t
  rw [selectedOutputs_eq, Array.map_map, ← Array.filterMap_eq_filter rfl, Array.map_filterMap]
  refine Array.filterMap_congr rfl ?_ rfl rfl
  funext ⟨key, out⟩
  simp only [Scheduler.admit, t, Ingestion.ReportTable.initial, Ingestion.ReportTable.offer,
    Evaluation.Phase.offerDisposition, Ingestion.ReportTable.interpret, Evaluation.Prefix.discovery,
    Std.HashMap.getElem?_empty, Array.contains_eq_any_beq, Array.any_map, Option.guard_eq_ite]
  by_cases h : key = name
  · have eq (x : String) : out = x ↔ x = out := eq_comm
    simp [h, eq, Function.comp_def]
    split <;> rfl
  · simp [h, Ne.symm h]

/-- Reordering is the only allowed difference between the two inventories. -/
public theorem exactSelections_iff (selections : Array Selection) (builds : Array Build) :
    exactSelections selections builds = true ↔ (builds.toList.map Build.selection).Perm selections.toList := by
  rw [exactSelections, decide_eq_true_eq]
  constructor
  · intro eq
    exact (List.mergeSort_perm _ before).symm.trans (eq ▸ List.mergeSort_perm _ before)
  · intro aligned
    refine aligned.mergeSort_by order ?_
    intro a _ b _ same
    cases a; cases b; simp only [order, List.cons.injEq] at same; obtain ⟨rfl, rfl⟩ := same; rfl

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

/-- The common installation path for seeds, creates and clones selects a fresh
history without changing any prior slot (including tombstones) or owner. -/
private theorem State.append_lookup (st : State) (cfg : JobsetConfig) :
    let next := st.append cfg
    next.findActive? cfg.project cfg.name = some ((st.entries.size, .ofArray #[]), { jobset := cfg }) ∧
      next.owners = st.owners ∧ ∀ i : Fin st.entries.size, next.entries[i.val]? = st.entries[i.val]? := by
  refine ⟨?_, rfl, fun i => ?_⟩
  · simp only [State.append, State.findActive?, Std.ExtTreeMap.getElem?_insert_self,
      Option.bind_eq_bind, Option.bind_some, Array.getElem?_push_size, beq_self_eq_true]
    rfl
  · simp only [State.append, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt i.isLt)]

/-- A fresh slot cannot inherit a run owned by a prior slot. -/
private theorem State.append_not_owner (st : State) (cfg : JobsetConfig) {slot id : Nat}
    (prior : st.owns slot id) (old : slot < st.entries.size) :
    ¬ (st.append cfg).owns st.entries.size id := by
  simp only [State.owns, Bool.and_eq_true, beq_iff_eq] at prior ⊢
  exact fun new => (Nat.ne_of_lt old) (Option.some.inj (prior.2.symm.trans new.2))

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

private theorem Ordered.running_iff (ok : h.Ordered next) (id : Nat) (run : Run) :
    h.lookup id = some run ∧ run.status = .running ↔ h.running = some run ∧ run.id = id := by
  rw [running, Option.filter_eq_some_iff, beq_iff_eq]
  constructor
  · rintro ⟨atId, active⟩
    obtain ⟨key, _, latest⟩ := ok.found atId
    exact ⟨⟨latest active, active⟩, key⟩
  · rintro ⟨⟨last, active⟩, rfl⟩
    exact ⟨by simp [lookup, last], active⟩

/-- An allowed trigger reuses precisely the running invocation, including
when force bypasses the disabled flag. -/
public theorem Ordered.reuse (ok : h.Ordered next) (enabled force : Bool) (id : Nat) :
    h.reply enabled force = some (.accepted id true) ↔
      (enabled || force) = true ∧ ∃ run, h.lookup id = some run ∧ run.status = .running := by
  simp only [ok.running_iff]
  by_cases allowed : enabled || force <;> simp [reply, allowed, Option.map_eq_some_iff]

/-- Launch is permitted precisely when the policy allows a trigger and
no retained aggregate is still running. -/
public theorem Ordered.launch (ok : h.Ordered next) (enabled force : Bool) :
    h.reply enabled force = none ↔
      (enabled || force) = true ∧ ∀ id run, h.lookup id = some run → run.status ≠ .running := by
  simp only [ne_eq, ← not_and, ok.running_iff]
  by_cases allowed : enabled || force <;> cases live : h.running <;> simp [reply, allowed, live]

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

end Hydra.Web.Jobsets.LocalHistory
