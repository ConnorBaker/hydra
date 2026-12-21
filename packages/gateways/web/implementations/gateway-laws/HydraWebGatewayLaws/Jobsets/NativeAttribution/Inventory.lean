module

public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraWebGatewayLaws.Jobsets.NativeAttribution
public import HydraWebGatewayLaws.Jobsets.Remote
import all HydraEvaluationApi.Journal
import all HydraWeb.Jobsets.NativeFamily
import all HydraWeb.Jobsets.NativeWorker
import all HydraWeb.Jobsets.Verdict
import all HydraWebGatewayLaws.Jobsets.NativeAttribution

/-! Match each historical build to the registration passed to the direct
worker reader. The two traversals preserve positions through the
diagnostic callbacks, including when the inventory repeats a row. -/


namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Jobset (Build RunDetail)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Completion (Key)
open Hydra.Evaluator.Journal (Attempt)

open Hydra.WP
variable {service : RemoteService} {s t : World}

open scoped Hydra.Controller.RealizationInventory
open Hydra.Controller.RealizationInventory (mapped Reflects)

/-- Each inspected registration has exactly the original scalar worker response
before the receiving check decides whether to expose its path. -/
public theorem inspected {observed : Option RunObservation} {worker : NativeWorker.Observer}
    {row : SelectedIntent × Key} {result : NativeFamily.Row}
    (installed : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some worker)
    (call : Hydra.Web.Jobsets.readNative worker observed row s = .ok result t) :
    result.intent = row.1 ∧ result.key = row.2 ∧
    RemoteService.readUnreserved service observed row.1 row.2 s = .ok result.build t := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok call
  unfold Hydra.Web.Jobsets.readNative
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · rfl
  · rfl
  · unfold RemoteService.readUnreserved NativeWorker.Observer.observePublication
    dsimp only
    erw [EIO.bind_of_ok _ ‹WorkEvidence.decode _ _ = _›]
    simp only [installed, bind_assoc]
    erw [EIO.bind_of_ok _ ‹worker.inspect _ _ _ _ = _›]
    simp only [pure_bind]
    exact EIO.pure_eq _ _

/-- Invert the installed native run read, retaining the exact requests,
inspections and family decision that supplied the displayed builds. -/
public theorem family_read {receipt : DurableReceipt} {shown : DurableService.Displayed receipt}
    {pool : NativeWorker.Pool}
    (direct : RemoteService.scheduled service = none)
    (unreserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (h : Hydra.Web.Jobsets.RemoteService.readRun service receipt s = .ok shown t) :
    ∃ all observed u v rows withheld a b c,
      (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
      (all.filter (·.1.origin.attempt == receipt.attempt)).mapM
          (Hydra.Web.Jobsets.readNative pool.observer observed) a = .ok rows b ∧
      NativeFamily.unavailable pool.observer.destination receipt.binding.selections rows b =
        .ok withheld c ∧
      shown.val.builds = rows.map (fun row => NativeFamily.display withheld row.build) := by
  obtain ⟨observed, all, u, v, started, a, pending, b, deadline, c, read, _, hbranch, hfin⟩ :=
    RemoteService.readRun_unscheduled_builds direct h
  unfold readUnscheduledPending at hbranch
  rw [direct, unreserved, worker] at hbranch
  obtain ⟨rows, _, first, hbranch⟩ := EIO.bind_ok hbranch
  obtain ⟨withheld, c', family, done⟩ := EIO.bind_ok hbranch
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  have pairs := mapped hfin
  rw [Array.toList_map, List.forall₂_map_left_iff] at pairs
  refine ⟨all, observed, u, v, rows, withheld, _, _, c', read, first, family,
    Array.ext (by simpa [displayRun, ← Array.length_toList] using pairs.length_eq.symm) fun i hi1 hi2 => ?_⟩
  obtain ⟨_, _, same⟩ := pairs.get (by simpa using hi2) (by simpa [displayRun] using hi1)
  simpa [displayRun, List.get_eq_getElem] using (BaseIO.pure_mk_iff.mp (EIO.lift_BaseIO_ok same)).1.symm

private theorem same (x y : Attempt) : (x == y) = true ↔ x = y := by
  change (x.invocation == y.invocation && x.number == y.number) = true ↔ _
  cases x; cases y; simp

private theorem worker_selection {observed : Option RunObservation} {row : SelectedIntent × Key}
    {build : Build} {pool : NativeWorker.Pool}
    (_worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (read : RemoteService.readUnreserved service observed row.1 row.2 s = .ok build t) :
    build.selection = ⟨row.1.origin.name, row.1.origin.selection⟩ := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok read
  unfold RemoteService.readUnreserved
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> rfl

/-- One row of the original inventory and the build returned by its direct
read. A same-attempt row can still carry the wrong registration key. -/
public structure ReadRow (service : RemoteService) (observed : Option RunObservation)
    (all : Array (SelectedIntent × Key)) (receipt : DurableReceipt)
    (row : SelectedIntent × Key) (build : Build) : Prop where
  member : row ∈ all
  attempt : row.1.origin.attempt = receipt.attempt
  selection : build.selection = ⟨row.1.origin.name, row.1.origin.selection⟩
  inspected : ∃ a b raw withheld, RemoteService.readUnreserved service observed row.1 row.2 a = .ok raw b ∧
    NativeFamily.display withheld raw = build

/-- A visible path was already present in exactly this scalar response. -/
public theorem ReadRow.called {observed all receipt row build path}
    (record : ReadRow service observed all receipt row build) (visible : build.outputPath = some path) :
    ∃ a b, RemoteService.readUnreserved service observed row.1 row.2 a = .ok build b := by
  obtain ⟨a, b, raw, withheld, read, rfl⟩ := record.inspected
  unfold NativeFamily.display at *
  split <;> try exact ⟨a,b,read⟩
  split <;> first | exact ⟨a,b,read⟩ | simp_all

/-- Historical builds use the exact sequence of observed registrations
for this attempt, even while accounting is pending. The page and inventory
are separate reads. This law does not validate either provider. -/
public theorem history {project jobset epoch : String} {id : Nat} {detail : RunDetail}
    {pool : NativeWorker.Pool}
    (direct : RemoteService.scheduled service = none)
    (unreserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (read : (RemoteService.durable service).readHistory (RemoteService.targets service)
      (Hydra.Web.Jobsets.RemoteService.readRun service) project jobset epoch id s = .ok (some detail) t) :
    ∃ rows r receipt shown all observed u v,
      (RemoteService.durable service).inventoryPage (project, jobset) (id - 1).toUInt64 1 s = .ok rows r ∧
      rows[0]? = some receipt ∧ receipt.attempt.invocation.toNat = id ∧
      receipt.binding.producer.historyEpoch = some epoch ∧
      Hydra.Web.Jobsets.RemoteService.readRun service receipt r = .ok shown t ∧
      detail = ⟨project, jobset, epoch, receipt.binding.selections, shown.val, DurableService.restartParent receipt⟩ ∧
      (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
      List.Forall₂ (ReadRow service observed all receipt)
        (all.filter (·.1.origin.attempt == receipt.attempt)).toList detail.run.builds.toList := by
  obtain ⟨_, _, _, rows, r, receipt, shown, page, first, inv, epoch, seen, rfl⟩ := DurableService.history_iff.mp read
  obtain ⟨all, observed, u, v, inspectedRows, withheld, _, _, _, raw, details, _, shownRows⟩ :=
    family_read direct unreserved worker seen
  have pairs := mapped details
  refine ⟨rows, r, receipt, shown, all, observed, u, v, page, first, inv, epoch, seen, rfl, raw, ?_⟩
  change List.Forall₂ _ _ shown.val.builds.toList
  rw [shownRows, Array.toList_map, List.forall₂_map_right_iff]
  refine List.forall₂_iff_get.mpr ⟨pairs.length_eq, ?_⟩
  intro i left right
  obtain ⟨a, b, called⟩ := pairs.get left right
  have mem := List.get_mem _ (⟨i, left⟩ : Fin (all.filter
    (·.1.origin.attempt == receipt.attempt)).toList.length)
  rw [Array.mem_toList_iff, Array.mem_filter] at mem
  have read := (inspected worker called).2.2
  refine ⟨mem.1,(same ..).mp mem.2, ?_, a, b, _, withheld, read, rfl⟩
  rw [← worker_selection worker read]
  unfold NativeFamily.display
  split <;> try rfl
  split <;> rfl

/-- Given sound inventory rows and the same attempt and segmented
selection, the gateway read the original ordinal, evidence and key.
No assumption of distinct evidence or completeness is needed. -/
public theorem Seen.read_item {a : Controller.JobsetRunRegistry.Allocation} {cut : Cut} {x : Sample}
    {observed : Option RunObservation} {all : Array (SelectedIntent × Key)} {receipt : DurableReceipt}
    {row : SelectedIntent × Key} {build : Build}
    (seen : Seen a cut x) (shown : ReadRow service observed all receipt row build)
    (reflected : Reflects cut.intents all)
    (run : receipt.attempt = x.run.attempt)
    (selected : build.selection = ⟨x.name, x.output⟩)
    {path} (visible : build.outputPath = some path) :
    row = (⟨x.origin, x.ordinal, x.evidence⟩, x.handle.key) ∧
    ∃ u v, RemoteService.readUnreserved service observed ⟨x.origin, x.ordinal, x.evidence⟩
      x.handle.key u = .ok build v := by
  have origin : row.1.origin = x.origin := by
    have attempt := shown.attempt.trans run
    have choice := shown.selection.symm.trans selected
    rcases row with ⟨⟨⟨_, _, _⟩, _, _⟩, _⟩
    simp_all [Sample.origin]
  have stored := reflected _ shown.member
  rw [origin, seen.selection] at stored
  rcases row with ⟨⟨_, _, _⟩, _⟩; cases stored; cases origin
  exact ⟨rfl, shown.called visible⟩

end Hydra.Web.Jobsets.NativeAttribution
