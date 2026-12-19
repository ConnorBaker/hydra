module

public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.ReadObservation
import HydraFoundationProof.WP
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraWebGatewayLaws.Jobsets.NativeAttribution
public import HydraWebGatewayLaws.Jobsets.Remote
import all HydraEvaluationApi.Journal
import all HydraWeb.Jobsets.Remote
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

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {service : RemoteService} {s t : Token}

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
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u0 v0 : Token}
      (hx : (x >>= f) u0 = .ok b v0) : ∃ a w, x u0 = .ok a w ∧ f a w = .ok b v0 := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  unfold Hydra.Web.Jobsets.readNative at call
  obtain ⟨evidence, _, decoded, h⟩ := step call
  obtain ⟨⟨⟨_, _, _⟩, _⟩, w, inspected, done⟩ := step h
  open Hydra.WP Std.WP in set_option experimental.vcgen true in
  apply Triple.of_ok done; vcgen
  · rename_i hres _; rw [← hres]
  · rename_i hres _; rw [← hres]
  · rename_i hres hw
    rw [← hres, ← hw]
    unfold RemoteService.readUnreserved NativeWorker.Observer.observePublication
    dsimp only
    erw [Hydra.WP.EIO.bind_of_ok _ decoded]
    simp only [installed, bind_assoc]
    erw [Hydra.WP.EIO.bind_of_ok _ inspected]
    exact Triple.ok_of (by vcgen)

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
  have step {α β : Type} {x : IO α} {f : α → IO β} {b' : β} {u0 v0 : Token}
      (hx : (x >>= f) u0 = .ok b' v0) : ∃ a w, x u0 = .ok a w ∧ f a w = .ok b' v0 := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  unfold Hydra.Web.Jobsets.RemoteService.readRun at h
  simp only [direct, unreserved, worker, pure_bind] at h
  obtain ⟨observed, _, _, h⟩ := step h
  obtain ⟨⟨evaluation, marker⟩, u, _, h⟩ := step h
  obtain ⟨all, v, read, h⟩ := step h
  obtain ⟨_, _, _, h⟩ := step h
  obtain ⟨rows, b, first, h⟩ := step h
  obtain ⟨withheld, c, family, h⟩ := step h
  split at h
  case' isFalse =>
    rcases marker with _ | ⟨marker, session⟩
    case' some =>
      cases e : observed.bind RunObservation.reportConflict
      all_goals rw [e] at h
      case' none => obtain ⟨_, _, _, h⟩ := step h
  all_goals
    obtain ⟨_, _, _, h⟩ := step h
    obtain ⟨_, w2, second, h⟩ := step h
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok h; vcgen; rename_i hs _; rw [← hs]
    refine ⟨all, observed, u, v, rows, withheld, _, b, c, read, first, family, ?_⟩
    have pairs := mapped second
    rw [Array.toList_map, List.forall₂_map_left_iff] at pairs
    apply Array.toList_inj.mp
    rw [Array.toList_map]
    symm
    apply List.ext_get (by rw [List.length_map]; exact pairs.length_eq)
    intro i left right
    have inBounds : i < rows.toList.length := by simpa only [List.length_map] using left
    obtain ⟨_, _, same⟩ := pairs.get inBounds right
    dsimp only at same
    rw [List.get_eq_getElem, List.getElem_map]
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok same; vcgen; rename_i h _
    rw [List.get_eq_getElem] at h
    exact h

private theorem same (x y : Attempt) : (x == y) = true ↔ x = y := by
  change (x.invocation == y.invocation && x.number == y.number) = true ↔ _
  cases x; cases y; simp

private theorem worker_selection {observed : Option RunObservation} {row : SelectedIntent × Key}
    {build : Build} {pool : NativeWorker.Pool}
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (read : RemoteService.readUnreserved service observed row.1 row.2 s = .ok build t) :
    build.selection = ⟨row.1.origin.name, row.1.origin.selection⟩ := by
  have step {α β : Type} {x : IO α} {f : α → IO β} {b' : β} {u0 v0 : Token}
      (hx : (x >>= f) u0 = .ok b' v0) : ∃ a w, x u0 = .ok a w ∧ f a w = .ok b' v0 := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  unfold RemoteService.readUnreserved at read
  obtain ⟨_, _, _, h⟩ := step read
  simp only [worker] at h
  obtain ⟨⟨_, _, _⟩, w, _, done⟩ := step h
  open Hydra.WP Std.WP in set_option experimental.vcgen true in
  apply Triple.of_ok done; vcgen; rename_i hb _; rw [← hb]
  rfl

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
    simp only [Jobset.Selection.mk.injEq] at choice
    simp only [Sample.origin, Realization.Registration.Origin.mk.injEq]
    exact ⟨attempt, choice⟩
  have stored := reflected _ shown.member
  rw [origin, seen.selection] at stored
  have item : row = (⟨x.origin, x.ordinal, x.evidence⟩, x.handle.key) := by
    rcases row with ⟨⟨_, _, _⟩, _⟩
    cases stored
    cases origin
    rfl
  subst row
  exact ⟨rfl, shown.called visible⟩

end Hydra.Web.Jobsets.NativeAttribution
