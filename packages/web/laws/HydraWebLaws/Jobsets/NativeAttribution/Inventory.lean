import Batteries.Tactic.OpenPrivate
import HydraWeb.Jobsets.Remote
import HydraWebLaws.Jobsets.ReadObservation
import HydraFoundation.EST
import HydraWebLaws.Jobsets.NativeAttribution

/-! Match each historical build to the registration passed to the direct
worker reader. The two traversals preserve positions through the
diagnostic callbacks, including when the inventory repeats a row. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Jobset (Build RunDetail)
open Hydra.Controller.RegistrationSql (SelectedIntent)
open Hydra.Completion (Key)
open Hydra.Evaluator.Journal (Attempt)
open private RemoteService RemoteService.readUnreserved RemoteService.readBuild RemoteService.readRun
  RemoteService.scheduled RemoteService.stores RemoteService.durable RemoteService.targets
  in Hydra.Web.Jobsets.openScheduledService

open private Stores.reservedPublication Stores.intents RunObservation RunObservation.reportConflict
  in RemoteService.readRun
open private Stores.worker in RemoteService.readUnreserved

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {service : RemoteService} {s t : Token}

local instance : LawfulMonad IO := LawfulMonad.mk' _
  (by
    intro α x
    funext w
    change EST.bind x (fun a => EST.pure a) w = _
    unfold EST.bind; cases x w <;> rfl)
  (by intros; rfl)
  (by
    intro α β γ x f g
    funext w
    change EST.bind (EST.bind x f) g w = EST.bind x (fun a => EST.bind (f a) g) w
    unfold EST.bind; cases x w <;> rfl)

private theorem mapped {α β : Type} {f : α → IO β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f s = .ok ys t) :
    List.Forall₂ (fun x y => ∃ a b, f x a = .ok y b) xs.toList ys.toList := by
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp] at h
  obtain ⟨items, _, done, h⟩ := Hydra.EST.bind_ok.mp h
  cases h
  rw [List.toList_toArray]
  clear h
  generalize xs.toList = inputs at *
  induction inputs generalizing s items with
  | nil => rw [List.mapM_nil] at done; cases done; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    obtain ⟨y, u, first, tail⟩ := Hydra.EST.bind_ok.mp done
    obtain ⟨_, _, rest, tail⟩ := Hydra.EST.bind_ok.mp tail
    cases tail
    exact .cons ⟨s, u, first⟩ (ih _ rest)

private theorem joined {observed : Option RunObservation} {started deadline : Nat}
    {rows : List (SelectedIntent × Key)} {pending : List (Nat → BaseIO Build)} {builds : List Build}
    (direct : RemoteService.scheduled service = none)
    (first : List.Forall₂ (fun row finish => ∃ a b,
      RemoteService.readBuild service observed started row.1 row.2 a = .ok finish b) rows pending)
    (second : List.Forall₂ (fun finish build => ∃ a b,
      (liftM (finish deadline) : IO Build) a = .ok build b) pending builds) :
    List.Forall₂ (fun row build => ∃ a b,
      RemoteService.readUnreserved service observed row.1 row.2 a = .ok build b) rows builds := by
  induction first generalizing builds with
  | nil => cases second; exact .nil
  | cons head _ ih =>
    cases second with
    | cons front tail =>
      obtain ⟨a, _, read⟩ := head
      obtain ⟨_, _, done⟩ := front
      unfold RemoteService.readBuild at read
      simp only [direct] at read
      obtain ⟨_, b, called, final⟩ := Hydra.EST.bind_ok.mp read
      cases final
      cases done
      exact .cons ⟨a, _, called⟩ (ih tail)

private theorem run {receipt : DurableReceipt} {shown : DurableService.Displayed receipt}
    (direct : RemoteService.scheduled service = none)
    (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (h : RemoteService.readRun service receipt s = .ok shown t) :
    ∃ all observed u v,
      (Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
      List.Forall₂ (fun row build => ∃ a b,
        RemoteService.readUnreserved service observed row.1 row.2 a = .ok build b)
        (all.filter (·.1.origin.attempt == receipt.attempt)).toList shown.val.builds.toList := by
  unfold RemoteService.readRun at h
  simp only [direct, unreserved, pure_bind] at h
  obtain ⟨observed, _, _, h⟩ := Hydra.EST.bind_ok.mp h
  obtain ⟨⟨evaluation, marker⟩, u, _, h⟩ := Hydra.EST.bind_ok.mp h
  obtain ⟨all, v, read, h⟩ := Hydra.EST.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := Hydra.EST.bind_ok.mp h
  obtain ⟨_, _, first, h⟩ := Hydra.EST.bind_ok.mp h
  split at h
  case' isFalse =>
    rcases marker with _ | ⟨marker, session⟩
    case' some =>
      cases e : observed.bind RunObservation.reportConflict
      all_goals rw [e] at h
      case' none => obtain ⟨_, _, _, h⟩ := Hydra.EST.bind_ok.mp h
  all_goals
    obtain ⟨_, _, _, h⟩ := Hydra.EST.bind_ok.mp h
    obtain ⟨_, _, second, h⟩ := Hydra.EST.bind_ok.mp h
    cases h
    exact ⟨all, observed, u, v, read, joined direct (mapped first) (mapped second)⟩

private theorem same (x y : Attempt) : (x == y) = true ↔ x = y := by
  change (x.invocation == y.invocation && x.number == y.number) = true ↔ _
  cases x; cases y; simp

private theorem worker_selection {observed : Option RunObservation} {row : SelectedIntent × Key}
    {build : Build} {pool : NativeWorker.Pool}
    (worker : Stores.worker (RemoteService.stores service) = some pool)
    (read : RemoteService.readUnreserved service observed row.1 row.2 s = .ok build t) :
    build.selection = ⟨row.1.origin.name, row.1.origin.selection⟩ := by
  unfold RemoteService.readUnreserved at read
  obtain ⟨_, _, _, h⟩ := Hydra.EST.bind_ok.mp read
  simp only [worker] at h
  obtain ⟨⟨_, _, _⟩, _, _, done⟩ := Hydra.EST.bind_ok.mp h
  cases done
  rfl

/-- One row of the original inventory and the build returned by its direct
read. A same-attempt row can still carry the wrong registration key. -/
structure ReadRow (service : RemoteService) (observed : Option RunObservation)
    (all : Array (SelectedIntent × Key)) (receipt : DurableReceipt)
    (row : SelectedIntent × Key) (build : Build) : Prop where
  member : row ∈ all
  attempt : row.1.origin.attempt = receipt.attempt
  selection : build.selection = ⟨row.1.origin.name, row.1.origin.selection⟩
  called : ∃ a b, RemoteService.readUnreserved service observed row.1 row.2 a = .ok build b

/-- Historical builds use the exact sequence of observed registrations
for this attempt, even while accounting is pending. The page and inventory
are separate reads. This law does not validate either provider. -/
theorem history {project jobset epoch : String} {id : Nat} {detail : RunDetail}
    {pool : NativeWorker.Pool}
    (direct : RemoteService.scheduled service = none)
    (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool)
    (read : (RemoteService.durable service).readHistory (RemoteService.targets service)
      (RemoteService.readRun service) project jobset epoch id s = .ok (some detail) t) :
    ∃ rows r receipt shown all observed u v,
      (RemoteService.durable service).inventoryPage (project, jobset) (id - 1).toUInt64 1 s = .ok rows r ∧
      rows[0]? = some receipt ∧ receipt.attempt.invocation.toNat = id ∧
      receipt.binding.producer.historyEpoch = some epoch ∧
      RemoteService.readRun service receipt r = .ok shown t ∧
      detail = ⟨project, jobset, epoch, receipt.binding.selections, shown.val, DurableService.restartParent receipt⟩ ∧
      (Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
      List.Forall₂ (ReadRow service observed all receipt)
        (all.filter (·.1.origin.attempt == receipt.attempt)).toList detail.run.builds.toList := by
  obtain ⟨_, _, _, rows, r, receipt, shown, page, first, inv, epoch, seen, rfl⟩ := DurableService.history_iff.mp read
  obtain ⟨all, observed, u, v, raw, pairs⟩ := run direct unreserved seen
  refine ⟨rows, r, receipt, shown, all, observed, u, v, page, first, inv, epoch, seen, rfl, raw,
    List.forall₂_iff_get.mpr ⟨pairs.length_eq, ?_⟩⟩
  intro i left right
  obtain ⟨a, b, called⟩ := pairs.get left right
  have mem := List.get_mem _ (⟨i, left⟩ : Fin (all.filter
    (·.1.origin.attempt == receipt.attempt)).toList.length)
  rw [Array.mem_toList_iff, Array.mem_filter] at mem
  exact ⟨mem.1,(same ..).mp mem.2, worker_selection worker called, a, b, called⟩

/-- Given sound inventory rows and the same attempt and segmented
selection, the gateway read the original ordinal, evidence and key.
No assumption of distinct evidence or completeness is needed. -/
theorem Seen.read_item {a : Controller.JobsetRunRegistry.Allocation} {cut : Cut} {x : Sample}
    {observed : Option RunObservation} {all : Array (SelectedIntent × Key)} {receipt : DurableReceipt}
    {row : SelectedIntent × Key} {build : Build}
    (seen : Seen a cut x) (shown : ReadRow service observed all receipt row build)
    (reflected : ∀ r ∈ all, cut.intents.bindings r.1.origin = some ⟨r.1.ordinal, r.1.evidence, r.2⟩)
    (run : receipt.attempt = x.run.attempt)
    (selected : build.selection = ⟨x.name, x.output⟩) :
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
  exact ⟨rfl, shown.called⟩

end Hydra.Web.Jobsets.NativeAttribution
