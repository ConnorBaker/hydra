module

public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraQueueLaws.Registry.RealizationInventory
import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.Remote
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.Verdict

/-! Historical reads in the direct reserved publication branch. The same
attempt filter and ordered request traversal feed the selected receiving
read, even when report accounting is still pending. -/


namespace Hydra.Web.Jobsets.Publication

open Hydra.Jobset (Build RunDetail)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Completion (Key)
open Hydra.Controller.RealizationInventory (mapped)
open scoped Hydra.Controller.RealizationInventory

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The key, ordinal, segmented name, output, reported path and store
descriptor come from this particular intent and its decoded evidence. -/
public def FromIntent (store : String) (row : SelectedIntent × Key) (request : Request) : Prop :=
  ∃ evidence a b, WorkEvidence.decode row.1 a = .ok evidence b ∧
    request.key = row.2 ∧
    request.work = ⟨evidence.derivationPath, evidence.originStore.getD store, row.1.ordinal,
      row.1.origin.name, row.1.origin.selection,
      (evidence.outputs.find? (·.1 == row.1.origin.selection)).bind Prod.snd⟩ ∧
    request.outputs = evidence.outputs

/-- The map used by the reserved branch. Its local cache only supplies
activity and a possible earlier result. -/
public def requestFor (store : String) (observed : Option RunObservation) (row : SelectedIntent × Key) :
    IO Request := do
  let evidence ← WorkEvidence.decode row.1
  let localWork := observed.bind (fun run => (RunObservation.builds run)[buildKey row.2]?)
  return { key := row.2, work := sharedWork store row.1 evidence, outputs := evidence.outputs
           active := localWork.any Hydra.Web.Jobsets.BuildObservation.active,
           cached := localWork.bind Hydra.Web.Jobsets.BuildObservation.result }

private theorem finished {deadline : Nat} {xs ys : Array Build} {s t : Token}
    (done : (xs.map fun build => ({ finish := fun _ => pure build } : NamedPublication.Pending)).mapM
      (fun finish => (liftM (finish.finish deadline) : IO Build)) s = .ok ys t) : xs = ys := by
  have pairs := mapped done
  rw [Array.toList_map, List.forall₂_map_left_iff] at pairs
  apply Array.toList_inj.mp
  apply List.ext_get pairs.length_eq
  intro i left right
  obtain ⟨_, _, same⟩ := pairs.get left right
  dsimp only at same
  open Hydra.WP Std.WP in set_option experimental.vcgen true in
  apply Triple.of_ok same; vcgen; rename_i h _; exact h

variable {service : RemoteService} {reserved : Hydra.Web.Jobsets.ReservedPublication} {s t : Token}

/-- Recover the actual receiving read and every ordered request behind
the historical response. The original registry and destination still
require independent provider observations. -/
public theorem selected_history {project jobset epoch : String} {id : Nat} {detail : RunDetail}
    (direct : RemoteService.scheduled service = none)
    (installed : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = some reserved)
    (read : (RemoteService.durable service).readHistory (RemoteService.targets service)
      (Hydra.Web.Jobsets.RemoteService.readRun service) project jobset epoch id s = .ok (some detail) t) :
    ∃ rows r receipt shown all u v started runtime store a b observed requests c d,
      (RemoteService.durable service).inventoryPage (project, jobset) (id - 1).toUInt64 1 s = .ok rows r ∧
      rows[0]? = some receipt ∧ receipt.attempt.invocation.toNat = id ∧
      receipt.binding.producer.historyEpoch = some epoch ∧
      Hydra.Web.Jobsets.RemoteService.readRun service receipt r = .ok shown t ∧
      detail = ⟨project, jobset, epoch, receipt.binding.selections, shown.val, DurableService.restartParent receipt⟩ ∧
      (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
      (liftM IO.monoMsNow : IO Nat) v = .ok started a ∧
      RemoteService.dispatcher service a = .ok (runtime, store) b ∧
      (all.filter (·.1.origin.attempt == receipt.attempt)).mapM (requestFor store observed) b =
        .ok requests c ∧
      List.Forall₂ (FromIntent store)
        (all.filter (·.1.origin.attempt == receipt.attempt)).toList requests.toList ∧
      (Hydra.Web.Jobsets.ReservedPublication.destination reserved).readSelected (Hydra.Web.Jobsets.ReservedPublication.pool reserved)
        receipt.binding.selections requests c = .ok detail.run.builds d := by
  obtain ⟨_, _, _, rows, r, receipt, shown, page, firstPage, inv, epoch, seen, rfl⟩ := DurableService.history_iff.mp read
  have observedRun := seen
  unfold Hydra.Web.Jobsets.RemoteService.readRun at seen
  simp only [direct, installed, pure_bind] at seen
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u₀ v₀ : Token}
      (hx : (x >>= f) u₀ = .ok b v₀) : ∃ a w₀, x u₀ = .ok a w₀ ∧ f a w₀ = .ok b v₀ := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  obtain ⟨observed, _, _, h⟩ := step seen
  obtain ⟨⟨evaluation, marker⟩, u, _, h⟩ := step h
  obtain ⟨all, v, read, h⟩ := step h
  obtain ⟨started, a, clock, h⟩ := step h
  obtain ⟨⟨runtime, store⟩, b, opened, h⟩ := step h
  obtain ⟨requests, c, mappedRequests, h⟩ := step h
  obtain ⟨builds, d, selected, h⟩ := step h
  refine ⟨rows, r, receipt, shown, all, u, v, started, runtime, store, a, b, observed, requests, c, d,
    page, firstPage, inv, epoch, observedRun, rfl, read, clock, opened, mappedRequests, ?_, ?_⟩
  · apply (mapped mappedRequests).imp
    rintro ⟨intent, key⟩ request ⟨x, y, call⟩
    obtain ⟨evidence, z, parsed, ok⟩ := step call
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok ok; vcgen; rename_i hreq _; rw [← hreq]
    exact ⟨_, _, _, parsed, rfl, rfl, rfl⟩
  split at h
  case' isFalse =>
    rcases marker with _ | ⟨marker, session⟩
    case' some =>
      cases e : observed.bind RunObservation.reportConflict
      all_goals rw [e] at h
      case' none => obtain ⟨_, _, _, h⟩ := step h
  all_goals
    obtain ⟨_, _, _, h⟩ := step h
    obtain ⟨_, _, second, h⟩ := step h
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok h; vcgen; rename_i hshown _; rw [← hshown]
    rw [finished second] at selected
    exact selected

end Hydra.Web.Jobsets.Publication
