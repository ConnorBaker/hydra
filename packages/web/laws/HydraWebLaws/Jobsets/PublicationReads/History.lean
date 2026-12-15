import Batteries.Tactic.OpenPrivate
import HydraWeb.Jobsets.Remote
import HydraWebLaws.Jobsets.ReadObservation
import HydraRegistryLaws.RealizationInventory
import HydraFoundation.EST

/-! Historical reads in the direct reserved publication branch. The same
attempt filter and ordered request traversal feed the selected receiving
read, even when report accounting is still pending. -/

namespace Hydra.Web.Jobsets.Publication

open Hydra.Jobset (Build RunDetail)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Completion (Key)
open Hydra.Controller.RealizationInventory (mapped)
open scoped Hydra.Controller.RealizationInventory
open private RemoteService RemoteService.readRun RemoteService.scheduled RemoteService.stores
  RemoteService.durable RemoteService.targets RemoteService.dispatcher
  ReservedPublication ReservedPublication.destination ReservedPublication.pool
  Stores.reservedPublication Stores.intents RunObservation RunObservation.reportConflict
  RunObservation.builds BuildObservation.active BuildObservation.result sharedWork buildKey
  from HydraWeb.Jobsets.Remote

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The key, ordinal, segmented name, output, reported path and store
descriptor come from this particular intent and its decoded evidence. -/
def FromIntent (store : String) (row : SelectedIntent × Key) (request : Request) : Prop :=
  ∃ evidence a b, WorkEvidence.decode row.1 a = .ok evidence b ∧
    request.key = row.2 ∧
    request.work = ⟨evidence.derivationPath, evidence.originStore.getD store, row.1.ordinal,
      row.1.origin.name, row.1.origin.selection,
      (evidence.outputs.find? (·.1 == row.1.origin.selection)).bind Prod.snd⟩ ∧
    request.outputs = evidence.outputs

/-- The map used by the reserved branch. Its local cache only supplies
activity and a possible earlier result. -/
def requestFor (store : String) (observed : Option RunObservation) (row : SelectedIntent × Key) :
    IO Request := do
  let evidence ← WorkEvidence.decode row.1
  let localWork := observed.bind (fun run => (RunObservation.builds run)[buildKey row.2]?)
  return { key := row.2, work := sharedWork store row.1 evidence, outputs := evidence.outputs
           active := localWork.any BuildObservation.active, cached := localWork.bind BuildObservation.result }

private theorem finished {deadline : Nat} {xs ys : Array Build} {s t : Token}
    (done : (xs.map fun build => ({ finish := fun _ => pure build } : NamedPublication.Pending)).mapM
      (fun finish => (liftM (finish.finish deadline) : IO Build)) s = .ok ys t) : xs = ys := by
  have pairs := mapped done
  rw [Array.toList_map, List.forall₂_map_left_iff] at pairs
  apply Array.toList_inj.mp
  apply List.ext_get pairs.length_eq
  intro i left right
  obtain ⟨_, _, same⟩ := pairs.get left right
  exact (EST.Out.ok.inj same).1

variable {service : RemoteService} {reserved : ReservedPublication} {s t : Token}

/-- Recover the actual receiving read and every ordered request behind
the historical response. The original registry and destination still
require independent provider observations. -/
theorem selected_history {project jobset epoch : String} {id : Nat} {detail : RunDetail}
    (direct : RemoteService.scheduled service = none)
    (installed : Stores.reservedPublication (RemoteService.stores service) = some reserved)
    (read : (RemoteService.durable service).readHistory (RemoteService.targets service)
      (RemoteService.readRun service) project jobset epoch id s = .ok (some detail) t) :
    ∃ rows r receipt shown all u v started runtime store a b observed requests c d,
      (RemoteService.durable service).inventoryPage (project, jobset) (id - 1).toUInt64 1 s = .ok rows r ∧
      rows[0]? = some receipt ∧ receipt.attempt.invocation.toNat = id ∧
      receipt.binding.producer.historyEpoch = some epoch ∧
      RemoteService.readRun service receipt r = .ok shown t ∧
      detail = ⟨project, jobset, epoch, receipt.binding.selections, shown.val, DurableService.restartParent receipt⟩ ∧
      (Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
      (liftM IO.monoMsNow : IO Nat) v = .ok started a ∧
      RemoteService.dispatcher service a = .ok (runtime, store) b ∧
      (all.filter (·.1.origin.attempt == receipt.attempt)).mapM (requestFor store observed) b =
        .ok requests c ∧
      List.Forall₂ (FromIntent store)
        (all.filter (·.1.origin.attempt == receipt.attempt)).toList requests.toList ∧
      (ReservedPublication.destination reserved).readSelected (ReservedPublication.pool reserved)
        receipt.binding.selections requests c = .ok detail.run.builds d := by
  obtain ⟨_, _, _, rows, r, receipt, shown, page, firstPage, inv, epoch, seen, rfl⟩ := DurableService.history_iff.mp read
  have observedRun := seen
  unfold RemoteService.readRun at seen
  simp only [direct, installed, pure_bind] at seen
  obtain ⟨observed, _, _, h⟩ := Hydra.EST.bind_ok.mp seen
  obtain ⟨⟨evaluation, marker⟩, u, _, h⟩ := Hydra.EST.bind_ok.mp h
  obtain ⟨all, v, read, h⟩ := Hydra.EST.bind_ok.mp h
  obtain ⟨started, a, clock, h⟩ := Hydra.EST.bind_ok.mp h
  obtain ⟨⟨runtime, store⟩, b, opened, h⟩ := Hydra.EST.bind_ok.mp h
  obtain ⟨requests, c, mappedRequests, h⟩ := Hydra.EST.bind_ok.mp h
  obtain ⟨builds, d, selected, h⟩ := Hydra.EST.bind_ok.mp h
  refine ⟨rows, r, receipt, shown, all, u, v, started, runtime, store, a, b, observed, requests, c, d,
    page, firstPage, inv, epoch, observedRun, rfl, read, clock, opened, mappedRequests, ?_, ?_⟩
  · apply (mapped mappedRequests).imp
    rintro ⟨intent, key⟩ request ⟨x, y, call⟩
    obtain ⟨evidence, z, parsed, ok⟩ := Hydra.EST.bind_ok.mp call
    cases ok
    exact ⟨_, _, _, parsed, rfl, rfl, rfl⟩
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
    rw [finished second] at selected
    exact selected

end Hydra.Web.Jobsets.Publication
