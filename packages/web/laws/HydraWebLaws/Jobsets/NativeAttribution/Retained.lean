import Batteries.Tactic.OpenPrivate
import HydraWebLaws.Jobsets.NativeAttribution.History
import HydraWebLaws.Jobsets.NativeAttribution.Inventory
import HydraWebLaws.Jobsets.NativeAttribution.Display
import HydraDeliveryLaws.NativePublication
import HydraWeb.Jobsets.Remote

/-! Connect a checked historical build to its native grant and current
receiving observation. Both the build and the filtered inventory are
indexed by the same position. Matching a committed registration also
requires faithful inventory rows for its realization history. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller Hydra.Completion
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.RealizationInventory (Reflects Registered)
open Hydra.Agent
open Hydra.Jobset (Build)
open NativeWorker NativePublication
open DurableService
open Hydra.Web.Http.ReadRecovery
open Hydra.Web.Http (dispatch)

open private RemoteService RemoteService.readUnreserved RemoteService.readRun
  RemoteService.scheduled RemoteService.stores RemoteService.durable RemoteService.targets
  in Hydra.Web.Jobsets.openScheduledService
open private Stores.reservedPublication Stores.intents RunObservation in RemoteService.readRun
open private Stores.worker in RemoteService.readUnreserved
open private Pool.store Pool.publication Publication.destination Publication.journal
  in NativeWorker.Pool.observePublication
open private Pool.config from HydraWeb.Jobsets.NativeWorker

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Evaluator.Journal.Attempt → Prop

variable {service : RemoteService} {pool : NativeWorker.Pool} {scope : DynamicScope}
  {build : Build} {i : Nat} {info : Jobset.Publication} {path : String} {s t : Token}

private theorem position {receipt : DurableReceipt} {observed : Option RunObservation}
    {all : Array (SelectedIntent × Key)} {builds : Array Build}
    (pairs : List.Forall₂ (ReadRow service observed all receipt)
      (all.filter (·.1.origin.attempt == receipt.attempt)).toList builds.toList)
    (atIndex : builds[i]? = some build) :
    ∃ row, (all.filter (·.1.origin.attempt == receipt.attempt))[i]? = some row ∧
      ReadRow service observed all receipt row build := by
  obtain ⟨right, rfl⟩ := Array.getElem?_eq_some_iff.mp atIndex
  have len := pairs.length_eq
  simp only [Array.length_toList] at len
  have left := lt_of_lt_of_eq right len.symm
  refine ⟨_, Array.getElem?_eq_some_iff.mpr ⟨left, rfl⟩, ?_⟩
  simpa only [List.get_eq_getElem, Array.getElem_toList] using
    pairs.get (i := i) (by simpa only [Array.length_toList] using left) (by simpa using right)

private theorem prior_eq {observed : Option RunObservation} {all : Array (SelectedIntent × Key)}
    {receipt : DurableReceipt} {row prior : SelectedIntent × Key} {start calls}
    (queried : ReadRow service observed all receipt row build)
    (committed : Registered start calls prior)
    (sound : Reflects (ReportMaterialization.Runtime.history start calls) all)
    (origin : prior.1.origin = ⟨receipt.attempt, build.selection.name, build.selection.output⟩) :
    row = prior := by
  have equal : prior.1.origin = row.1.origin := by
    rw [origin, queried.selection, ← queried.attempt]
  have historical := committed.retained
  rw [equal, sound _ queried.member] at historical
  rcases row with ⟨⟨_, _, _⟩, _⟩
  rcases prior with ⟨⟨_, _, _⟩, _⟩
  cases historical
  cases equal
  rfl

/-- Starting from a checked trigger, follow the returned invocation on a
direct worker gateway. An advertised path at a given position requires
a receiving capture for that position's terminal receipt. The
registration page must reflect a protected history in the same scope. -/
theorem trigger_retained {first front : Jobset.Service} {old current : Port}
    {initial : DurableService} {wake} {p n token epoch : String}
    {force replayed : Bool} {id : Nat} {a b c : Token} {answer logs}
    {issued : Issued} {before : Log} {view : View}
    (start : @Jobset.Service.trigger first = initial.trigger wake)
    (uses : initial.Uses old)
    (triggered : dispatch first (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory
      (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none)
    (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (returned : dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, logs))) c)
    (atIndex : answer.val.run.builds[i]? = some build)
    (publication : build.publication = some info)
    (advertised : build.outputPath = some path) :
    ∃ (r : Matched (p, n) token force) (run : Raw) (u : Token) (shown : Displayed r.val),
      initial.Recorded old (p, n) token force replayed run s u ∧
      Decodes (p, n) token run r.val ∧ (wake r.val u).state = t ∧
      r.val.attempt.invocation.toNat = id ∧ r.val.binding.producer.historyEpoch = some epoch ∧
      RemoteService.readRun service r.val b = .ok shown c ∧
      answer.val = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩ ∧
      ∃ all observed row v w x y,
        (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
        (all.filter (·.1.origin.attempt == r.val.attempt))[i]? = some row ∧
        ReadRow service observed all r.val row build ∧
        (∀ start calls prior, Registered start calls prior →
          Reflects (ReportMaterialization.Runtime.history start calls) all →
          prior.1.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ → row = prior) ∧
        RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
        ∃ evidence store pub result live assignment bytes expected d e f g,
          WorkEvidence.decode row.1 x = .ok evidence d ∧
          Pool.store pool = .inr store ∧ Pool.publication pool = some pub ∧
          store.authority row.2 d = .ok (.terminal assignment .succeeded) e ∧
          store.read row.2 e = .ok (.terminal (.succeeded bytes)) f ∧
          store.lookupGrantReceipt row.2 0 ⟨0, none, result.handle.dispatch.descriptor⟩ f =
            .ok (some (.recorded (.granted assignment))) g ∧
          result.handle = ⟨row.2, ⟨0, 0, assignment, result.handle.dispatch.descriptor⟩⟩ ∧
          NativeResult.read result.handle bytes = some result.receipt ∧
          NativePublication.observe (Publication.journal pub) (Publication.destination pub) result g =
            .ok (some live) y ∧
          live.captured (Publication.journal pub) g y ∧
          live.retained.observation.roots = #[result.receipt.result.artifact] ∧
          info = ⟨(Publication.destination pub).name, true, none⟩ ∧
          build.status = .succeeded ∧ build.worker = some (Pool.config pool).name ∧
          build.derivationPath = evidence.derivationPath ∧ path = result.receipt.result.path ∧
          LaunchDescriptor.encode expected = .ok result.handle.dispatch.descriptor ∧
          (LaunchDescriptor.decode result.handle.dispatch.descriptor = .ok (.exact expected) →
            result.receipt.result.derivationPath = build.derivationPath ∧
            result.receipt.result.outputName = build.selection.output ∧
            Evaluator.Outputs.agrees evidence.outputs build.selection.output path = true) := by
  obtain ⟨r, run, u, shown, _, recorded, decoded, woke, number, _, singleton, sameEpoch, read,
    reading, detail⟩ := trigger_history start uses triggered covered serving opened page route returned
  obtain ⟨rows, _, receipt, _, all, observed, v, w, raw, found, _, _, _, _, observedRows, pairs⟩ :=
    history direct unreserved worker read
  rw [singleton] at raw
  cases raw
  cases found
  obtain ⟨row, index, queried⟩ := position pairs atIndex
  obtain ⟨x, y, called⟩ := queried.called
  obtain ⟨evidence, store, pub, result, live, assignment, bytes, expected, d, e, f, g, hd, hs, hp,
    terminal, data, lookup, active, root, handle, accepted, selection, status, label, derivation, destination,
    reported, encoded, _, _, _, _, _, _, _, agree⟩ := published worker dynamic called publication advertised
  refine ⟨r, run, u, shown, recorded, decoded, woke, number, sameEpoch, reading, detail, all, observed,
    row, v, w, x, y, observedRows, index, queried, fun _ _ _ => prior_eq queried, called,
    evidence, store, pub, result, live, assignment, bytes, expected, d, e, f, g, hd, hs, hp, terminal,
    data, lookup, handle, accepted, active, observe_exact active, root, destination, status, label,
    derivation, reported, encoded, ?_⟩
  rw [selection]
  exact agree

end Hydra.Web.Jobsets.NativeAttribution
