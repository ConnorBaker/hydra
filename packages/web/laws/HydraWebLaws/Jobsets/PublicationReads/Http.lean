import HydraWebLaws.Jobsets.PublicationReads.History
import HydraWebLaws.Jobsets.PublicationReads.Selected
import HydraWeb.Jobsets.NamedResult
import Batteries.Tactic.OpenPrivate
import HydraWebLaws.Http.Historical

/-! Relate an installed historical GET to the reserved receiving read.
The named scheduler's worker observation has a different display contract. -/

namespace Hydra.Web.Jobsets.Publication

open Lean Hydra.Store.PublicationEvidence
open Std.Http (URI)
open Hydra.Web.Http.Observation
open private Std.Http.Body.Full.data from Std.Http.Data.Body.Full
open private RemoteService RemoteService.readRun RemoteService.scheduled RemoteService.stores
  RemoteService.durable RemoteService.targets ReservedPublication ReservedPublication.destination
  ReservedPublication.pool Stores.intents Stores.reservedPublication from HydraWeb.Jobsets.Remote
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- One visible path in a successful response identifies a joint capture
for all its rows. The selected endpoint and destination must be the ones
installed for this read. Delivery and continuity of authority are separate. -/
theorem reserved_get {front : Jobset.Service} {service : RemoteService} {reserved : ReservedPublication}
    {req : Std.Http.Request Std.Http.Body.Stream} {p n epoch segment : String} {id : Nat}
    {path : URI.Path} {query : Option URI.Query} {ctx : Std.CancellationContext} {s a b : Token}
    {tools : Tools} {cfg : Config} {bytes : ByteArray}
    (direct : RemoteService.scheduled service = none)
    (installed : Stores.reservedPublication (RemoteService.stores service) = some reserved)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service)
      (RemoteService.readRun service))
    (opened : openDestination tools cfg a = .ok (ReservedPublication.destination reserved) b)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (ok : ∃ response u, handleRequest front req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Std.Http.Body.Full.data response.body = bytes) :
    ∃ (detail : Jobset.RunDetail), ∃ t rows r receipt requests c d,
      front.run p n epoch id s = .ok (some detail) t ∧
      bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
        else toJson detail).compress.toUTF8 ∧
      (RemoteService.durable service).inventoryPage (p,n) (id-1).toUInt64 1 s = .ok rows r ∧
      rows[0]? = some receipt ∧ receipt.binding.producer.historyEpoch = some epoch ∧
      receipt.attempt.invocation.toNat = id ∧
      (∃ all u v store, (Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
        List.Forall₂ (FromIntent store)
          (all.filter (·.1.origin.attempt == receipt.attempt)).toList requests.toList) ∧
      (ReservedPublication.destination reserved).readSelected (ReservedPublication.pool reserved)
        receipt.binding.selections requests c = .ok detail.run.builds d ∧
      ∀ build ∈ detail.run.builds, ∀ path, build.outputPath = some path →
        (∃ held tag expected start finish,
          capture tools.nix ⟨tools.nixStore, cfg.store⟩ ⟨cfg.destination, tag, tools.storeDir⟩
            held.roots (some expected) start = .ok held finish ∧
          detail.run.builds.size = held.roots.size ∧
          ∀ (i : Nat) (h : i < detail.run.builds.size) (k : i < held.roots.size),
            detail.run.builds[i].outputPath = some held.roots[i].path ∧
            detail.run.builds[i].publication = some ⟨cfg.destination, true, none⟩) ∧
        ∀ q (r : Option (NamedResult.Result q)), q.build r ∉ detail.run.builds := by
  obtain ⟨_, _, answer, t, _, served, rendered⟩ :=
    (historical_body_iff front ctx s target method parts parsed bytes).mp ok
  have paired := served
  rw [route] at paired
  obtain ⟨rows, r, receipt, _, all, u, v, _, _, store, _, _, _, requests, c, d,
      page, first, inv, epoch, _, _, inventory, _, _, _, ordered, selected⟩ :=
    selected_history direct installed paired
  refine ⟨answer.val, t, rows, r, receipt, requests, c, d, served, rendered, page, first, epoch,
    inv, ⟨all, u, v, store, inventory, ordered⟩, selected, ?_⟩
  intro build mem path shown
  obtain ⟨registry, held, _, tag, _, _, _, _, expected, start, _, _, finish, _, _,
      nix, client, _, _, _, _, _, _, sizes, ordered, captured, _⟩ :=
    Destination.selected_capture opened selected mem shown
  rw [nix, client] at captured
  have each : ∀ row ∈ answer.val.run.builds, row.publication = some ⟨cfg.destination, true, none⟩ := by
    intro row present
    obtain ⟨i, h, rfl⟩ := Array.getElem_of_mem present
    exact (ordered i h (by rwa [← sizes])).2
  refine ⟨⟨held, tag, expected, start, finish, captured, sizes, ordered⟩, ?_⟩
  intro q r conflicting
  have yes := each _ conflicting
  rw [(q.displayed r path).2.2.1] at yes
  contradiction

end Hydra.Web.Jobsets.Publication
