module

public import HydraPlacementLaws.Protocol.PlacementUpload.Global
public import HydraPlacementRpcLaws.Grpc.Upload.Session
import all HydraPlacementLaws.Protocol.PlacementUpload.Global
import all HydraPlacementRpc.Grpc.Upload.Client
import all HydraPlacementRpc.Grpc
import HydraFoundationProof.WP

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals assumption

end

namespace Hydra.Scheduler.Grpc.Upload.Client

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload
open Read (World)

variable {snapshot : Snapshot} {plan : Snapshot.Plan} {before after : World}

/-- Under the producer, routing, codec and empty-result assumptions of
`Matches`, the actual input and reply partitions realize the service
session for the returned plan. Both endpoints can execute its projected
dialogue. No execution of a physical server, shared interleaving of
lookups, cleanup delivery or progress is inferred. -/
public theorem planBefore_global {host : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Envelope.Limits}
    {produces : Placement.Service.Producer}
    (ok : planBefore host address deadline snapshot limits before = .ok (.ok plan) after)
    (source : Matches produces (Grpc.unaryPayloadBefore host address deadline limits service)
      snapshot before) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore host address d limits service
    ∃ token extent inputs pages,
      Calls peer deadline snapshot before token extent inputs pages after ∧
      Response.reconstruct token snapshot extent pages = .ok plan ∧
      let events := Session.history snapshot token extent inputs (pages.map (·.rows.toList)) plan
      (Global.service produces snapshot plan).MTr .ready events (.done plan) ∧
      Global.Projects snapshot events := by
  obtain ⟨token, extent, inputs, pages, calls, decoded, client⟩ := planBefore_session ok
  unfold planBefore at ok
  split at ok
  · cases (eio_pure_ok ok).1
  have produced := ((Placement.Service.exchange_iff ..).mp (delivered ok source)).1
  have path := (Global.lift_trace (produces := produces) (retained := plan)
    client ⟨produced, rfl⟩).1
  exact ⟨token, extent, inputs, pages, calls, decoded, path, (Global.exchange_trace path).2.2⟩

end Hydra.Scheduler.Grpc.Upload.Client
