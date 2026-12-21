module

public import HydraDeliveryLaws.Protocol.NamedDelivery
public import HydraDeliveryFiles.NamedDelivery.Command
public import HydraDeliveryFilesLaws.NamedDelivery.Command
public import HydraDeliveryNix.Store.NamedReceipt.Receiver
public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraDeliveryNix.NativePublication
public import HydraFoundationProof.WP
import all HydraDelivery.NamedDelivery
import all HydraDeliveryFiles.NamedDelivery.Command
import all HydraDeliveryNix.Store.NamedReceipt.Receiver
import all HydraDeliveryNix.NamedDelivery.Publication.Managed
import all HydraDeliveryNix.NativePublication
import all HydraStoreNixLaws.NamedReceipt

namespace Hydra.Controller.NamedDelivery.Command

open Lean Store NamedReceipt
open Hydra.WP Std.WP
variable {order : Order} {registry : Retention.Registry} {a b s t : World}

section
set_option experimental.vcgen true

private theorem route {host receiver port limit claim}
    (ok : checkRoute order host receiver port limit s = .ok claim t) :
    order.receiver = receiver := by
  apply Triple.of_ok ok; unfold checkRoute; vcgen; grind

end

end Hydra.Controller.NamedDelivery.Command

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Retention Controller.NamedDelivery
open Hydra.WP Std.WP
variable {order : Order} {claim : Claim} {registry : Registry} {a b s t : World}

section
set_option experimental.vcgen true

private theorem saved {raw ref}
    (ok : confirmedMarker order claim registry s = .ok (raw, ref) t) :
    ∃ u v report,
      IO.FS.readFile (registry.directory / (claim.key ++ ".delivery.json")) u = .ok raw v ∧
      raw = record order report ∧ checkReport claim order.directory report = .ok ref := by
  apply Triple.of_ok ok; unfold confirmedMarker; vcgen; subst_vars; grind

end

end Hydra.Store.NamedReceipt.Receiver

namespace Hydra.Controller.NamedDelivery.Publication.Managed

/-- The authorized root includes path, NAR hash and NAR size. -/
public theorem permits_iff {expected order} :
    permits expected order ↔ ∃ claim, order.check = .ok claim ∧ claim.root = expected := by
  unfold permits; cases order.check <;> simp [Except.toOption, Option.any]

end Hydra.Controller.NamedDelivery.Publication.Managed

namespace Hydra.Controller.NativePublication

open Hydra.Store

/-- The observation checked the exact root path, NAR hash and size. -/
public theorem Current.exactRoot {destination : Destination} {result : Completed}
    (current : Current destination result) :
    current.retained.observation.roots = #[result.receipt.result.artifact] :=
  ((box (Checked destination result)).get current).exactRoot

end Hydra.Controller.NativePublication
